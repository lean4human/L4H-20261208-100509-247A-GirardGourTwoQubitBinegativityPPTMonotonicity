-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Quantum.Entanglement.TwoQubitBinegativityMonotonicityRefutation

open Matrix BinegativityPPT
open scoped ComplexOrder MatrixOrder Kronecker CStarAlgebra Matrix.Norms.L2Operator
open D5.S3.Quantum.Entanglement.TwoQubitBinegativityMonotonicityRefutation
  (IsOneWayLOCC result)

private theorem krausSandwich_nonneg {k : ℕ} (K : TwoQubitMatrix)
    {M : CStarMatrix (Fin k) (Fin k) TwoQubitMatrix} (hM : 0 ≤ M) :
    0 ≤ M.map (fun X => K * X * Kᴴ) := by
  let diagonalK : CStarMatrix (Fin k) (Fin k) TwoQubitMatrix :=
    CStarMatrix.ofMatrix (Matrix.diagonal fun _ => K)
  have hentry (i j : Fin k) : diagonalK i j = if i = j then K else 0 := rfl
  have hleft (i j : Fin k) : (diagonalK * M) i j = K * M i j := by
    simp [CStarMatrix.mul_apply, hentry, ite_mul]
  have hright (i j : Fin k) : (star diagonalK) i j = if i = j then Kᴴ else 0 := by
    by_cases hij : i = j
    · subst j
      simp [CStarMatrix.star_apply, hentry, Matrix.star_eq_conjTranspose]
    · simp [CStarMatrix.star_apply, hentry, hij, Ne.symm hij]
  have heq : M.map (fun X => K * X * Kᴴ) = diagonalK * M * star diagonalK := by
    ext i j
    rw [CStarMatrix.mul_apply, CStarMatrix.map_apply]
    simp [hleft, hright, mul_ite]
  rw [heq]
  exact star_right_conjugate_nonneg hM diagonalK

/-- A finite Kraus sum is CP because each amplification is a sum of
conjugations by matrices with the Kraus operators on the block diagonal. -/
private noncomputable def krausCP {n : ℕ} {m : Fin n → ℕ}
    (K : (i : Fin n) → Fin (m i) → TwoQubitMatrix) :
    TwoQubitMatrix →CP TwoQubitMatrix where
  toFun X := ∑ i, ∑ j, K i j * X * (K i j)ᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  map_cstarMatrix_nonneg' k M hM := by
    have heq : M.map (fun X => ∑ i, ∑ j, K i j * X * (K i j)ᴴ) =
        ∑ i, ∑ j, M.map (fun X => K i j * X * (K i j)ᴴ) := by
      apply CStarMatrix.ext
      intro a b
      let entry : CStarMatrix (Fin k) (Fin k) TwoQubitMatrix →+ TwoQubitMatrix :=
        { toFun W := W a b
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change (∑ i, ∑ j, K i j * M a b * (K i j)ᴴ) =
        entry (∑ i, ∑ j, M.map (fun X => K i j * X * (K i j)ᴴ))
      simp only [map_sum]
      rfl
    change 0 ≤ M.map (fun X => ∑ i, ∑ j, K i j * X * (K i j)ᴴ)
    rw [heq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      krausSandwich_nonneg (K i j) hM

/-- Passing a product Kraus term through the two partial transposes
conjugates the entries of Bob's factor. -/
private theorem partialTranspose_productKraus (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (X : TwoQubitMatrix) :
    partialTranspose ((A ⊗ₖ B) * partialTranspose X * (A ⊗ₖ B)ᴴ) =
      (A ⊗ₖ B.map star) * X * (A ⊗ₖ B.map star)ᴴ := by
  apply Matrix.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  change (∑ v : Fin 2 × Fin 2,
      (∑ u : Fin 2 × Fin 2, (A i u.1 * B l u.2) * X (u.1, v.2) (v.1, u.2)) *
        star (A k v.1 * B j v.2)) =
    ∑ v : Fin 2 × Fin 2,
      (∑ u : Fin 2 × Fin 2, (A i u.1 * star (B j u.2)) * X u v) *
        star (A k v.1 * star (B l v.2))
  simp only [Finset.sum_mul, ← Fintype.sum_prod_type']
  let swapBob : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ≃
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
    { toFun := fun ((c, d), (a, b)) => ((c, b), (a, d))
      invFun := fun ((c, d), (a, b)) => ((c, b), (a, d))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv swapBob _ _ ?_
  rintro ⟨⟨c, d⟩, ⟨a, b⟩⟩
  simp only [swapBob, Equiv.coe_fn_mk, star_mul, star_star]
  ring

private theorem oneWayLOCC_isPPT {E : TwoQubitMatrix → TwoQubitMatrix}
    (hE : IsOneWayLOCC E) : IsPPTChannel E := by
  classical
  obtain ⟨n, m, A, B, hA, hB, haction⟩ := hE
  let K (i : Fin n) (j : Fin (m i)) := A i ⊗ₖ B i j
  refine ⟨⟨krausCP K, fun X => (haction X).symm⟩, ?_, ?_⟩
  · have hcomplete : (∑ i, ∑ j, (K i j)ᴴ * K i j) = 1 := by
      simp only [K, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      have hcond (i : Fin n) :
          (∑ j, ((A i)ᴴ * A i) ⊗ₖ ((B i j)ᴴ * B i j)) = ((A i)ᴴ * A i) ⊗ₖ 1 := by
        change (∑ j, Matrix.kroneckerBilinear (R := ℂ) ((A i)ᴴ * A i)
          ((B i j)ᴴ * B i j)) = _
        rw [← map_sum, hB i]
        rfl
      simp_rw [hcond]
      change (∑ i, Matrix.kroneckerBilinear (R := ℂ) ((A i)ᴴ * A i)
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
      rw [← LinearMap.map_sum₂, hA]
      exact Matrix.one_kronecker_one
    intro X
    calc
      (E X).trace = ∑ i, ∑ j, trace (((K i j)ᴴ * K i j) * X) := by
        rw [haction X]
        simp only [Matrix.trace_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact Matrix.trace_mul_cycle _ _ _
      _ = trace ((∑ i, ∑ j, (K i j)ᴴ * K i j) * X) := by
        simp only [Finset.sum_mul, Matrix.trace_sum]
      _ = X.trace := by rw [hcomplete, one_mul]
  · refine ⟨krausCP (fun i j => A i ⊗ₖ (B i j).map star), ?_⟩
    intro X
    rw [haction (partialTranspose X)]
    change (∑ i, ∑ j, (A i ⊗ₖ (B i j).map star) * X * (A i ⊗ₖ (B i j).map star)ᴴ) =
      partialTranspose (∑ i, ∑ j, K i j * partialTranspose X * (K i j)ᴴ)
    simp_rw [← partialTranspose_productKraus]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [K, partialTranspose, Matrix.sum_apply]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  intro ρ hρ E hE
  exact h ρ hρ E (oneWayLOCC_isPPT hE)
