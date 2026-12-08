import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

open Matrix
open scoped ComplexOrder MatrixOrder

abbrev BinegativityPPT.TwoQubitMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

open BinegativityPPT

/-- Transposition on the second qubit in the computational basis. -/
def BinegativityPPT.partialTranspose (ρ : TwoQubitMatrix) : TwoQubitMatrix :=
  fun (i, j) (k, l) => ρ (i, l) (k, j)

def BinegativityPPT.IsDensity (ρ : TwoQubitMatrix) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

noncomputable def BinegativityPPT.binegativity (ρ : TwoQubitMatrix) : ℝ :=
  ((partialTranspose ρ)⁻).trace.re +
    2 * ((partialTranspose ((partialTranspose ρ)⁻))⁻).trace.re

open scoped CStarAlgebra Matrix.Norms.L2Operator in
/-- A PPT channel is completely positive and trace preserving, and
partial transpose before and after it gives a completely positive map. -/
def BinegativityPPT.IsPPTChannel (E : TwoQubitMatrix → TwoQubitMatrix) : Prop :=
  (∃ F : TwoQubitMatrix →CP TwoQubitMatrix, ∀ X, F X = E X) ∧
    (∀ X, (E X).trace = X.trace) ∧
    (∃ G : TwoQubitMatrix →CP TwoQubitMatrix,
      ∀ X, G X = partialTranspose (E (partialTranspose X)))

/-- Girard and Gour's deterministic PPT monotonicity conjecture for two qubits. -/
def wishpool_target_prop : Prop :=
  ∀ ρ : BinegativityPPT.TwoQubitMatrix, BinegativityPPT.IsDensity ρ →
    ∀ E, BinegativityPPT.IsPPTChannel E →
      BinegativityPPT.binegativity (E ρ) ≤ BinegativityPPT.binegativity ρ
