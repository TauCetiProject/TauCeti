/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PositiveBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SpecializedGrading

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Grading

/-!
# The weight gradings of the halves of the specialized integral form

For a commutative `ℤ[v, v⁻¹]`-algebra `R`, this file grades the halves `R ⊗ U_A⁺` and `R ⊗ U_A⁻` by
the weight lattice `X`: `Eᵢ^(n)` has degree `nαᵢ` and `Fᵢ^(n)` has degree `-nαᵢ`. The gradings are
defined from the grading of `U_A⁺` and the Chevalley involution, not from the grading of `U_R`, so
they do not need that the maps from the halves to `U_R` are injective. These maps preserve degrees.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.positiveGrading`,
  `TauCeti.QuantizedEnvelopingAlgebra.negativeGrading`: the gradings.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.positiveDividedE_mem_positiveGrading`,
  `TauCeti.QuantizedEnvelopingAlgebra.negativeDividedF_mem_negativeGrading`: the degrees of the
  generators.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveToForm_mem_specializedGrading`,
  `TauCeti.QuantizedEnvelopingAlgebra.negativeToForm_mem_specializedGrading`: the maps to `U_R`
  preserve degrees.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §3.1.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [DecidableEq X]
  (D : CartanDatum ι X Y) (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "𝕂" => FractionRing ℤ[T;T⁻¹]

/-- The grading of `U_A⁺` by `ι →₀ ℤ`. -/
private noncomputable def integralPositiveGrading :
    InternalGrading ℤ[T;T⁻¹] (integralFormPositive D 𝕂) (ι →₀ ℤ) :=
  .ofDecomposition ((integralFormPositive D 𝕂).grading
    fun β => (gradedPiece D (laurentParameter 𝕂) β).restrictScalars ℤ[T;T⁻¹])

private instance : SetLike.GradedMonoid (integralPositiveGrading D).piece := by
  rw [integralPositiveGrading]
  infer_instance

/-- The grading of `R ⊗ U_A⁺` by the weight lattice, with `Eᵢ^(n)` in degree `nαᵢ`. -/
noncomputable def positiveGrading : InternalGrading R (PositiveBaseChange D R) X :=
  ((integralPositiveGrading D).baseChange R).coarsen (Finsupp.linearCombination ℤ D.root)

/-- `R ⊗ U_A⁺` is a graded algebra. -/
noncomputable instance instGradedAlgebraPositiveGrading :
    GradedAlgebra (positiveGrading D R).piece :=
  have : SetLike.GradedMonoid (positiveGrading D R).piece := by
    rw [positiveGrading]
    infer_instance
  (positiveGrading D R).gradedAlgebra

/-- The grading of `R ⊗ U_A⁻` by the weight lattice, with `Fᵢ^(n)` in degree `-nαᵢ`. -/
noncomputable def negativeGrading : InternalGrading R (NegativeBaseChange D R) X :=
  ((positiveGrading D R).coarsen (AddEquiv.neg X)).map (positiveEquivNegative D R).toLinearEquiv

variable {D R}

/-- The Chevalley involution `R ⊗ U_A⁺ ≃ R ⊗ U_A⁻` maps degree `ν` onto degree `-ν`. -/
@[simp]
theorem positiveEquivNegative_mem_negativeGrading {ν : X} {u : PositiveBaseChange D R} :
    positiveEquivNegative D R u ∈ (negativeGrading D R).piece (-ν) ↔
      u ∈ (positiveGrading D R).piece ν := by
  rw [negativeGrading, InternalGrading.mem_map_piece_iff, InternalGrading.coarsen_piece,
    ← AddEquiv.neg_apply X ν, coarsenGrading_apply_of_injective _ (AddEquiv.neg X).injective,
    ← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply, AlgEquiv.symm_apply_apply]

/-- `R ⊗ U_A⁻` is a graded algebra. -/
noncomputable instance instGradedAlgebraNegativeGrading :
    GradedAlgebra (negativeGrading D R).piece :=
  have h {ν : X} {u : NegativeBaseChange D R} : u ∈ (negativeGrading D R).piece ν ↔
      (positiveEquivNegative D R).symm u ∈ (positiveGrading D R).piece (-ν) := by
    rw [← positiveEquivNegative_mem_negativeGrading, neg_neg, AlgEquiv.apply_symm_apply]
  have : SetLike.GradedMonoid (negativeGrading D R).piece :=
    { one_mem := h.2 (by rw [map_one, neg_zero]; exact SetLike.one_mem_graded _)
      mul_mem := fun _ _ _ _ hu hu' => h.2 (by
        rw [map_mul, neg_add]
        exact SetLike.mul_mem_graded (h.1 hu) (h.1 hu')) }
  (negativeGrading D R).gradedAlgebra

theorem positiveDividedE_mem_positiveGrading (i : ι) (n : ℕ) :
    positiveDividedE D R i n ∈ (positiveGrading D R).piece (n • D.root i) := by
  have h : (⟨_, quantumDividedPower_e_mem_integralFormPositive (K := 𝕂) i n⟩ :
      integralFormPositive D 𝕂) ∈ (integralPositiveGrading D).piece
        (n • Finsupp.single i 1) := by
    rw [integralPositiveGrading, InternalGrading.ofDecomposition_piece, Subalgebra.mem_grading_iff]
    exact quantumDividedPower_e_mem_gradedPiece i n
  have h' := InternalGrading.mem_coarsen_of_mem ((integralPositiveGrading D).baseChange R)
    (Finsupp.linearCombination ℤ D.root) (x := positiveDividedE D R i n)
    (i := n • Finsupp.single i 1) (by
      rw [InternalGrading.baseChange_piece, positiveDividedE_def]
      exact Submodule.tmul_mem_baseChange_of_mem 1 h)
  simpa [positiveGrading] using h'

theorem negativeDividedF_mem_negativeGrading (i : ι) (n : ℕ) :
    negativeDividedF D R i n ∈ (negativeGrading D R).piece (-(n • D.root i)) := by
  rw [← positiveEquivNegative_positiveDividedE, positiveEquivNegative_mem_negativeGrading]
  exact positiveDividedE_mem_positiveGrading i n

/-- The map `R ⊗ U_A⁺ → U_R` preserves degrees. -/
theorem positiveToForm_mem_specializedGrading {ν : X} {u : PositiveBaseChange D R}
    (hu : u ∈ (positiveGrading D R).piece ν) :
    positiveToForm D R R u ∈ (specializedGrading D R).piece ν :=
  (positiveToForm D R R).map_mem_of_adjoin_range_eq_top (deg := fun p : ι × ℕ => p.2 • D.root p.1)
    (adjoin_range_positiveDividedE D R) (fun p => positiveDividedE_mem_positiveGrading p.1 p.2)
    (fun p => by
      rw [positiveToForm_positiveDividedE]
      exact specializedDividedE_mem_specializedGrading p.1 p.2) hu

/-- The map `R ⊗ U_A⁻ → U_R` preserves degrees. -/
theorem negativeToForm_mem_specializedGrading {ν : X} {u : NegativeBaseChange D R}
    (hu : u ∈ (negativeGrading D R).piece ν) :
    negativeToForm D R R u ∈ (specializedGrading D R).piece ν :=
  (negativeToForm D R R).map_mem_of_adjoin_range_eq_top
    (deg := fun p : ι × ℕ => -(p.2 • D.root p.1))
    (adjoin_range_negativeDividedF D R) (fun p => negativeDividedF_mem_negativeGrading p.1 p.2)
    (fun p => by
      rw [negativeToForm_negativeDividedF]
      exact specializedDividedF_mem_specializedGrading p.1 p.2) hu

end TauCeti.QuantizedEnvelopingAlgebra
