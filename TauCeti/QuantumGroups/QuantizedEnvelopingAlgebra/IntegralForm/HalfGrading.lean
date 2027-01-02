/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PositiveBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.SpecializedGrading

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Grading
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# The weight gradings of the halves of the specialized integral form

For a commutative `ℤ[v, v⁻¹]`-algebra `R`, this file grades the halves `R ⊗ U_A⁺` and `R ⊗ U_A⁻` by
the weight lattice `X`: `Eᵢ^(n)` has degree `nαᵢ` and `Fᵢ^(n)` has degree `-nαᵢ`. The gradings are
defined from the grading of `U_A⁺` and the Chevalley involution, not from the grading of `U_R`, so
they do not need that the maps from the halves to `U_R` are injective. These maps preserve degrees,
and so do the maps to `U_S` for an `R`-algebra `S`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.positiveGrading`,
  `TauCeti.QuantizedEnvelopingAlgebra.negativeGrading`: the gradings.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.positiveDividedE_mem_positiveGrading`,
  `TauCeti.QuantizedEnvelopingAlgebra.negativeDividedF_mem_negativeGrading`: the degrees of the
  generators.
* `TauCeti.QuantizedEnvelopingAlgebra.prod_map_positiveDividedE_mem_positiveGrading`,
  `TauCeti.QuantizedEnvelopingAlgebra.prod_map_negativeDividedF_mem_negativeGrading`: the degrees
  of the words in the generators.
* `TauCeti.QuantizedEnvelopingAlgebra.positiveToForm_mem_specializedGrading`,
  `TauCeti.QuantizedEnvelopingAlgebra.negativeToForm_mem_specializedGrading`: the maps to `U_S`
  preserve degrees, for an `R`-algebra `S`.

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
  rw [negativeGrading, ← AlgEquiv.toLinearEquiv_apply, InternalGrading.apply_mem_map_piece_iff,
    InternalGrading.coarsen_piece, ← AddEquiv.neg_apply X ν,
    coarsenGrading_apply_of_injective _ (AddEquiv.neg X).injective]

/-- The inverse of the Chevalley involution maps degree `-ν` onto degree `ν`. -/
@[simp]
theorem positiveEquivNegative_symm_mem_positiveGrading {ν : X} {u : NegativeBaseChange D R} :
    (positiveEquivNegative D R).symm u ∈ (positiveGrading D R).piece ν ↔
      u ∈ (negativeGrading D R).piece (-ν) := by
  rw [← positiveEquivNegative_mem_negativeGrading, AlgEquiv.apply_symm_apply]

/-- `R ⊗ U_A⁻` is a graded algebra. -/
noncomputable instance instGradedAlgebraNegativeGrading :
    GradedAlgebra (negativeGrading D R).piece :=
  have : SetLike.GradedMonoid (negativeGrading D R).piece := by
    rw [negativeGrading, funext (InternalGrading.map_piece _ _)]
    exact GradedAlgebra.gradedMonoid_map ((positiveGrading D R).coarsen (AddEquiv.neg X)).piece
      (positiveEquivNegative D R).toAlgHom
  (negativeGrading D R).gradedAlgebra

/-- `Eᵢ^(n)` has degree `nαᵢ` in `R ⊗ U_A⁺`. -/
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

/-- `Fᵢ^(n)` has degree `-nαᵢ` in `R ⊗ U_A⁻`. -/
theorem negativeDividedF_mem_negativeGrading (i : ι) (n : ℕ) :
    negativeDividedF D R i n ∈ (negativeGrading D R).piece (-(n • D.root i)) := by
  rw [← positiveEquivNegative_positiveDividedE, positiveEquivNegative_mem_negativeGrading]
  exact positiveDividedE_mem_positiveGrading i n

/-- A word in the `Eᵢ^(n)` is homogeneous in `R ⊗ U_A⁺`; its degree is the sum of the `nαᵢ`. -/
theorem prod_map_positiveDividedE_mem_positiveGrading (w : List (ι × ℕ)) :
    (w.map fun p => positiveDividedE D R p.1 p.2).prod ∈
      (positiveGrading D R).piece (w.map fun p => p.2 • D.root p.1).sum :=
  SetLike.list_prod_map_mem_graded _ _ _ fun p _ => positiveDividedE_mem_positiveGrading p.1 p.2

/-- A word in the `Fᵢ^(n)` is homogeneous in `R ⊗ U_A⁻`; its degree is the sum of the `-nαᵢ`. -/
theorem prod_map_negativeDividedF_mem_negativeGrading (w : List (ι × ℕ)) :
    (w.map fun p => negativeDividedF D R p.1 p.2).prod ∈
      (negativeGrading D R).piece (w.map fun p => -(p.2 • D.root p.1)).sum :=
  SetLike.list_prod_map_mem_graded _ _ _ fun p _ => negativeDividedF_mem_negativeGrading p.1 p.2

variable (S : Type*) [CommRing S] [Algebra ℤ[T;T⁻¹] S] [Algebra R S] [IsScalarTower ℤ[T;T⁻¹] R S]

/-- The map `R ⊗ U_A⁺ → U_S` preserves degrees, for an `R`-algebra `S`. -/
theorem positiveToForm_mem_specializedGrading {ν : X} {u : PositiveBaseChange D R}
    (hu : u ∈ (positiveGrading D R).piece ν) :
    positiveToForm D R S u ∈ (specializedGrading D S).piece ν := by
  rw [← InternalGrading.mem_restrictScalars_piece (S := R)]
  refine (positiveToForm D R S).map_mem_of_adjoin_range_eq_top
    (ℬ := ((specializedGrading D S).restrictScalars R).piece)
    (deg := fun p : ι × ℕ => p.2 • D.root p.1) (adjoin_range_positiveDividedE D R)
    (fun p => positiveDividedE_mem_positiveGrading p.1 p.2) (fun p => ?_) hu
  rw [positiveToForm_positiveDividedE, InternalGrading.mem_restrictScalars_piece]
  exact specializedDividedE_mem_specializedGrading p.1 p.2

/-- The map `R ⊗ U_A⁻ → U_S` preserves degrees, for an `R`-algebra `S`. -/
theorem negativeToForm_mem_specializedGrading {ν : X} {u : NegativeBaseChange D R}
    (hu : u ∈ (negativeGrading D R).piece ν) :
    negativeToForm D R S u ∈ (specializedGrading D S).piece ν := by
  rw [← InternalGrading.mem_restrictScalars_piece (S := R)]
  refine (negativeToForm D R S).map_mem_of_adjoin_range_eq_top
    (ℬ := ((specializedGrading D S).restrictScalars R).piece)
    (deg := fun p : ι × ℕ => -(p.2 • D.root p.1)) (adjoin_range_negativeDividedF D R)
    (fun p => negativeDividedF_mem_negativeGrading p.1 p.2) (fun p => ?_) hu
  rw [negativeToForm_negativeDividedF, InternalGrading.mem_restrictScalars_piece]
  exact specializedDividedF_mem_specializedGrading p.1 p.2

end TauCeti.QuantizedEnvelopingAlgebra
