/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Dimension
import TauCeti.Analysis.CStarAlgebra.Category.Hom.Dualizable
import TauCeti.Analysis.CStarAlgebra.Category.Idempotent
import TauCeti.Analysis.CStarAlgebra.Category.Simple
import TauCeti.Analysis.CStarAlgebra.Category.Standard.Biproduct
import TauCeti.Analysis.CStarAlgebra.Category.Trace.Biproduct

/-!
# Existence of standard solutions of the conjugate equations

In a C*-tensor category with unitary splittings whose tensor unit has scalar endomorphisms, every
dualizable object `X` has a standard solution of the conjugate equations, with any of its right
duals. Indeed `End X` is finite-dimensional, so `X` is a finite orthogonal sum of objects with
scalar endomorphisms; these are retracts of `X`, hence dualizable, and they have standard solutions,
whose direct sum is a standard solution for `X`. Neither direct sums nor a decomposition of `X` are
assumed.

Consequently, in such a category, intrinsic dimension is additive on dualizable finite direct sums,
whose summands are then dualizable too, and multiplicative on tensor products of dualizable objects.

## Main declarations

In all of these the category has unitary splittings and its tensor unit has scalar endomorphisms.

* `CategoryTheory.ExactPairing.exists_isStandard`: every object with a right dual `Y` has a standard
  solution with `Y`;
* `CategoryTheory.Limits.Bicone.IsBilimit.intrinsicDimension_pt_eq_sum_of_hasUnitarySplittings`:
  the intrinsic dimension of a dualizable finite direct sum is the sum of the intrinsic dimensions
  of the summands;
* `TauCeti.intrinsicDimension_tensor`: the intrinsic dimension of a tensor product of two dualizable
  objects is the product of their intrinsic dimensions.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, arXiv:funct-an/9604008, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [DaggerMonoidalCategory C] [HasUnitarySplittings C]

/-- **Existence of standard solutions.** In a C*-tensor category with unitary splittings whose
tensor unit has scalar endomorphisms, every object `X` with a right dual `Y` has a standard pairing
with `Y`. -/
theorem CategoryTheory.ExactPairing.exists_isStandard {X Y : C} (P : ExactPairing X Y)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    ∃ Q : ExactPairing X Y, Q.IsStandard := by
  let _ : HasRightDual X := ⟨Y⟩
  have := CStarCategory.finiteDimensional_hom X X hC
  have := CStarCategory.isIdempotentComplete_iff.2 ‹HasUnitarySplittings C›
  obtain ⟨ι, _, s, v, hs, hv⟩ := CStarCategory.exists_isOrthogonalSum X
  -- Every summand is a retract of `X`, hence dualizable.
  have hdual (i : ι) : Nonempty (HasRightDual (s i)) :=
    P.nonempty_hasRightDual_of_retract ⟨v i, dagger (v i), hv.comp_dagger_self i⟩
  let _ (i : ι) : HasRightDual (s i) := (hdual i).some
  exact exists_isStandard_of_isBilimit_of_surjective (b := hv.bicone) hv.isBilimitBicone P hC
    fun i ↦ (hs i).2

/-- **Additivity of intrinsic dimension.** In a C*-tensor category with unitary splittings whose
tensor unit has scalar endomorphisms, the intrinsic dimension of a dualizable finite direct sum is
the sum of the intrinsic dimensions of its summands. The summands are not assumed dualizable: they
are retracts of the sum, so they have right duals. The bicone need not be orthogonal. -/
theorem CategoryTheory.Limits.Bicone.IsBilimit.intrinsicDimension_pt_eq_sum_of_hasUnitarySplittings
    {ι : Type*} [Fintype ι] {X : ι → C} {b : Bicone X} [HasRightDual b.pt]
    (hb : b.IsBilimit) (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    intrinsicDimension b.pt = ∑ i, intrinsicDimension (X i) := by
  have := CStarCategory.isIdempotentComplete_iff.2 ‹HasUnitarySplittings C›
  refine hb.intrinsicDimension_pt_eq_sum hC fun i ↦ ?_
  have ⟨_⟩ := (HasRightDual.exact (X := b.pt)).nonempty_hasRightDual_of_retract
    ⟨b.ι i, b.π i, bicone_ι_π_self b i⟩
  exact ⟨_, HasRightDual.exact.exists_isStandard hC⟩

/-- **Multiplicativity of intrinsic dimension.** In a C*-tensor category with unitary splittings
whose tensor unit has scalar endomorphisms, the intrinsic dimension of a tensor product of
dualizable objects is the product of their intrinsic dimensions. -/
theorem TauCeti.intrinsicDimension_tensor (X₁ X₂ : C) [HasRightDual X₁] [HasRightDual X₂]
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    intrinsicDimension (X₁ ⊗ X₂) = intrinsicDimension X₁ * intrinsicDimension X₂ := by
  obtain ⟨_, hP⟩ := (HasRightDual.exact (X := X₁)).exists_isStandard hC
  obtain ⟨_, hQ⟩ := (HasRightDual.exact (X := X₂)).exists_isStandard hC
  exact hP.intrinsicDimension_tensor hQ hC
