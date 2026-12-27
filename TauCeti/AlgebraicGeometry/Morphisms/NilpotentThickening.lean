/-
Copyright (c) 2026 The Tau Ceti Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.Cohomology.AffinenessCriterion
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.QuotientSequence
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# A nilpotent thickening of an affine scheme is affine

Let `𝒥` be a nilpotent quasi-coherent ideal sheaf on a scheme `X`. Then `X` is affine if and only
if the closed subscheme `V(𝒥)` is affine.

For the nontrivial direction, let `i : V(𝒥) ⟶ X` be the inclusion. If `𝒥 ^ n * I = ⊥`, then
`H¹(X, I) = 0`, by induction on `n`: in the exact sequence `0 ⟶ 𝒥I ⟶ I ⟶ i_* i^* I ⟶ 0`, the
first term is covered by the induction hypothesis, and the last one has the cohomology of a
quasi-coherent module on the affine scheme `V(𝒥)`. Serre's criterion then applies.

## Main statements

* `AlgebraicGeometry.Scheme.isAffine_iff_isAffine_subscheme_of_pow_eq_bot`: if `𝒥 ^ n = ⊥`, then
  `X` is affine if and only if `V(𝒥)` is affine.

## References

* EGA I, Ch. I, 5.1.9.
* [Stacks, Tag 06AD](https://stacks.math.columbia.edu/tag/06AD).
-/

public section

open CategoryTheory Limits AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (𝒥 : X.IdealSheafData)

/-- An ideal sheaf annihilated by a power of `𝒥` has no first cohomology when `V(𝒥)` is affine. -/
private theorem subsingleton_cohomology_one_sheaf_of_pow_mul_eq_bot [IsAffine 𝒥.subscheme]
    (n : ℕ) (I : X.IdealSheafData) (h : 𝒥 ^ n * I = ⊥) :
    Subsingleton (Cohomology I.sheaf 1) := by
  induction n generalizing I with
  | zero =>
    obtain rfl : I = ⊥ := by rwa [pow_zero, one_mul] at h
    exact AddCommGrpCat.subsingleton_of_isZero
      ((cohomologyFunctor X 1).map_isZero IdealSheafData.isZero_sheaf_bot)
  | succ n ih =>
    -- `i_* i^* I` has no first cohomology, since `i^* I` is quasi-coherent on the affine `V(𝒥)`.
    have : Subsingleton (Cohomology ((Scheme.Modules.pullback 𝒥.subschemeι).obj I.sheaf) 1) :=
      inferInstance
    exact subsingleton_cohomology_X₂ (𝒥.shortExact_restrictionSequence I) 1
      (ih (𝒥 * I) (by rw [← mul_assoc, ← pow_succ, h]))
      (cohomologyPushforwardIso 𝒥.subschemeι _ 1).addCommGroupIsoToAddEquiv.toEquiv.subsingleton

/-- **A nilpotent thickening of an affine scheme is affine** (EGA I, Ch. I, 5.1.9): if the ideal
sheaf `𝒥` is nilpotent, then `X` is affine if and only if the closed subscheme `V(𝒥)` is. -/
theorem isAffine_iff_isAffine_subscheme_of_pow_eq_bot (X : Scheme.{u}) (𝒥 : X.IdealSheafData)
    (n : ℕ) (h𝒥 : 𝒥 ^ n = ⊥) : IsAffine X ↔ IsAffine 𝒥.subscheme := by
  refine ⟨fun _ ↦ (IsClosedImmersion.isAffine_surjective_of_isAffine 𝒥.subschemeι).1, fun _ ↦ ?_⟩
  have : IsThickening 𝒥.subschemeι :=
    isThickening_of_isNilpotent_ker _ (by rw [𝒥.ker_subschemeι]; exact ⟨n, h𝒥⟩)
  have : CompactSpace X := 𝒥.subschemeι.surjective.compactSpace 𝒥.subschemeι.continuous
  exact isAffine_of_subsingleton_cohomology_one_idealSheaf X fun I ↦
    subsingleton_cohomology_one_sheaf_of_pow_mul_eq_bot 𝒥 n I
      (by rw [h𝒥, IdealSheafData.bot_mul])

end AlgebraicGeometry.Scheme
