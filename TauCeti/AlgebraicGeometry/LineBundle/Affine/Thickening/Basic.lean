/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.RingTheory.PicardGroup.AdicComplete

/-!
# Lifting line bundles on affine thickenings

A nilpotent closed immersion into an affine scheme induces a bijection on Picard groups.
The affine Picard comparison identifies pullback with extension of scalars along a
surjection with nilpotent kernel. This applies in particular to first-order thickenings.

## References

* [Stacks Project, Section 37.4](https://stacks.math.columbia.edu/tag/0C6Q).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X Y : Scheme.{u}}

/-- Pullback along a closed immersion into an affine scheme with nilpotent defining ideal
sheaf is bijective on line-bundle classes. -/
theorem pullback_bijective_of_isNilpotent_ker (i : X ⟶ Y) [IsAffine Y]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker) : Function.Bijective (pullback i) := by
  let : IsAffine X := isAffine_of_isAffineHom i
  have hsurj : Function.Surjective i.appTop.hom := i.app_surjective ⊤ (isAffineOpen_top Y)
  have h := CommRing.Pic.mapRingHom_bijective_of_isNilpotent_ker i.appTop.hom hsurj
    (by
      rw [i.ker_appTop_eq_ideal_ker]
      exact Scheme.IdealSheafData.isNilpotent_ideal hnil _)
  have heq : pullback i = (equivPicOfIsAffine X).symm ∘
      (CommRing.Pic.mapRingHom i.appTop.hom) ∘ (equivPicOfIsAffine Y) := by
    funext L
    apply (equivPicOfIsAffine X).injective
    simp only [Function.comp_apply, MulEquiv.apply_symm_apply, equivPicOfIsAffine_pullback]
  rw [heq]
  exact (equivPicOfIsAffine X).symm.bijective.comp (h.comp (equivPicOfIsAffine Y).bijective)

/-- Pullback along a first-order thickening of an affine scheme is bijective on line-bundle
classes. -/
theorem pullback_bijective_of_isFirstOrderThickening (i : X ⟶ Y) [IsAffine Y]
    [IsFirstOrderThickening i] : Function.Bijective (pullback i) :=
  pullback_bijective_of_isNilpotent_ker i (IsFirstOrderThickening.isNilpotent_ker i)

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- Every line bundle lifts up to isomorphism through a nilpotent closed immersion into an
affine scheme. -/
theorem exists_lift_of_isNilpotent_ker {X S : Scheme.{u}} (i : X ⟶ S) [IsAffine S]
    [IsClosedImmersion i] (hnil : IsNilpotent i.ker) (L : InvertibleSheaf X) :
    ∃ N : InvertibleSheaf S, Nonempty ((Scheme.Modules.pullback i).obj N.obj ≅ L.obj) := by
  obtain ⟨c, hc⟩ := (LineBundleClass.pullback_bijective_of_isNilpotent_ker i hnil).2
    (LineBundleClass.mk L)
  obtain ⟨N, rfl⟩ := LineBundleClass.mk_surjective c
  refine ⟨N, ?_⟩
  simpa only [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
    InvertibleSheaf.pullback_obj_obj] using hc

end TauCeti.AlgebraicGeometry.InvertibleSheaf
