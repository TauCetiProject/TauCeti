/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.IdealSheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension

/-!
# Surface intersection as the degree on a Cartier curve

For an effective Cartier divisor `D = V(I)` of dimension at most one on a projective scheme, the
surface pairing of `𝒪_X(D)` with the inverse of a line-bundle class is the negative of the degree
of the restricted class. When `D` is integral, negating the degree is equivalent to inverting the
restricted class, giving the comparison for an arbitrary line-bundle class without a sign.

## References

* [The Stacks Project, Lemma 33.45.8, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU),
  the comparison in dimension two using the exact sequence of an effective Cartier divisor.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)

/-- If an effective Cartier divisor `D = V(I)` has dimension at most one, the surface pairing
of `𝒪_X(D)` with `a⁻¹` is the negative of the Euler degree of `a` restricted to `D`. The divisor
may be reducible or nonreduced. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_inv
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a⁻¹ =
      -LineBundleClass.intersectionNumber k I.subschemeι a := by
  have hdim₂ : topologicalKrullDim I.subscheme < (2 : ℕ) := hdim.trans_lt (by decide)
  have hO := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hdim₂ 1
  have hL := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hdim₂ a
  simp only [one_mul, LineBundleClass.pullback_one] at hO
  rw [classIntersectionNumber_eq, inv_inv, inv_inv,
    mul_comm (LineBundleClass.mk hI.toInvertibleSheaf), LineBundleClass.intersectionNumber_def,
    LineBundleClass.eulerDegree_eq_eulerCharBelow_sub]
  linarith

/-- The surface intersection of an effective Cartier divisor with a line-bundle class
is the degree of the restricted class on the divisor, when the divisor is integral
of dimension at most one. -/
@[stacks 0BEU "the dimension-two comparison, using the twisted ideal sequence"]
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme ≤ 1) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.intersectionNumber k I.subschemeι a := by
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  have hinv := LineBundleClass.intersectionNumber_inv_of_isIntegral k I.subschemeι a
  simpa only [inv_inv, hinv, neg_neg] using
    classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k I hI hdim a⁻¹

/-- For an effective Cartier divisor, the surface pairing of its native Cartier class
is the degree on the closed subscheme defined by its sections ideal. -/
theorem classIntersectionNumber_toLineBundleClass_of_isEffective [IsIntegral X]
    (D : Scheme.CartierDivisor X) (hD : D.IsEffective)
    [IsIntegral hD.sectionsIdealSheaf.subscheme]
    (hdim : topologicalKrullDim hD.sectionsIdealSheaf.subscheme ≤ 1)
    (a : LineBundleClass X) :
    classIntersectionNumber k X D.toLineBundleClass a =
      LineBundleClass.intersectionNumber k hD.sectionsIdealSheaf.subschemeι a := by
  simpa only [hD.mk_toInvertibleSheaf_sectionsIdealSheaf, inv_inv] using
    classIntersectionNumber_inv_mk_toInvertibleSheaf k hD.sectionsIdealSheaf
      hD.isEffectiveCartier_sectionsIdealSheaf hdim a

end TauCeti.AlgebraicGeometry.Chow
