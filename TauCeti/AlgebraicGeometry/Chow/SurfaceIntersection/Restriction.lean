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
public import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Degree.Normalization
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange

/-!
# Surface intersection as the degree on a Cartier curve

For an effective Cartier divisor `D = V(I)` of dimension at most one on a proper scheme, the
surface pairing of `𝒪_X(D)` with the inverse of a line-bundle class is the negative of the degree
of the restricted class. Here `D` may be reducible or nonreduced, but is assumed projective over
the field; this is automatic when `D` is integral or the ambient scheme is projective. When `D` is
integral, negating the degree is equivalent to inverting the restricted class, giving the
comparison for an arbitrary line-bundle class without a sign, on any proper ambient scheme.

When the divisor is an integral proper curve, possibly singular, its degree can be read on the
normalization of the curve, which is regular.

## Main results

* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_inv`: the surface pairing of
  `𝒪_X(V(I))` with `a⁻¹` is the negative of the Euler degree of `a` restricted to `V(I)` when
  `V(I)` has dimension at most one and is projective (possibly reducible or nonreduced).
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf`: the surface intersection of
  `𝒪_X(V(I))` with a line-bundle class is its degree on `V(I)` when `V(I)` is integral of
  dimension at most one.
* `Chow.classIntersectionNumber_inv_mk_ker`: the same comparison for an integral curve given by
  an arbitrary closed immersion `i : C ⟶ X` whose ideal sheaf `i.ker` is effective Cartier.
* `Chow.classIntersectionNumber_toLineBundleClass_of_isEffective`: the specialization to an
  effective Cartier divisor `D` with integral sections subscheme.
* `Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_eulerDegree_pullback_fromNormalization`:
  when `V(I)` is an integral proper curve, the pairing is the degree of the pullback to the
  normalization of `V(I)`.

## References

* [The Stacks Project, Lemma 33.45.8, Tag 0BEU](https://stacks.math.columbia.edu/tag/0BEU),
  the comparison in dimension two using the exact sequence of an effective Cartier divisor.
* The comparison for a curve given by an arbitrary closed immersion
  (`Chow.classIntersectionNumber_inv_mk_ker`) follows
  `classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier_ker` in
  [QPainleve's surface intersection theory](https://github.com/q-painleve-lean/QPainleve/blob/4d6e61c9da24bd910dbec159db219d71bb0b5138/QPainleve/AlgebraicGeometry/Chow/SurfaceIntersection.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] (I : X.IdealSheafData) (hI : I.IsEffectiveCartier)

/-- If an effective Cartier divisor `D = V(I)` has dimension at most one, the surface pairing
of `𝒪_X(D)` with `a⁻¹` is the negative of the Euler degree of `a` restricted to `D`. The divisor
may be reducible or nonreduced; it is assumed projective, which is automatic when the ambient scheme
is projective. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_inv [I.subscheme.IsProjectiveOver k]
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
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.isProjectiveOver_of_topologicalKrullDim_le_one hdim
  have hinv := LineBundleClass.intersectionNumber_inv_of_isIntegral k I.subschemeι a
  simpa only [inv_inv, hinv, neg_neg] using
    classIntersectionNumber_inv_mk_toInvertibleSheaf_inv k I hI hdim a⁻¹

/-- **Intersection with an integral curve is the degree on it.** Let `i : C ⟶ X` be a closed
immersion over `k` from an integral scheme of dimension at most one into a proper `k`-scheme,
whose ideal sheaf is an effective Cartier divisor. Then the surface intersection of the class
`𝒪_X(C)`, the inverse of the class of the ideal sheaf, with a line-bundle class `a` is the degree
of `a` restricted to `C` along `i`. -/
theorem classIntersectionNumber_inv_mk_ker {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsIntegral C] (i : C ⟶ X) [IsClosedImmersion i]
    (hi : C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k)) (hI : i.ker.IsEffectiveCartier)
    (hC : topologicalKrullDim C ≤ 1) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.intersectionNumber k i a := by
  have : IsIntegral i.ker.subscheme := IsIntegral.of_isIso i.toImage
  have hdim : topologicalKrullDim i.ker.subscheme ≤ 1 := by
    rwa [← i.toImage.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have he : i.toImage ≫ i.ker.subscheme ↘ Spec (.of k) = C ↘ Spec (.of k) := by
    rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, ← Category.assoc, ← Scheme.Hom.imageι,
      i.toImage_imageι, hi]
  calc classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a
      _ = LineBundleClass.intersectionNumber k i.imageι a :=
        classIntersectionNumber_inv_mk_toInvertibleSheaf k i.ker hI hdim a
      _ = LineBundleClass.intersectionNumber k (i.toImage ≫ i.imageι) a := by
        rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
          ← LineBundleClass.pullback_comp]
        exact (LineBundleClass.eulerDegree_pullback_of_isIso i.toImage he _).symm
      _ = LineBundleClass.intersectionNumber k i a := by rw [i.toImage_imageι]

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

/-- **The surface pairing on the normalization of a Cartier curve.** For an effective Cartier
divisor `C = V(I)` on a proper scheme over `k` which is an integral proper curve over `k`,
possibly singular, the surface intersection of `𝒪_X(C)` with a line-bundle class is the degree of
the class pulled back along the normalization `C' ⟶ C ⟶ X`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_eq_eulerDegree_pullback_fromNormalization
    [I.subscheme.IsCurveOver k]
    [(I.subscheme.fromSpecStalk (genericPoint I.subscheme)).normalization.Over (Spec (.of k))]
    [(I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization.IsOver
      (Spec (.of k))]
    (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a =
      LineBundleClass.eulerDegree k (LineBundleClass.pullback
        ((I.subscheme.fromSpecStalk (genericPoint I.subscheme)).fromNormalization ≫
          I.subschemeι) a) := by
  rw [classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le, LineBundleClass.intersectionNumber_def,
    ← LineBundleClass.pullback_comp, LineBundleClass.eulerDegree_pullback_fromNormalization]

end TauCeti.AlgebraicGeometry.Chow
