/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Adjunction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.Geometrically.Connected

/-!
# Smooth rational curves on surfaces

Let `X` be a smooth projective surface over a field `k`, with canonical class
`K = [det Ω_{X/k}]`, and let `C ⊆ X` be a smooth geometrically connected curve, given as an
effective Cartier divisor. The adjunction formula `2g(C) - 2 = C · C + C · K` reads, for a smooth
rational curve `C ≅ ℙ¹_k`, as `C · C + C · K = -2`.

When `C` is orthogonal to the canonical class, `C · K = 0`, adjunction says that `C · C = 2g(C) - 2`
is determined by the genus. This applies to every curve on a surface whose canonical class is
numerically trivial, such as a K3, abelian or Enriques surface: there `K` is zero or of finite
order in the Picard group, hence numerically trivial
(`TauCeti.AlgebraicGeometry.Chow.numericallyEquivalent_one_of_isOfFinOrder`). On such a surface

* every smooth geometrically connected curve has `C · C ≥ -2`;
* such a curve has negative square exactly when it has genus zero, and then `C · C = -2`;
* over an algebraically closed field, the smooth connected curves of negative square are exactly
  the smooth rational curves `C ≅ ℙ¹_k`, and each of them has square `-2`.

On an Enriques or K3 surface the smooth rational curves are the *nodal curves*, and their classes
are roots of the intersection lattice, of square `-2`. Only smooth curves are treated here:
extending the bound `C · C ≥ -2` to singular integral curves needs the arithmetic-genus form of
adjunction.

## Main results

All in the namespace `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier`, for an effective
Cartier divisor `C` on a smooth projective surface over `k`:

* `classIntersectionNumber_self_add_classIntersectionNumber_eq_neg_two`: if `C ≅ ℙ¹_k`, then
  `C · C + C · K = -2`.
* `classIntersectionNumber_self_eq_neg_two`: if `C ≅ ℙ¹_k` and `C · K = 0`, then `C · C = -2`.
* `classIntersectionNumber_self_eq_neg_two_of_isOfFinOrder`: if `C ≅ ℙ¹_k` and `K` has finite
  order in the Picard group of the integral surface, as on an Enriques or K3 surface, then
  `C · C = -2`.
* `classIntersectionNumber_self_eq_two_mul_genus_sub_two`: if `C` is smooth and geometrically
  connected and `C · K = 0`, then `C · C = 2g(C) - 2`.
* `neg_two_le_classIntersectionNumber_self`,
  `classIntersectionNumber_self_neg_iff_genus_eq_zero` and
  `classIntersectionNumber_self_eq_neg_two_iff_genus_eq_zero`: such a curve has `C · C ≥ -2`, and
  `C · C < 0` exactly when `g(C) = 0`, exactly when `C · C = -2`.
* `classIntersectionNumber_self_neg_iff_exists_iso_projectiveLine`: over an algebraically closed
  field, such a curve has negative square exactly when it is isomorphic to `ℙ¹_k`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 1.5.
* I. Dolgachev, *A brief introduction to Enriques surfaces*, §4.
* The negative-curve case analysis by adjunction follows
  `classIntersectionNumber_self_neg_iff_of_anticanonical` in
  [QPainleve's negative-curve file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/NegativeCurve.lean)
  (Apache-2.0), which treats curves off an anticanonical divisor on a rational surface.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

section ProjectiveLine

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {I : X.IdealSheafData}
  (e : I.subscheme ≅ projectiveLine k) [e.hom.IsOver (Spec (.of k))]

include e in
/-- A curve isomorphic to `ℙ¹_k` over `k` is smooth of relative dimension one. -/
private lemma smoothOfRelativeDimension_one_of_iso :
    SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k)) := by
  rw [← comp_over e.hom (Spec (.of k))]
  -- An isomorphism is smooth of relative dimension zero.
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)

include e in
/-- A curve isomorphic to `ℙ¹_k` over `k` is geometrically connected: it is connected and has the
rational point at infinity. -/
private lemma geometricallyConnected_of_iso :
    GeometricallyConnected (I.subscheme ↘ Spec (.of k)) := by
  have : IsIntegral I.subscheme := IsIntegral.of_isIso e.inv
  refine TauCeti.geometricallyConnected_of_section
    (s := projectiveLine.infinitySection k ≫ e.inv) ?_
  rw [Category.assoc, comp_over e.inv]
  exact projectiveLine.infinitySection_over k

variable [X.IsProjectiveOver k] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  (hI : I.IsEffectiveCartier)

local notation "ω" =>
  FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)
local notation "B" => classIntersectionNumber k X

include e in
/-- **Adjunction for a smooth rational curve.** If `C = V(I)` is an effective Cartier divisor on a
smooth projective surface `X` over `k` and `C ≅ ℙ¹_k` over `k`, then `C · C + C · K = -2`, where
`K` is the canonical class of `X`. -/
theorem classIntersectionNumber_self_add_classIntersectionNumber_eq_neg_two :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    B a a + B a (LineBundleClass.mk ω) = -2 := by
  have := smoothOfRelativeDimension_one_of_iso e
  have := geometricallyConnected_of_iso e
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have hg : I.subscheme.genus k = 0 :=
    (genus_eq_of_isIso k e.hom).trans (projectiveLine.genus_eq_zero k)
  have h := hI.two_mul_genus_sub_two_eq_classIntersectionNumber (k := k)
  simp only [hg, Nat.cast_zero, mul_zero, zero_sub] at h
  exact h.symm

include e in
/-- **Smooth rational curves orthogonal to the canonical class have square `-2`.** If
`C ≅ ℙ¹_k` is an effective Cartier divisor on a smooth projective surface over `k` with
`C · K = 0`, for instance on a surface with numerically trivial canonical class, then
`C · C = -2`. -/
theorem classIntersectionNumber_self_eq_neg_two :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    B a (LineBundleClass.mk ω) = 0 → B a a = -2 := by
  intro a hK
  have h := hI.classIntersectionNumber_self_add_classIntersectionNumber_eq_neg_two e
  simp only at h
  simp only [a] at hK ⊢
  linarith

include e in
/-- **Nodal curves have square `-2`.** On an integral smooth projective surface over `k` whose
canonical class `K` has finite order in the Picard group, such as an Enriques surface (`2K = 0`)
or a K3 surface (`K = 0`), every smooth rational curve `C ≅ ℙ¹_k` has `C · C = -2`. -/
theorem classIntersectionNumber_self_eq_neg_two_of_isOfFinOrder [IsIntegral X] :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    IsOfFinOrder (LineBundleClass.mk ω) → B a a = -2 := by
  intro _ hK
  have := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
  have := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k))
  have hX := topologicalKrullDim_eq_of_smoothOfRelativeDimension (X ↘ Spec (.of k)) (n := 2)
  refine hI.classIntersectionNumber_self_eq_neg_two e ?_
  rw [(numericallyEquivalent_one_of_isOfFinOrder k hX.le hK).classIntersectionNumber_left,
    classIntersectionNumber_one_right]

end ProjectiveLine

section SmoothCurve

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [X.IsProjectiveOver k] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
  {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
  [SmoothOfRelativeDimension 1 (I.subscheme ↘ Spec (.of k))]
  [GeometricallyConnected (I.subscheme ↘ Spec (.of k))]

local notation "ω" =>
  FiniteLocallyFreeSheaf.det (FiniteLocallyFreeSheaf.relativeDifferentials k X)
local notation "B" => classIntersectionNumber k X

/-- **Self-intersection of a smooth curve orthogonal to the canonical class.** If `C` is a smooth
geometrically connected effective Cartier curve on a smooth projective surface over `k` with
`C · K = 0`, then `C · C = 2g(C) - 2`. -/
theorem classIntersectionNumber_self_eq_two_mul_genus_sub_two :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    haveI := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    B a (LineBundleClass.mk ω) = 0 → B a a = 2 * (I.subscheme.genus k : ℤ) - 2 := by
  intro a hK
  have h := hI.two_mul_genus_sub_two_eq_classIntersectionNumber (k := k)
  simp only at h
  simp only [a] at hK ⊢
  linarith

/-- **Smooth curves orthogonal to the canonical class have square at least `-2`.** If `C` is a
smooth geometrically connected effective Cartier curve on a smooth projective surface over `k` with
`C · K = 0`, then `C · C ≥ -2`. -/
theorem neg_two_le_classIntersectionNumber_self :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    B a (LineBundleClass.mk ω) = 0 → -2 ≤ B a a := by
  intro a hK
  have h := hI.classIntersectionNumber_self_eq_two_mul_genus_sub_two hK
  simp only [a] at h ⊢
  omega

/-- **Negative smooth curves orthogonal to the canonical class have genus zero.** If `C` is a
smooth geometrically connected effective Cartier curve on a smooth projective surface over `k` with
`C · K = 0`, then `C · C < 0` exactly when `C` has genus zero. -/
theorem classIntersectionNumber_self_neg_iff_genus_eq_zero :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    haveI := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    B a (LineBundleClass.mk ω) = 0 → (B a a < 0 ↔ I.subscheme.genus k = 0) := by
  intro a hK
  have h := hI.classIntersectionNumber_self_eq_two_mul_genus_sub_two hK
  simp only [a] at h ⊢
  omega

/-- **The square `-2` characterizes genus zero.** If `C` is a smooth geometrically connected
effective Cartier curve on a smooth projective surface over `k` with `C · K = 0`, then
`C · C = -2` exactly when `C` has genus zero. -/
theorem classIntersectionNumber_self_eq_neg_two_iff_genus_eq_zero :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    haveI := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    B a (LineBundleClass.mk ω) = 0 → (B a a = -2 ↔ I.subscheme.genus k = 0) := by
  intro a hK
  have h := hI.classIntersectionNumber_self_eq_two_mul_genus_sub_two hK
  simp only [a] at h ⊢
  omega

/-- **Negative smooth curves are the smooth rational curves.** Let `k` be algebraically closed and
let `C` be a smooth connected effective Cartier curve on a smooth projective surface over `k` with
`C · K = 0`, for instance on a surface with numerically trivial canonical class. Then `C · C < 0`
exactly when `C ≅ ℙ¹_k` over `k`, and in that case `C · C = -2`
(`classIntersectionNumber_self_eq_neg_two`). -/
theorem classIntersectionNumber_self_neg_iff_exists_iso_projectiveLine [IsAlgClosed k] :
    haveI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    let a := (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
    B a (LineBundleClass.mk ω) = 0 →
      (B a a < 0 ↔ ∃ e : I.subscheme ≅ projectiveLine k, e.hom.IsOver (Spec (.of k))) := by
  intro a hK
  have := Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have := SmoothOfRelativeDimension.smooth 1 (I.subscheme ↘ Spec (.of k))
  have : IsIntegral I.subscheme :=
    GeometricallyIntegral.isIntegral_of_subsingleton (I.subscheme ↘ Spec (.of k))
  have : IsProper (I.subscheme ↘ Spec (.of k)) := by
    rw [← comp_over I.subschemeι (Spec (.of k))]
    infer_instance
  have := IsCurveOver.of_smooth k I.subscheme
  have h := hI.classIntersectionNumber_self_neg_iff_genus_eq_zero hK
  simp only [a] at h ⊢
  rw [h, Scheme.genus_def, finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine]

end SmoothCurve

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
