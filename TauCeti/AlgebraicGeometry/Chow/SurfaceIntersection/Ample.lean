/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Bilinear
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Ample
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Chow.TopDimension
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample

/-!
# Ample classes meet curves positively on surfaces

Let `X` be an integral projective surface over a field `k` with factorial local rings, for
instance a smooth projective surface. This file proves the positivity of the Euler-characteristic
intersection pairing `Chow.classIntersectionNumber` against ample classes:

* an ample class has positive intersection with every integral Cartier curve, since the
  intersection is the degree of the restriction, which is ample on the curve
  (`Chow.classIntersectionNumber_inv_mk_toInvertibleSheaf_pos_of_isAmple`);
* in particular it is positive on every prime divisor
  (`Chow.classIntersectionNumber_primeDivisorClass_pos_of_isAmple`) and
  on every nonzero effective Weil divisor
  (`Chow.classIntersectionNumber_weilToLineBundleClassHom_pos_of_isAmple`);
* two ample classes have positive intersection, and an ample class has positive square
  (`Chow.classIntersectionNumber_pos_of_isAmple`). A positive power of one class is the class
  of a nonzero effective divisor
  (`LineBundleClass.IsAmple.exists_isEffective_toLineBundleClass_eq_pow`), which the other class
  meets positively.

These are the numerical positivity properties of ample divisors on surfaces: the necessary
direction of the Nakai–Moishezon criterion, and the positivity `H² > 0` of an ample class used to
pass between the ample and the `H² > 0` forms of the Hodge index theorem.

## References

* [The Stacks Project, Lemma 33.45.9, Tag 0BEV](https://stacks.math.columbia.edu/tag/0BEV).
* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 1, Theorem 1.10.
* The prime-divisor, effective Weil divisor, and ample-pair positivity arguments follow
  [QPainleve's Chow/Ample.lean](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Ample.lean)
  (Apache 2.0).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]

/-- **An ample class meets an integral Cartier curve positively.** If `C = V(I)` is an effective
Cartier divisor on a projective scheme over `k` which is an integral curve, then `C · a > 0` for
every ample class `a`. -/
theorem classIntersectionNumber_inv_mk_toInvertibleSheaf_pos_of_isAmple
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) [IsIntegral I.subscheme]
    (hdim : topologicalKrullDim I.subscheme = 1) {a : LineBundleClass X} (ha : a.IsAmple) :
    0 < classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ a := by
  have : Nontrivial I.subscheme := nontrivial_of_topologicalKrullDim_pos (by rw [hdim]; decide)
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  rw [classIntersectionNumber_inv_mk_toInvertibleSheaf k I hI hdim.le,
    LineBundleClass.intersectionNumber_def]
  exact (ha.pullback I.subschemeι).eulerDegree_pos k

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **An ample class meets every prime divisor positively.** On an integral projective surface
over `k` with factorial local rings, the class of the reduced closure of a codimension-one point
`p` has positive intersection with every ample class. -/
theorem classIntersectionNumber_primeDivisorClass_pos_of_isAmple
    (hX : topologicalKrullDim X = 2) (p : CodimensionOnePoint X) {a : LineBundleClass X}
    (ha : a.IsAmple) :
    let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    0 < classIntersectionNumber k X (LineBundleClass.primeDivisorClass p) a := by
  intro _
  have hp : (p : X) ∈ pointsOfDimension X 1 :=
    (coheight_eq_one_iff_mem_pointsOfDimension k (n := 2) (by exact_mod_cast hX)).mp p.property
  rw [LineBundleClass.primeDivisorClass_def]
  exact classIntersectionNumber_inv_mk_toInvertibleSheaf_pos_of_isAmple k
    (isEffectiveCartier_vanishingIdeal_closure_singleton p.property)
    (topologicalKrullDim_subscheme_vanishingIdeal_closure_of_mem_pointsOfDimension hp) ha

/-- **An ample class meets every nonzero effective Weil divisor positively** on an integral
projective surface over `k` with factorial local rings. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_pos_of_isAmple
    (hX : topologicalKrullDim X = 2) {D : SchemeWeilDivisor X} (hD : 0 ≤ D) (hD₀ : D ≠ 0)
    {a : LineBundleClass X} (ha : a.IsAmple) :
    let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    0 < classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul a := by
  intro _
  -- Expand `D` into prime divisors with nonnegative coefficients, not all zero.
  rw [classIntersectionNumber_weilToLineBundleClassHom_left k hX.le, Finsupp.sum]
  refine Finset.sum_pos (fun p hp ↦ ?_) (Finsupp.support_nonempty_iff.mpr hD₀)
  exact mul_pos ((hD p).lt_of_ne (Finsupp.mem_support_iff.mp hp).symm)
    (classIntersectionNumber_primeDivisorClass_pos_of_isAmple k hX p ha)

/-- **Two ample classes have positive intersection** on an integral projective surface over `k`
with factorial local rings. Taking `b = a`, an ample class has positive square. -/
theorem classIntersectionNumber_pos_of_isAmple (hX : topologicalKrullDim X = 2)
    {a b : LineBundleClass X} (ha : a.IsAmple) (hb : b.IsAmple) :
    0 < classIntersectionNumber k X a b := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  have : Nontrivial X := nontrivial_of_topologicalKrullDim_pos (by rw [hX]; decide)
  -- Some power `a ^ n` is the class of a nonzero effective divisor, which meets `b` positively.
  obtain ⟨n, -, D, hD, hD₀, hDa⟩ :=
    ha.exists_isEffective_toLineBundleClass_eq_pow (X ↘ Spec (.of k))
  have hpos : 0 < classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D.toWeilDivisor).toMul b :=
    classIntersectionNumber_weilToLineBundleClassHom_pos_of_isAmple k hX
      ((Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg D).mp hD)
      (Scheme.CartierDivisor.toWeilDivisor_eq_zero_iff.not.mpr hD₀) hb
  -- By bilinearity, `a ^ n · b = n (a · b)`.
  rw [Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor, toMul_ofMul, hDa,
    ← zpow_natCast, classIntersectionNumber_zpow_left k hX.le] at hpos
  exact pos_of_mul_pos_right hpos (Int.natCast_nonneg n)

end TauCeti.AlgebraicGeometry.Chow
