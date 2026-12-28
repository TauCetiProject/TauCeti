/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Rational points of a curve of positive genus are separated by their ideal sheaves

Let `Y` be a smooth proper integral curve over a field `K` with positive genus. Two rational
points `s` and `t` of `Y` whose ideal line bundles `𝒪(-s)` and `𝒪(-t)` are isomorphic coincide.

The ideal sheaf of a rational point `s` hitting the closed point `p` is `𝒪(-p)`
(`AlgebraicGeometry.Scheme.Hom.kerSheafIsoNegPoint`), so isomorphic ideal sheaves make the two
points linearly equivalent as Weil divisors. Linearly equivalent rational points on a curve of
positive genus are equal
(`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.eq_of_linearlyEquivalent_ofPoint_of_genus_pos`), and
a section of `Y ⟶ Spec K` is determined by its underlying point.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.eq_of_mk_toInvertibleSheaf_eq_of_genus_pos`: two rational points
  of a smooth proper curve of positive genus whose ideal sheaves are isomorphic coincide.
* `AlgebraicGeometry.Scheme.Hom.finrank_cohomology_zero_dual_ker_eq_one_of_genus_pos`:
  the dual of the ideal line bundle of a rational point on such a curve has a one-dimensional
  space of global sections.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Section 1: on a curve of positive genus
  distinct points are not linearly equivalent.
-/

public section

open CategoryTheory AlgebraicGeometry Order

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry

variable {K : Type u} [Field K] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [IsIntegral Y]
  [IsProper (Y ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K))]

local instance : Smooth (Y ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _

local instance : Y.IsCurveOver K := Scheme.IsCurveOver.of_smooth K Y

/-- **Rational points of a curve of positive genus are separated by their ideal sheaves.** Let
`Y` be a smooth proper integral curve over a field `K` with positive genus. If two rational points
`s` and `t` have isomorphic ideal line bundles `𝒪(-s) ≅ 𝒪(-t)`, then `s = t`. -/
theorem eq_of_mk_toInvertibleSheaf_eq_of_genus_pos
    (hg : haveI := finiteDimensional_cohomology_one_trivial_of_smooth K Y; 0 < Y.genus K)
    {s t : Spec (.of K) ⟶ Y} (hs : s ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (ht : t ≫ (Y ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (h : LineBundleClass.mk (isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
          s hs).isEffectiveCartier.toInvertibleSheaf =
      LineBundleClass.mk (isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
          t ht).isEffectiveCartier.toInvertibleSheaf) :
    s = t := by
  have : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian K Y
  have := isDiscreteValuationRing_stalk_of_smooth K (X := Y)
  have := isClosedImmersion_of_comp_eq_id s hs
  have := isClosedImmersion_of_comp_eq_id t ht
  have : Fact (∀ y : Y, coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := K)⟩
  have hX : ∀ y : Y, coheight y ≤ 1 := Fact.out
  have hlin := (SchemeWeilDivisor.toLineBundleClass_eq_iff hX).mp
    ((toLineBundleClass_neg_ofPoint_eq_mk s
      (Scheme.IsCurveOver.coe_codimensionOnePointOfSection K hs) hX _).trans
      (h.trans (toLineBundleClass_neg_ofPoint_eq_mk t
        (Scheme.IsCurveOver.coe_codimensionOnePointOfSection K ht) hX _).symm))
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff, neg_sub_neg,
    ← WeilDivisor.OrderSystem.linearlyEquivalent_iff] at hlin
  have hx : (Y ↘ Spec (.of K)).residueDegree
      (Scheme.IsCurveOver.codimensionOnePointOfSection K hs : Y) = 1 := by
    simpa only [Scheme.IsCurveOver.coe_codimensionOnePointOfSection] using
      residueDegree_eq_one_of_section hs (IsLocalRing.closedPoint K)
  have hxy := SchemeWeilDivisor.eq_of_linearlyEquivalent_ofPoint_of_genus_pos K hg hx hlin.symm
  have : IsIso ((Y ↘ Spec (.of K)).residueFieldMap (s (IsLocalRing.closedPoint K))) :=
    isIso_residueFieldMap_of_section hs _
  exact hom_ext_of_isIso_residueFieldMap (f := Y ↘ Spec (.of K)) (hs.trans ht.symm)
    (by simpa only [Scheme.IsCurveOver.coe_codimensionOnePointOfSection] using
      congrArg Subtype.val hxy)

/-- On a smooth proper integral curve of positive genus, the dual of the ideal of a rational
point has a one-dimensional space of global sections. -/
theorem finrank_cohomology_zero_dual_ker_eq_one_of_genus_pos (s : Spec (.of K) ⟶ Y)
    (hs : s ≫ (Y ↘ Spec (.of K)) = 𝟙 _)
    (hg : haveI := finiteDimensional_cohomology_one_trivial_of_smooth K Y; 0 < Y.genus K) :
    let hI := (isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier
    Module.finrank K (Scheme.Modules.Cohomology hI.toInvertibleSheaf.dual.obj 0) = 1 := by
  let I := (isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier
  have : IsNoetherian Y := Scheme.IsCurveOver.isNoetherian K Y
  have := isDiscreteValuationRing_stalk_of_smooth K (X := Y)
  have := isClosedImmersion_of_comp_eq_id s hs
  have : Fact (∀ y : Y, coheight y ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := K)⟩
  have hY : ∀ y : Y, coheight y ≤ 1 := Fact.out
  let p := Scheme.IsCurveOver.codimensionOnePointOfSection K hs
  let D : SchemeWeilDivisor Y := WeilDivisor.ofPoint p
  have hI : SchemeWeilDivisor.toLineBundleClass hY (-D) = LineBundleClass.mk I.toInvertibleSheaf :=
    toLineBundleClass_neg_ofPoint_eq_mk s
      (Scheme.IsCurveOver.coe_codimensionOnePointOfSection K hs) hY I
  have hL : SchemeWeilDivisor.toLineBundleClass hY D =
      LineBundleClass.mk I.toInvertibleSheaf.dual := by
    rw [← LineBundleClass.inv_mk, ← hI, SchemeWeilDivisor.toLineBundleClass_neg, inv_inv]
  obtain ⟨e⟩ := (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hY).mp hL
  exact (Scheme.Modules.finrank_cohomology_congr K
      (e.symm ≪≫ eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hY D)) 0).trans
    (SchemeWeilDivisor.finrank_cohomology_zero_sheaf_ofPoint_eq_one_of_genus_pos
      K (by simpa only [p, Scheme.IsCurveOver.coe_codimensionOnePointOfSection] using
        residueDegree_eq_one_of_section hs (IsLocalRing.closedPoint K)) hg)

end AlgebraicGeometry.Scheme.Hom
