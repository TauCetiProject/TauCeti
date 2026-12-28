/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RationalPoint.Degree
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ZeroLocus
public import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Characterization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# The ideal sheaf of a rational point

On an integral regular curve, the ideal sheaf of a closed field-valued point is canonically
isomorphic to the divisor sheaf `𝒪_X(-x)`. The comparison identifies both inclusions into the
sheaf of rational functions. It therefore connects points presented as closed immersions with
points presented as Weil divisors, without choosing a local parameter.

For a rational point on a proper curve, the ideal line bundle has Euler-characteristic degree
`-1`. Its dual is the degree-one line bundle used by the Abel map. The sheaf comparison needs
only a closed immersion from a field spectrum and dimension at most one; the degree calculation
additionally uses a section of the structure morphism and finite-dimensional `H¹(X, 𝒪_X)`.

The line bundle `𝒪_X(x)` of a rational point commutes with base change along an extension of
fields: its pullback is the line bundle of the base-changed point
(`TauCeti.AlgebraicGeometry.SchemeWeilDivisor.pullback_toLineBundleClass_ofPoint`).

## References

* R. Hartshorne, *Algebraic Geometry*, II.6 and IV.1: the ideal sheaf of a point on a nonsingular
  curve is `𝒪_X(-x)`, and `deg 𝒪_X(x) = [κ(x) : k]`.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (s : Spec (.of k) ⟶ X) [IsClosedImmersion s]

private lemma mem_ker_sections_iff_notMem_basicOpen {U : X.Opens} (a : Γ(X, U)) :
    a ∈ s.ker.sections U ↔ s (IsLocalRing.closedPoint k) ∉ X.basicOpen a := by
  have hpre : s ⁻¹ᵁ X.basicOpen a = ⊥ ↔
      s (IsLocalRing.closedPoint k) ∉ X.basicOpen a := by
    have hrange : Set.range s = {s (IsLocalRing.closedPoint k)} :=
      Set.range_eq_singleton fun z ↦ congrArg s (Subsingleton.elim z _)
    rw [← TopologicalSpace.Opens.coe_eq_empty, Scheme.Hom.coe_preimage,
      Set.preimage_eq_empty_iff, hrange, Set.disjoint_singleton_right]
    rfl
  rw [mem_ker_sections_iff, ← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
  exact hpre

variable [IsIntegral X] [IsLocallyNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {x : CodimensionOnePoint X} (hx : (x : X) = s (IsLocalRing.closedPoint k))

include hx in
private lemma toRationalFunctions_app_mem_sections_neg_point_iff
    (U : X.Opens) (a : Γ(X, U)) :
    Scheme.Modules.Hom.app (Scheme.toRationalFunctions X) U a ∈
        SchemeWeilDivisor.sections (-WeilDivisor.ofPoint x) U ↔ a ∈ s.ker.sections U := by
  rw [mem_ker_sections_iff_notMem_basicOpen]
  by_cases ha : a = 0
  · subst a
    simp
  by_cases hxU : (x : X) ∈ U
  · have : Nonempty U := ⟨⟨x, hxU⟩⟩
    have haF : X.germToFunctionField U a ≠ 0 :=
      fun h ↦ ha (X.germToFunctionField_injective U (by simpa using h))
    rw [SchemeWeilDivisor.mem_sections_iff,
      Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
    simp only [haF, false_or]
    constructor
    · intro h
      have hpos := h x hxU
      simp only [WeilDivisor.coeff_neg, WeilDivisor.coeff_ofPoint_self, neg_neg] at hpos
      have hzero := (Scheme.ord_germToFunctionField_pos_iff ha hxU x.property).mp
        (by omega)
      simpa [Scheme.zeroLocus_singleton, hx] using hzero
    · intro h y hy
      by_cases hyx : y = x
      · subst y
        have hzero : (x : X) ∈ X.zeroLocus {a} := by
          simpa [Scheme.zeroLocus_singleton, hx] using h
        have hpos := (Scheme.ord_germToFunctionField_pos_iff ha hxU x.property).mpr hzero
        simp only [WeilDivisor.coeff_neg, WeilDivisor.coeff_ofPoint_self, neg_neg]
        omega
      · simpa [WeilDivisor.coeff_ofPoint_of_ne hyx] using
          Scheme.ord_germToFunctionField_nonneg a hy
  · have hnot : s (IsLocalRing.closedPoint k) ∉ X.basicOpen a := by
      rw [← hx]
      exact fun h ↦ hxU (X.basicOpen_le a h)
    simp only [hnot, not_false_eq_true, iff_true]
    refine SchemeWeilDivisor.mem_sections.mpr fun y hy ↦ ?_
    have : Nonempty U := ⟨⟨y, hy⟩⟩
    have hyx : y ≠ x := fun h ↦ hxU (h ▸ hy)
    rw [Scheme.rationalFunctionsEquiv_toRationalFunctions_app]
    simpa [WeilDivisor.coeff_ofPoint_of_ne hyx] using
      Or.inr (Scheme.ord_germToFunctionField_nonneg a hy)

variable (hX : ∀ y : X, coheight y ≤ 1)

private def kerToNegPoint : s.ker.sheaf ⟶ SchemeWeilDivisor.sheaf (-WeilDivisor.ofPoint x) :=
  SchemeWeilDivisor.sheafLift _ (s.ker.sheafι ≫ Scheme.toRationalFunctions X)
    fun U a ↦ (toRationalFunctions_app_mem_sections_neg_point_iff s hx U _).mpr
      (s.ker.sheafι_app_mem U a)

include hX in
private lemma isIso_kerToNegPoint : IsIso (kerToNegPoint s hx) := by
  apply SchemeWeilDivisor.isIso_sheafLift
  · intro U
    exact (Scheme.toRationalFunctions_app_injective U).comp (s.ker.sheafι_app_injective U)
  · intro U a ha
    have hzero := SchemeWeilDivisor.sections_mono
      (neg_nonpos.mpr (WeilDivisor.ofPoint_nonneg x)) U ha
    obtain ⟨b, rfl⟩ := (SchemeWeilDivisor.mem_sections_zero_iff (fun y _ ↦ hX y) a).mp hzero
    have hb := (toRationalFunctions_app_mem_sections_neg_point_iff s hx U b).mp ha
    refine ⟨s.ker.sectionMk b hb, ?_⟩
    simpa only [ConcreteCategory.comp_apply, Scheme.IdealSheafData.sheafι_app_sectionMk] using
      ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app (U := U) s.ker.sheafι
        (Scheme.toRationalFunctions X)) (s.ker.sectionMk b hb)

/-- The ideal sheaf of a closed field-valued point on a regular integral curve is `𝒪_X(-x)`.
The comparison respects the embeddings into rational functions (`kerSheafIsoNegPoint_hom_ι`).
The dimension bound is only needed to recover regular functions from rational sections. -/
def kerSheafIsoNegPoint : s.ker.sheaf ≅ SchemeWeilDivisor.sheaf (-WeilDivisor.ofPoint x) :=
  haveI := isIso_kerToNegPoint s hx hX
  asIso (kerToNegPoint s hx)

/-- The comparison from the ideal sheaf of a point to `𝒪_X(-x)` sends a regular function to
the same rational function. -/
@[reassoc (attr := simp)]
lemma kerSheafIsoNegPoint_hom_ι :
    (kerSheafIsoNegPoint s hx hX).hom ≫ SchemeWeilDivisor.sheafι (-WeilDivisor.ofPoint x) =
      s.ker.sheafι ≫ Scheme.toRationalFunctions X :=
  SchemeWeilDivisor.sheafLift_ι _ _ _

include hx hX in
omit [IsLocallyNoetherian X] in
/-- The ideal line-bundle class of a closed field-valued point is the class of its negative
point divisor. This identifies the ideal-sheaf and Weil-divisor presentations in the Picard
group. -/
theorem toLineBundleClass_neg_ofPoint_eq_mk [IsNoetherian X]
    (hI : s.ker.IsEffectiveCartier) :
    SchemeWeilDivisor.toLineBundleClass hX (-WeilDivisor.ofPoint x) =
      LineBundleClass.mk hI.toInvertibleSheaf := by
  apply (SchemeWeilDivisor.toLineBundleClass_eq_mk_iff hX).mpr
  exact ⟨eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX _) ≪≫
    (kerSheafIsoNegPoint s hx hX).symm ≪≫ eqToIso hI.toInvertibleSheaf_obj.symm⟩

include hx hX in
omit [IsLocallyNoetherian X] in
/-- The ideal sheaf of a closed field-valued point on a regular integral curve is effective
Cartier, since it is isomorphic to the invertible sheaf `𝒪_X(-x)`. -/
theorem isEffectiveCartier_ker_of_coheight_le_one [AlgebraicGeometry.IsNoetherian X] :
    s.ker.IsEffectiveCartier := by
  have : SheafOfModules.isInvertible X s.ker.sheaf :=
    (SheafOfModules.isInvertible X).prop_of_iso (s.kerSheafIsoNegPoint hx hX).symm
      (SchemeWeilDivisor.toInvertibleSheaf_obj hX _ ▸
        (SchemeWeilDivisor.toInvertibleSheaf hX (-WeilDivisor.ofPoint x)).property)
  exact s.ker.isEffectiveCartier_of_isInvertible_sheaf

include hx hX in
/-- The ideal line bundle of a rational point on a proper regular integral curve has
Euler-characteristic degree `-1`. -/
theorem eulerDegree_ker [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (hI : s.ker.IsEffectiveCartier) : hI.toInvertibleSheaf.eulerDegree k = -1 := by
  let e := eqToIso hI.toInvertibleSheaf_obj ≪≫ kerSheafIsoNegPoint s hx hX
  rw [InvertibleSheaf.eulerDegree_eq_relativeDegree k hX e,
    map_neg, relativeDegree_ofPoint_of_section hs hx]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
  [ConnectedSpace X] (s : Spec (.of k) ⟶ X)
  (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))

/-- On a connected smooth proper curve, the ideal line bundle of a rational point has degree
`-1`. The geometric hypotheses supply discrete valuation stalks and finite-dimensional
cohomology, without a perfect-field assumption. -/
@[simp]
theorem eulerDegree_ker_of_smooth :
    let hI := (isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier
    hI.toInvertibleSheaf.eulerDegree k = -1 := by
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have hcurve := Scheme.IsCurveOver.of_smooth_of_connected k X
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  have := AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id s hs
  have hdim := hcurve.topologicalKrullDim_eq_one
  have := finiteDimensional_cohomology_one_trivial_of_isProper k hdim
  exact eulerDegree_ker s (Scheme.IsCurveOver.coe_codimensionOnePointOfSection k hs)
    (fun y ↦ by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans hdim.le)
    hs (isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier

/-- The dual of the ideal line bundle of a rational point has degree one on a
connected smooth proper curve. This is the class `𝒪_X(x)` used by the Abel map. -/
@[simp]
theorem eulerDegree_dual_ker_of_smooth :
    let hI := (isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier
    (InvertibleSheaf.dual hI.toInvertibleSheaf).eulerDegree k = 1 := by
  let hI := (isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension s hs).isEffectiveCartier
  let a := LineBundleClass.mk hI.toInvertibleSheaf
  have ha : LineBundleClass.eulerDegree k a = -1 := by
    rw [LineBundleClass.eulerDegree_mk]
    exact eulerDegree_ker_of_smooth s hs
  have h := LineBundleClass.eulerDegree_mul_of_smooth k a a⁻¹
  simp only [mul_inv_cancel, LineBundleClass.eulerDegree_one, ha] at h
  have hinv : LineBundleClass.eulerDegree k a⁻¹ = 1 := by omega
  simpa only [a, LineBundleClass.inv_mk, LineBundleClass.eulerDegree_mk] using hinv

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

open AlgebraicGeometry.Scheme.Hom

/-- **The line bundle of a rational point commutes with base change.** Let `X` be an integral
Noetherian scheme of dimension at most one whose local rings at codimension-one points are discrete
valuation rings, `x` the point of a section of `p : X ⟶ Spec k`, and `Y` a base change of `X` along
`t : Spec K ⟶ Spec k`, with projection `g : Y ⟶ X`, satisfying the same hypotheses. If `y` is a
point of `Y` over `x`, then the pullback of the class of `𝒪_X(x)` is the class of `𝒪_Y(y)`. -/
theorem pullback_toLineBundleClass_ofPoint {k K : Type u} [Field k] [Field K]
    {X Y : Scheme.{u}} [IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [IsIntegral Y] [AlgebraicGeometry.IsNoetherian Y]
    [∀ z : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (z : X))]
    [∀ z : CodimensionOnePoint Y, IsDiscreteValuationRing (Y.presheaf.stalk (z : Y))]
    (hX : ∀ z : X, coheight z ≤ 1) (hY : ∀ z : Y, coheight z ≤ 1)
    {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)} {t : Spec (.of K) ⟶ Spec (.of k)} {g : Y ⟶ X}
    (H : IsPullback g q p t) {s : Spec (.of k) ⟶ X} (hs : s ≫ p = 𝟙 _)
    {x : CodimensionOnePoint X} {y : CodimensionOnePoint Y}
    (hx : (x : X) = s (IsLocalRing.closedPoint k)) (hy : g y = x) :
    LineBundleClass.pullback g (toLineBundleClass hX (WeilDivisor.ofPoint x)) =
      toLineBundleClass hY (WeilDivisor.ofPoint y) := by
  -- The base change `s'` of the section `s` passes through `y`, the only point over `x`.
  have hw : (t ≫ s) ≫ p = 𝟙 _ ≫ t := by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  let s' : Spec (.of K) ⟶ Y := H.lift (t ≫ s) (𝟙 _) hw
  have hs' : s' ≫ q = 𝟙 _ := H.lift_snd _ _ _
  have hg : s' ≫ g = t ≫ s := H.lift_fst _ _ _
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback
    (H.of_sections hs hs' hg).flip (IsLocalRing.closedPoint k) (y : Y) (hy.trans hx).symm
  have hy' : (y : Y) = s' (IsLocalRing.closedPoint K) :=
    hz.symm.trans (congrArg s' (Subsingleton.elim z _))
  have := _root_.AlgebraicGeometry.isClosedImmersion_of_comp_eq_id p s hs
  have := _root_.AlgebraicGeometry.isClosedImmersion_of_comp_eq_id q s' hs'
  have hI := isEffectiveCartier_ker_of_coheight_le_one s hx hX
  have hJ := isEffectiveCartier_ker_of_coheight_le_one s' hy' hY
  have hker := H.ker_eq_comap_of_comp_eq_id hs hs' hg
  -- Compare the inverse classes, which are those of the ideal sheaves of the two sections.
  rw [← inv_inj, ← LineBundleClass.pullback_inv, ← toLineBundleClass_neg, ← toLineBundleClass_neg,
    s.toLineBundleClass_neg_ofPoint_eq_mk hx hX hI,
    s'.toLineBundleClass_neg_ofPoint_eq_mk hy' hY hJ,
    hI.pullback_mk_toInvertibleSheaf (hker ▸ hJ)]
  simp only [hker]

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor
