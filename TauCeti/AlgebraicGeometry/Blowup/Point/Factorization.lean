/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
public import TauCeti.RingTheory.Ideal.AffineBlowup.RegularPair
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.Cohomology
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Affine charts and descent through regular surface point blowups

An affine chart of a regular parameter pair contains the generic point of the exceptional fibre.
The chart presentation supplies a transcendental residue ratio at that point. A morphism sending
the exceptional generic point to a closed point descends through the point blowup.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme.IdealSheafData

attribute [local instance] specializationOrder

universe u
/-! ### Exceptional generic points and affine blowup charts -/
namespace AlgebraicGeometry.Scheme.IdealSheafData
variable {Y : Scheme.{u}}

/-- If `a, g` generate `𝔪_y` and the exceptional chart ideal is a non-maximal prime over
`𝔪_y`, there is a chart morphism `Spec B ⟶ Bl_y Y` over `Y` sending that prime to `η`, the unique
non-closed point of `Bl_y Y` over `y`. -/
theorem exists_comp_blowupToBase_eq_and_apply_eq_of_affineBlowupChart
    {y : Y} (hy : IsClosed ({y} : Set Y))
    {η : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup}
    (hη_uniq : ∀ q : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup,
      (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase q = y →
      ¬ IsClosed ({q} : Set _) → q = η)
    {a g : Y.presheaf.stalk y} (hgen : Ideal.span {a, g} = maximalIdeal (Y.presheaf.stalk y))
    [(TauCeti.affineBlowupChartExceptionalIdeal a g).IsPrime]
    (h𝔭_nmax : ¬ (TauCeti.affineBlowupChartExceptionalIdeal a g).IsMaximal) :
    ∃ c : Spec (.of (TauCeti.affineBlowupChart a g)) ⟶
      (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup,
      c ≫ (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase =
        Spec.map (CommRingCat.ofHom
        (algebraMap (Y.presheaf.stalk y) (TauCeti.affineBlowupChart a g))) ≫
          Y.fromSpecStalk y ∧
      c ⟨TauCeti.affineBlowupChartExceptionalIdeal a g, inferInstance⟩ = η := by
  let P := vanishingIdeal ⟨closure {y}, isClosed_closure⟩
  let R := Y.presheaf.stalk y; let ψ := Y.fromSpecStalk y
  have hunder := (TauCeti.comap_affineBlowupChartExceptionalIdeal_eq_maximalIdeal hgen).symm
  let J := P.comap ψ
  have hJ_top : equivOfIsAffine J = (maximalIdeal R).map (Scheme.ΓSpecIso R).inv.hom := by
    rw [equivOfIsAffine_apply, P.ideal_comap_fromSpecStalk_top y,
      stalkIdeal_vanishingIdeal_closure_singleton_self]
  have hJ : J = ofIdealSpec (maximalIdeal R) := by
    rw [← equivOfIsAffine.symm_apply_apply J, hJ_top, equivOfIsAffine_symm_apply]
  have ha_mem : a ∈ Ideal.span {a, g} := Ideal.subset_span (Set.mem_insert _ _)
  let B := TauCeti.affineBlowupChart a g; let 𝔭 := TauCeti.affineBlowupChartExceptionalIdeal a g
  let chart : Spec (.of B) ⟶ J.blowup :=
    affineBlowupι (Localization.Away a) ha_mem ≫
      J.blowupChartSpec (𝟙 (Spec R)) (by simpa [hgen] using hJ)
  let c : Spec (.of B) ⟶ P.blowup := chart ≫ P.blowupMap ψ
  have hchart_base : chart ≫ J.blowupToBase = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [Category.assoc, J.blowupChartSpec_blowupToBase]
    exact (congrArg (affineBlowupι (Localization.Away a) ha_mem ≫ ·) (Category.comp_id _)).trans
      (affineBlowupι_toSpecCoeff (Localization.Away a) ha_mem)
  have hc_base : c ≫ P.blowupToBase = Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ ψ := by
    rw [show c ≫ P.blowupToBase = chart ≫ (P.blowupMap ψ ≫ P.blowupToBase) from
      Category.assoc _ _ _, ← (P.isPullback_blowupMap_of_flat ψ).w, ← Category.assoc, hchart_base]
  have hpt (q : Ideal B) [q.IsPrime] (hq : maximalIdeal R ≤ q.comap (algebraMap R B)) :
      J.blowupToBase (chart ⟨q, inferInstance⟩) = closedPoint R := by
    have h1 := (Scheme.Hom.comp_apply chart J.blowupToBase ⟨q, inferInstance⟩).symm.trans
      (congrArg (fun k ↦ k ⟨q, inferInstance⟩) hchart_base)
    rw [h1]
    exact PrimeSpectrum.ext (le_antisymm
      (IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top _ Ideal.IsPrime.ne_top')) hq)
  refine ⟨c, hc_base, hη_uniq _ ?_ ?_⟩
  · have h1 := (Scheme.Hom.comp_apply c P.blowupToBase ⟨𝔭, inferInstance⟩).symm.trans
      ((congrArg (fun k ↦ k ⟨𝔭, inferInstance⟩) hc_base).trans (Scheme.Hom.comp_apply _ ψ _))
    rw [h1, show Spec.map (CommRingCat.ofHom (algebraMap R B)) ⟨𝔭, inferInstance⟩ = closedPoint R
      from PrimeSpectrum.ext hunder.symm, Y.fromSpecStalk_closedPoint]
  · obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal 𝔭 Ideal.IsPrime.ne_top'
    have hspec : (⟨𝔭, inferInstance⟩ : Spec (.of B)) ⤳ ⟨𝔪, h𝔪.isPrime⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hle
    intro hcl
    have heq : c ⟨𝔭, inferInstance⟩ = c ⟨𝔪, h𝔪.isPrime⟩ :=
      (Set.mem_singleton_iff.mp (hcl.closure_eq ▸ (hspec.map c.continuous).mem_closure)).symm
    have hpm : (⟨𝔭, inferInstance⟩ : Spec (.of B)) = ⟨𝔪, h𝔪.isPrime⟩ :=
      chart.isOpenEmbedding.injective
        (eq_of_blowupMap_fromSpecStalk_eq hy heq (hpt 𝔭 hunder.le)
          (hpt 𝔪 (hunder.le.trans (Ideal.comap_mono hle))))
    have hp_eq : TauCeti.affineBlowupChartExceptionalIdeal a g = 𝔪 :=
      congrArg PrimeSpectrum.asIdeal hpm
    exact h𝔭_nmax (hp_eq.symm ▸ h𝔪)

/-- At the generic point `η` of the exceptional projective line over a closed regular surface point
`y`, there is a regular system of parameters `(a, g)` of `𝒪_{Y,y}` such that `a` generates `𝔪_η`
and the ratio `t = g / a` in `𝒪_η` has residue transcendental over `κ(y)`. -/
theorem exists_regular_pair_transcendental_residue_ratio_stalk_exceptional
    [IsLocallyNoetherian Y] {y : Y} (hy : IsClosed ({y} : Set Y))
    [IsRegularLocalRing (Y.presheaf.stalk y)] (hdim : ringKrullDim (Y.presheaf.stalk y) = 2)
    {η : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup}
    (hη_p : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase η = y)
    (hη_co : coheight η = 1)
    (hη_uniq : ∀ q : (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowup,
      (vanishingIdeal ⟨closure {y}, isClosed_closure⟩).blowupToBase q = y →
      ¬ IsClosed ({q} : Set _) → q = η) :
    let P := vanishingIdeal ⟨closure {y}, isClosed_closure⟩
    letI := P.blowupToBase.stalkAlgebraOfApplyEq hη_p
    let bη := algebraMap (Y.presheaf.stalk y) (P.blowup.presheaf.stalk η)
    letI : IsLocalHom bη := P.blowupToBase.isLocalHom_algebraMap_stalkAlgebraOfApplyEq hη_p
    ∃ (a g : Y.presheaf.stalk y)
      (t : P.blowup.presheaf.stalk η),
      Ideal.span {a, g} = maximalIdeal (Y.presheaf.stalk y) ∧
      Ideal.span {bη a} =
        maximalIdeal (P.blowup.presheaf.stalk η) ∧
      bη g = t * bη a ∧ ∀ q : Polynomial (ResidueField (Y.presheaf.stalk y)),
        q.eval₂ (ResidueField.map bη) (IsLocalRing.residue _ t) = 0 → q = 0 := by
  let P := vanishingIdeal ⟨closure {y}, isClosed_closure⟩; let R := Y.presheaf.stalk y
  obtain ⟨a, g, hgen, hreg, -⟩ := TauCeti.IsRegularLocalRing.exists_regular_pair_maximalIdeal hdim
  have : (Ideal.span {a, g}).IsMaximal := hgen.symm ▸ maximalIdeal.isMaximal R
  have h𝔭 := Ideal.isPrime_span_algebraMap_affineBlowup (Localization.Away a) hreg
  let := h𝔭
  have h𝔭_nmax := Ideal.not_isMaximal_span_algebraMap_affineBlowup (Localization.Away a) hreg
  have hunder := (TauCeti.comap_affineBlowupChartExceptionalIdeal_eq_maximalIdeal hgen).symm
  obtain ⟨c, hc_base, hc_η⟩ :=
    exists_comp_blowupToBase_eq_and_apply_eq_of_affineBlowupChart hy hη_uniq hgen h𝔭_nmax
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian P.blowupToBase
  have : IsRegularLocalRing (P.blowup.presheaf.stalk η) :=
    isRegularLocalRing_stalk_blowup_vanishingIdeal_closure_singleton hdim hη_p
  have : IsDiscreteValuationRing (P.blowup.presheaf.stalk η) :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
      (by rw [ringKrullDim_stalk_eq_coheight, hη_co, WithBot.coe_one])
  let := P.blowupToBase.stalkAlgebraOfApplyEq hη_p
  let bη := algebraMap R (P.blowup.presheaf.stalk η)
  have : IsLocalHom bη := P.blowupToBase.isLocalHom_algebraMap_stalkAlgebraOfApplyEq hη_p
  let pB : PrimeSpectrum.Top (TauCeti.affineBlowupChart a g) :=
    ⟨TauCeti.affineBlowupChartExceptionalIdeal a g, h𝔭⟩
  have : IsLocalization.AtPrime ((structurePresheafInCommRingCat _).stalk pB) pB.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (R := TauCeti.affineBlowupChart a g) pB
  have : IsLocalRing ((structurePresheafInCommRingCat (TauCeti.affineBlowupChart a g)).stalk pB) :=
    IsLocalization.AtPrime.isLocalRing _ pB.asIdeal
  let α : P.blowup.presheaf.stalk η →+* (structurePresheafInCommRingCat _).stalk pB :=
    @algebraMap _ _ _ _ (c.stalkAlgebraOfApplyEq hc_η)
  have : IsLocalHom α := c.isLocalHom_algebraMap_stalkAlgebraOfApplyEq hc_η
  have hα : α = _ := c.algebraMap_stalkAlgebraOfApplyEq hc_η
  have hbη : bη = _ := P.blowupToBase.algebraMap_stalkAlgebraOfApplyEq hη_p
  obtain ⟨t, hspan_a, ht, htr⟩ :=
    TauCeti.IsLocalRing.span_singleton_eq_maximalIdeal_and_exists_transcendental_residue_ratio
      hreg hgen bη α (fun x ↦ by
        rw [hα, hbη]
        simpa only [TopCat.Presheaf.stalkCongr_hom] using!
          Scheme.Hom.stalkMap_stalkMap_apply_eq_toStalk_algebraMap
            P.blowupToBase c hc_base hc_η hη_p hunder x)
  exact ⟨a, g, t, hgen, hspan_a, ht, htr⟩

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A morphism that sends the exceptional generic point to a closed point descends along the
projection of the regular point blowup. -/
theorem exists_factor_blowup_of_closure_eq_preimage_of_isClosed_apply
    {W' Z Y : Scheme.{u}} [IsLocallyNoetherian W'] {p : W'} (hp : IsClosed ({p} : Set W'))
    [IsRegularLocalRing (W'.presheaf.stalk p)] (hdim : ringKrullDim (W'.presheaf.stalk p) = 2)
    {η : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup}
    (hcl : closure {η} = (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase ⁻¹' {p})
    (g : (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowup ⟶ Z)
    (hgη : IsClosed ({g η} : Set Z))
    (b : Z ⟶ Y) (h : W' ⟶ Y)
    (hcomm : g ≫ b = (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase ≫ h) :
    ∃ g' : W' ⟶ Z,
      (vanishingIdeal ⟨closure {p}, isClosed_closure⟩).blowupToBase ≫ g' = g ∧ g' ≫ b = h := by
  let P := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
  have hfac : Function.FactorsThrough g P.blowupToBase := fun x y hxy ↦ by
    by_cases hx : P.blowupToBase x = p
    · have hpt (z : P.blowup) (hz : P.blowupToBase z = p) : g z = g η := by
        have h := image_closure_subset_closure_image g.continuous ⟨z, by rwa [hcl], rfl⟩
        rw [Set.image_singleton, hgη.closure_eq, Set.mem_singleton_iff] at h; exact h
      exact (hpt x hx).trans (hpt y (hxy.symm.trans hx)).symm
    · exact congrArg g (subsingleton_preimage_blowupToBase_vanishingIdeal_closure_singleton
        hp hdim hx rfl hxy.symm)
  have : IsContraction P.blowupToBase := by
    have hc := isContraction_blowupToBase_ker_fromSpecResidueField hp hdim
    rw [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p] at hc
    exact hc
  have hisoApp := IsContraction.isIso_app (f := P.blowupToBase)
  have hq := P.blowupToBase.isClosedMap.isQuotientMap
    P.blowupToBase.continuous P.blowupToBase.surjective
  let g' := P.blowupToBase.descOfIsQuotientMap hq hisoApp g hfac
  exact ⟨g', P.blowupToBase.comp_descOfIsQuotientMap hq hisoApp g hfac,
    P.blowupToBase.descOfIsQuotientMap_comp_eq hq hisoApp g hfac hcomm⟩

end AlgebraicGeometry.Scheme.IdealSheafData
