/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.MeasureTheory.Function.Coarea.Lipschitz
import TauCeti.Analysis.BoundedVariation.EssentialBoundary
import TauCeti.Analysis.BoundedVariation.Slicing.Criterion
import TauCeti.Analysis.BoundedVariation.Truncation
import TauCeti.Analysis.Calculus.FDeriv.Clamp
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Geometry.MeasureTheory.LevelSet
import TauCeti.MeasureTheory.Covering.EssentialBoundary.LevelSet
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Coarea.Measurability
import TauCeti.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Perimeter and surface measure of level sets

For a locally Lipschitz real function, almost every superlevel set has relative perimeter
equal to the normalized Euclidean Hausdorff measure of the corresponding level surface.
The open domain need not be bounded, and neither the function nor its gradient needs to be
globally integrable. Infinite perimeters and surface measures are allowed.

This identifies the geometric level surfaces in the Lipschitz coarea formula with the
superlevel perimeters in BV coarea. In particular, it permits perimeter inequalities to be
used in level-by-level convex gradient estimates.

For a function `u` that is `C¹` on an open set `Ω`, the identity holds at every regular level,
not only almost every level: in dimension `n ≥ 2`, if `u` has nonzero derivative at every point
of `Ω` where `u = t`, then `P({u > t}; Ω) = Hⁿ⁻¹({u = t} ∩ Ω)`
(`ContDiffOn.perimeter_setOf_lt_eq_euclideanHausdorffMeasure`). Inside `Ω`, the essential
boundary of `{u > t}` is the level set
(`ContinuousOn.essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero`), which has locally finite
`Hⁿ⁻¹` measure (`ContDiffOn.euclideanHausdorffMeasure_setOf_eq_inter_ne_top`). By Federer's
criterion the superlevel set therefore has locally finite perimeter in `Ω`, and De Giorgi's and
Federer's theorems identify its perimeter with `Hⁿ⁻¹` of its essential boundary
(`TauCeti.perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter`).

## Main results

* `LocallyLipschitzOn.ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure`: for `u` locally
  Lipschitz on `Ω`, `P({u > t}; Ω) = Hⁿ⁻¹({u = t} ∩ Ω)` for almost every `t`.
* `ContDiffOn.forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top`: for `u` of
  class `C¹` on `Ω`, the superlevel set `{u > t}` at a level regular on `Ω` has locally finite
  perimeter in `Ω`.
* `ContDiffOn.perimeter_setOf_lt_eq_euclideanHausdorffMeasure`: for `u` of class `C¹` on `Ω`
  and `n ≥ 2`, the same identity at every level regular on `Ω`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, §3.4 and §5.5 (the two coarea formulas and level sets).
* L. Simon, *Lectures on Geometric Measure Theory*, Proc. Centre Math. Anal. 3, 1983, §14
  (sets with `C¹` boundary in an open set).
* H. Federer, *Geometric Measure Theory*, 1969, 4.5.11 (the criterion for finite perimeter).
-/

public section

open MeasureTheory Set Filter Module TopologicalSpace
open scoped ENNReal Topology

namespace LocallyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h : E → ℝ} {Ω : Opens E}

/-- Clipping localizes BV coarea and Lipschitz coarea to the same interval of levels. -/
private theorem setLIntegral_perimeter_Ioo (hh : LocallyLipschitz h) {a b : ℝ} (hab : a < b) :
    ∫⁻ t in Ioo a b, TauCeti.perimeter volume Ω {x | t < h x} =
      ∫⁻ x in Ω, (h ⁻¹' Ioo a b).indicator (fun x ↦ ‖fderiv ℝ h x‖ₑ) x := by
  let v : E → ℝ := fun x ↦ max a (min (h x) b)
  have hv : LocallyLipschitz v := (hh.min_const b).const_max a
  have hshift : v = fun x ↦ max 0 (min (h x - a) (b - a)) + a := by
    funext x
    dsimp [v]
    grind
  have hd (x : E) : fderiv ℝ v x = (h ⁻¹' Ioo a b).indicator (fderiv ℝ h) x := by
    rw [hshift, fderiv_add_const,
      TauCeti.fderiv_max_min_eq_indicator (w := fun y ↦ h y - a)
        (hh.continuous.sub continuous_const) (sub_pos.mpr hab)]
    have hs : (fun y ↦ h y - a) ⁻¹' Ioo 0 (b - a) = h ⁻¹' Ioo a b := by
      simpa only [preimage_sub_const_Ioo, zero_add, sub_add_cancel, Function.comp_def] using
        (preimage_comp (f := h) (g := (· - a)) (s := Ioo 0 (b - a)))
    rw [hs, funext fun x ↦ fderiv_sub_const (𝕜 := ℝ) (f := h) (x := x) a]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico,
    ← TauCeti.totalVariationOn_max_min_const_eq_lintegral_perimeter
      (hh.locallyLipschitzOn.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet),
    hv.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv]
  exact lintegral_congr fun x ↦ by
    rw [hd]
    exact eNorm_indicator_eq_indicator_eNorm (fderiv ℝ h) x

/-- Identification of the two coarea densities when their integral on the domain is finite. -/
private theorem ae_perimeter_eq_surface_of_integrableOn (hh : LocallyLipschitz h)
    (hi : IntegrableOn (fun x ↦ (fderiv ℝ h x).adjoint.normDet) Ω) :
    ∀ᵐ t : ℝ, TauCeti.perimeter volume Ω {x | t < h x} =
      μHE[finrank ℝ E - 1] ((Ω : Set E) ∩ h ⁻¹' {t}) := by
  let P : ℝ → ℝ≥0∞ := fun t ↦ TauCeti.perimeter volume Ω {x | t < h x}
  let S : ℝ → ℝ≥0∞ := fun t ↦ μHE[finrank ℝ E - 1] ((Ω : Set E) ∩ h ⁻¹' {t})
  have hP : Measurable P := TauCeti.measurable_perimeter_setOf_lt hh.continuous.aemeasurable
  have hS : AEMeasurable S :=
    hh.locallyLipschitzOn.aemeasurable_euclideanHausdorffMeasure_inter_preimage
      volume Ω.isOpen.measurableSet.nullMeasurableSet (by simp only [finrank_self]; omega)
  have hPi : ∫⁻ t, P t ≠ ∞ := by
    dsimp [P]
    rw [hh.locallyLipschitzOn.lintegral_perimeter_eq_setLIntegral_enorm_fderiv]
    simpa only [ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm] using
      hi.setLIntegral_lt_top.ne
  have : IsFiniteMeasure (volume.withDensity P) := isFiniteMeasure_withDensity hPi
  have heq : volume.withDensity P = volume.withDensity S := by
    apply Real.measure_ext_Ioo_rat
    intro a b
    rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo]
    by_cases hab : (a : ℝ) < b
    · rw [hh.setLIntegral_perimeter_Ioo hab]
      have hco := hh
        |>.lintegral_euclideanHausdorffMeasure_inter_preimage_eq_lintegral_normDet_adjoint_fderiv
          (s := (Ω : Set E) ∩ h ⁻¹' Ioo (a : ℝ) b)
          (Ω.isOpen.measurableSet.inter
            (hh.continuous.measurable measurableSet_Ioo)).nullMeasurableSet
      have hlevels : (∫⁻ t, μHE[finrank ℝ E - 1]
          (((Ω : Set E) ∩ h ⁻¹' Ioo (a : ℝ) b) ∩ h ⁻¹' {t})) = ∫⁻ t in Ioo (a : ℝ) b, S t := by
        rw [← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro t
        rw [inter_assoc, ← preimage_inter]
        by_cases ht : t ∈ Ioo (a : ℝ) b
        · rw [indicator_of_mem ht, inter_singleton_of_mem ht]
        · rw [indicator_of_notMem ht, inter_singleton_of_notMem ht]
          simp
      simp only [finrank_self, ContinuousLinearMap.normDet_adjoint_eq_norm, ofReal_norm] at hco
      rw [← hlevels, hco, lintegral_indicator (hh.continuous.measurable measurableSet_Ioo),
        Measure.restrict_restrict (hh.continuous.measurable measurableSet_Ioo), inter_comm]
    · simp [Ioo_eq_empty hab]
  exact (withDensity_eq_iff hP.aemeasurable hS hPi).mp heq

/-- For a real function locally Lipschitz on an open domain, almost every superlevel set has
relative perimeter equal to the normalized Hausdorff measure of its level surface there.
Neither the domain nor the function is required to have finite volume or finite variation. -/
theorem _root_.LocallyLipschitzOn.ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure
    (hh : LocallyLipschitzOn Ω h) :
    ∀ᵐ t : ℝ, TauCeti.perimeter volume Ω {x | t < h x} =
      μHE[finrank ℝ E - 1] ((Ω : Set E) ∩ h ⁻¹' {t}) := by
  obtain ⟨U, hUc, hUΩ, hmono, hUunion, -⟩ :=
    Ω.exists_monotone_isCompact_closure_iUnion_eq
  have hU : (⨆ n, U n) = Ω := Opens.ext (by rw [Opens.coe_iSup, hUunion])
  have hae (n : ℕ) : ∀ᵐ t : ℝ, TauCeti.perimeter volume (U n) {x | t < h x} =
      μHE[finrank ℝ E - 1] ((U n : Set E) ∩ h ⁻¹' {t}) := by
    obtain ⟨K, hK⟩ := (hh.mono (hUΩ n)).exists_lipschitzOnWith_of_compact (hUc n)
    obtain ⟨g, hg, heq⟩ := hK.extend_real
    have hagree : EqOn h g (U n) := heq.mono subset_closure
    have hi := (hg.locallyLipschitz.integrableOn_normDet_adjoint_fderiv_of_isCompact
      (hUc n)).mono_set subset_closure
    filter_upwards [hg.locallyLipschitz.ae_perimeter_eq_surface_of_integrableOn hi] with t ht
    have hper : TauCeti.perimeter volume (U n) {x | t < h x} =
        TauCeti.perimeter volume (U n) {x | t < g x} :=
      TauCeti.perimeter_congr_of_inter_eq
        ((inter_comm _ _).trans ((hagree.inter_preimage_eq (Ioi t)).trans (inter_comm _ _)))
    have hsurface : (U n : Set E) ∩ h ⁻¹' {t} = (U n : Set E) ∩ g ⁻¹' {t} :=
      hagree.inter_preimage_eq {t}
    rw [hper, hsurface]
    exact ht
  filter_upwards [ae_all_iff.mpr hae] with t ht
  rw [← hU, TauCeti.perimeter_iSup hmono.directed_le]
  simp_rw [ht]
  have hunion : (⋃ n, (U n : Set E) ∩ h ⁻¹' {t}) = (Ω : Set E) ∩ h ⁻¹' {t} := by
    rw [← iUnion_inter, ← Opens.coe_iSup, hU]
  rw [hU, ← hunion]
  exact (Monotone.measure_iUnion (fun n m hnm ↦
    inter_subset_inter_left _ (hmono hnm))).symm

/-- For a globally locally Lipschitz real function, almost every superlevel set has relative
perimeter equal to the normalized Hausdorff measure of its level surface in any open domain. -/
theorem ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure (hh : LocallyLipschitz h)
    (Ω : Opens E) :
    ∀ᵐ t : ℝ, TauCeti.perimeter volume Ω {x | t < h x} =
      μHE[finrank ℝ E - 1] ((Ω : Set E) ∩ h ⁻¹' {t}) :=
  hh.locallyLipschitzOn.ae_perimeter_setOf_lt_eq_euclideanHausdorffMeasure

end LocallyLipschitz

namespace ContinuousOn

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsLocallyFiniteMeasure μ] {u : X → ℝ} {U : Set X}

/-- The indicator of a superlevel set `{u > t}` of a function continuous on an open set `U` is
locally integrable on `U`. -/
theorem locallyIntegrableOn_indicator_setOf_lt (hu : ContinuousOn u U) (hU : IsOpen U) (t : ℝ) :
    LocallyIntegrableOn ({x | t < u x}.indicator (1 : X → ℝ)) U μ := by
  refine locallyIntegrableOn_indicator_const
    ((nullMeasurableSet_restrict hU.measurableSet.nullMeasurableSet).2 ?_) 1
  rw [inter_comm]
  exact (hu.isOpen_inter_preimage hU isOpen_Ioi).nullMeasurableSet

end ContinuousOn

namespace ContDiffOn

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {u : E → ℝ} {Ω : Opens E} {t : ℝ}

/-- **A regular superlevel set has locally finite perimeter.** If `u` is `C¹` on an open set `Ω`
and `t` is a regular level of `u` on `Ω`, so that `u` has nonzero derivative at every point of `Ω`
where `u = t`, then every compact subset of `Ω` has an open neighbourhood in which `{u > t}` has
finite perimeter. -/
theorem forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top
    (hu : ContDiffOn ℝ 1 u Ω) (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) (K : Set E)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn volume U ({x | t < u x}.indicator 1) ≠ ∞ := by
  -- Inside `Ω` the superlevel set agrees with the open set `s`.
  set s := {x | t < u x} ∩ (Ω : Set E)
  have hs : NullMeasurableSet s volume := by
    rw [show s = (Ω : Set E) ∩ u ⁻¹' Ioi t from inter_comm _ _]
    exact (hu.continuousOn.isOpen_inter_preimage Ω.isOpen isOpen_Ioi).nullMeasurableSet
  -- Inside `Ω`, the essential boundary of `s` is the level set.
  have hbd : essentialBoundary volume s ∩ Ω = {x | u x = t} ∩ Ω := by
    rw [← hu.continuousOn.essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero (μ := volume)
      Ω.isOpen hreg]
    ext x
    exact and_congr_left fun hx ↦
      mem_essentialBoundary_inter_iff_of_mem_nhds (Ω.isOpen.mem_nhds hx)
  -- Federer's criterion and the local finiteness of `Hⁿ⁻¹` on the level set give `s` finite
  -- perimeter near `K`.
  obtain ⟨U, hKU, hU⟩ :=
    exists_perimeter_ne_top_of_euclideanHausdorffMeasure_essentialBoundary_inter_ne_top hs
      (fun K' hK' hK'Ω ↦ ne_top_of_le_ne_top
        (hu.euclideanHausdorffMeasure_setOf_eq_inter_ne_top Ω.isOpen hreg hK' hK'Ω)
        (measure_mono fun x hx ↦ ⟨(hbd.subset ⟨hx.1, hK'Ω hx.2⟩).1, hx.2⟩)) hK hKΩ
  -- In `U ⊓ Ω` the superlevel set agrees with `s`.
  refine ⟨U ⊓ Ω, subset_inter hKU hKΩ, ?_⟩
  rw [← perimeter_def, perimeter_congr_of_inter_eq (t := s)
    (by simp only [s, Opens.coe_inf, inter_assoc, inter_left_comm (Ω : Set E), inter_self])]
  exact ne_top_of_le_ne_top hU (perimeter_mono inf_le_left)

/-- **The perimeter of a regular superlevel set is the surface measure of the level set.** In
dimension `n ≥ 2`, if `u` is `C¹` on an open set `Ω` and `t` is a regular level of `u` on `Ω`, so
that `u` has nonzero derivative at every point of `Ω` where `u = t`, then
`P({u > t}; Ω) = Hⁿ⁻¹({u = t} ∩ Ω)`, finite or infinite. Neither `Ω` nor the level set needs to
be bounded. -/
theorem perimeter_setOf_lt_eq_euclideanHausdorffMeasure (hn : 2 ≤ finrank ℝ E)
    (hu : ContDiffOn ℝ 1 u Ω) (hreg : ∀ x ∈ Ω, u x = t → fderiv ℝ u x ≠ 0) :
    perimeter volume Ω {x | t < u x} = μHE[finrank ℝ E - 1] ({x | u x = t} ∩ Ω) := by
  rw [perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter hn
    (hu.continuousOn.locallyIntegrableOn_indicator_setOf_lt Ω.isOpen t)
    (hu.forall_isCompact_exists_totalVariationOn_indicator_setOf_lt_ne_top hreg),
    hu.continuousOn.essentialBoundary_setOf_lt_inter_eq_of_fderiv_ne_zero Ω.isOpen hreg]

end ContDiffOn
