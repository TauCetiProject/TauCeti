/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.LogLogTraceExample
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Atlas.ClosedDisc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Sobolev.Local.LogLogExample
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Local.Wkp
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto

/-!
# A native Sobolev section without a bounded boundary reading on the closed disc

The scalar function `log log (4 / ‖1 - z‖)` gives a native section of `W^{1,2}` of the
trivial real line on `CenteredClosedDisc`. In every finite atlas, a chart containing the
boundary point `1` has a chart value outside `L^∞`. The example reads the same function as
`TauCeti.W1p.exists_logLogTraceExample` in the finite-atlas carrier.

The local Sobolev regularity of the ambient translated profile persists under the inverse
Cayley maps. Their domains contain the compact half-chart closures, so the native atlas
reconstruction applies to the local Sobolev readings.
-/

public section

noncomputable section

open Bundle Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.CenteredClosedDisc

local notation "Disc" => CenteredClosedDisc
local notation "Atlas" => FiniteBundleAtlas ClosedUpperHalfPlane Disc ℝ (Trivial Disc ℝ)

/-- The scalar log-log profile on the native closed disc, as a section of the trivial real line. -/
def logLogTraceSection (z : Disc) : Trivial Disc ℝ z :=
  logLogTraceExample (z : ℂ)

/-- The section has the value of the planar log-log function in the original disc coordinate. -/
@[simp]
theorem logLogTraceSection_apply (z : Disc) :
    (logLogTraceSection z : ℝ) = logLogTraceExample (z : ℂ) := by
  rw [logLogTraceSection]

/-- The inverse Cayley map `w ↦ ζ (i - w) / (w + i)` of the `i`th chart, with `ζ` its center. -/
private def inverseCayley (A : Atlas) (i : Fin A.n) : ℂ → ℂ :=
  fun w ↦ CenteredClosedDisc.chartCenter (A.center i) * (I - w) / (w + I)

private theorem inverseCayley_def (A : Atlas) (i : Fin A.n) :
    inverseCayley A i = fun w ↦ CenteredClosedDisc.chartCenter (A.center i) * (I - w) / (w + I) :=
  rfl

private theorem inverseCayley_apply (A : Atlas) (i : Fin A.n) (w : ℂ) :
    inverseCayley A i w = CenteredClosedDisc.chartCenter (A.center i) * (I - w) / (w + I) :=
  rfl

private theorem eq_inverseCayley_halfCoord (A : Atlas) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ A.halfImage i) :
    A.halfCoord i logLogTraceSection z = logLogTraceExample (inverseCayley A i z) := by
  simp only [FiniteBundleAtlas.halfCoord_def, FiniteBundleAtlas.coord_def, FiniteBundleAtlas.triv,
    Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, logLogTraceSection,
    coe_chart_symm_closedUpperHalfPlaneModel_symm A i (A.mem_halfImage.1 hz).2.le,
    inverseCayley_def]

private theorem exists_chartWkp (A : Atlas) (i : Fin A.n) (m : Fin (Module.finrank ℝ ℝ)) :
    ∃ v : Wkp volume (A.halfImage i) 2 1,
      (Wkp.value 1 v : ℂ → ℝ) =ᵐ[volume.restrict (A.halfImage i : Set ℂ)]
        fun z ↦ (Module.finBasis ℝ ℝ).coord m
          (A.halfSectionChartData.coord i logLogTraceSection z) := by
  have hζ : ‖CenteredClosedDisc.chartCenter (A.center i)‖ = 1 :=
    CenteredClosedDisc.norm_chartCenter _
  have hζ0 : CenteredClosedDisc.chartCenter (A.center i) ≠ 0 :=
    norm_ne_zero_iff.mp (hζ ▸ one_ne_zero)
  have hP : IsOpen {w : ℂ | w + I ≠ 0} :=
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  have hf : ContDiffOn ℝ 1 (inverseCayley A i) {w | w + I ≠ 0} := by
    rw [inverseCayley_def]
    exact (TauCeti.contDiffOn_mul_I_sub_div_add_I _).restrict_scalars ℝ
  let Ω := {w : ℂ | w + I ≠ 0} ∩ inverseCayley A i ⁻¹' ball (1 : ℂ) 4
  have hΩ : IsOpen Ω := hf.continuousOn.isOpen_inter_preimage hP isOpen_ball
  have hclosure : closure (A.halfImage i : Set ℂ) ⊆ Ω := by
    intro z hz
    have him : 0 ≤ z.im := closure_minimal
      (fun w hw ↦ (A.mem_halfImage.1 hw).2.le)
      (isClosed_le continuous_const continuous_im) hz
    refine ⟨TauCeti.add_I_ne_zero_of_im_nonneg him, ?_⟩
    have hn : ‖inverseCayley A i z‖ ≤ 1 := by
      rw [inverseCayley_def]
      exact TauCeti.norm_mul_I_sub_div_add_I_le_one hζ.le him
    simp only [mem_preimage, mem_ball, dist_eq_norm]
    calc
      ‖inverseCayley A i z - 1‖ ≤ ‖inverseCayley A i z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ < 4 := by
        rw [norm_one]
        linarith
  have hdet (z : ℂ) (hz : z ∈ Ω) : (fderiv ℝ (inverseCayley A i) z).det ≠ 0 := by
    rw [inverseCayley_def]
    exact TauCeti.det_fderiv_mul_I_sub_div_add_I_ne_zero hζ0 hz.1
  have hloc : MemWkpLoc 2 Ω 1 (fun z ↦ logLogTraceExample (inverseCayley A i z)) :=
    (memWkpLoc_logLogTraceExample le_rfl Subset.rfl).comp_contDiffOn_diffeo (le_refl 1) hP hf
      hdet inter_subset_left (fun z hz ↦ hz.2)
  have hb := hloc.clm_comp ((Module.finBasis ℝ ℝ).coord m).toContinuousLinearMap
  let O : Opens ℂ := ⟨Ω, hΩ⟩
  obtain ⟨v, hv⟩ := hb.exists_wkp (Ω := O) (A.isCompact_closure_halfImage i) hclosure
  refine ⟨v, hv.trans ?_⟩
  filter_upwards [ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz
  rw [A.halfSectionChartData_coord_of_mem logLogTraceSection hz, eq_inverseCayley_halfCoord A hz,
    LinearMap.coe_toContinuousLinearMap']

/-- The log-log section is represented in `W^{1,2}` on every finite atlas of the closed disc. -/
theorem exists_borderedSobolevSection_logLogTraceSection (A : Atlas) :
    ∃ w : BorderedSobolevSection A 2 1,
      ∀ i, A.halfSectionChartData.chartValueL volume 2 1 i w
        =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i logLogTraceSection :=
  BorderedSobolevSection.exists_chartValueL_ae_eq_halfCoord_of_forall_exists_wkp
    (A := A) (p := 2) (k := 1) (exists_chartWkp A)

private theorem inverseCayley_mem_ball_of_halfImage (A : Atlas) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ A.halfImage i) : inverseCayley A i z ∈ ball 0 1 := by
  rw [inverseCayley_apply, mem_ball, dist_zero_right,
    ← coe_chart_symm_closedUpperHalfPlaneModel_symm A i (A.mem_halfImage.1 hz).2.le]
  exact norm_coe_chart_symm_lt_one_of_mem_halfImage A hz

private theorem tendsTo_logLog_halfCoord (A : Atlas) {i : Fin A.n}
    (hi : CenteredClosedDisc.mk 1 (by simp) ∈ A.dom i) :
    Tendsto (A.halfCoord i logLogTraceSection)
      (𝓝[(A.halfImage i : Set ℂ)] (A.chart i (CenteredClosedDisc.mk 1 (by simp)) : ℂ)) atTop := by
  let w : ℂ := A.chart i (CenteredClosedDisc.mk 1 (by simp))
  have hw : 0 ≤ w.im := (A.chart i (CenteredClosedDisc.mk 1 (by simp))).property
  have hp : w + I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg hw
  have hv : inverseCayley A i w = 1 := by
    rw [inverseCayley_apply, ← coe_chart_symm_closedUpperHalfPlaneModel_symm A i hw,
      closedUpperHalfPlaneModel_symm_coe, (A.chart i).left_inv (A.dom_subset_chart_source i hi),
      CenteredClosedDisc.coe_mk]
  have hmaps : Tendsto (inverseCayley A i) (𝓝[(A.halfImage i : Set ℂ)] w) (𝓝[ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt (inverseCayley A i) w := by
        rw [inverseCayley_def]
        exact (TauCeti.contDiffAt_mul_I_sub_div_add_I (n := 0) _ hp).continuousAt
      exact (hv ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz ↦ inverseCayley_mem_ball_of_halfImage A hz
  refine (tendsto_logLogTraceExample.comp hmaps).congr' ?_
  exact eventually_nhdsWithin_of_forall fun z hz ↦ (eq_inverseCayley_halfCoord A hz).symm

private theorem exists_chart_not_memLp_top (A : Atlas) :
    ∃ i, CenteredClosedDisc.mk 1 (by simp) ∈ A.dom i ∧
      ¬ MemLp (A.halfCoord i logLogTraceSection) ∞ (volume.restrict (A.halfImage i : Set ℂ)) := by
  obtain ⟨i, hi⟩ := A.exists_mem_dom (CenteredClosedDisc.mk 1 (by simp))
  refine ⟨i, hi, not_memLp_top_of_tendsto_norm_nhdsWithin_atTop (A.halfImage i).isOpen ?_
    (tendsto_abs_atTop_atTop.comp (tendsTo_logLog_halfCoord A hi))⟩
  exact A.halfClosedImage_subset_closure_halfImage i
    ((A.halfClosedImage_eq_image_val i).symm ▸ mem_image_of_mem Subtype.val
      (A.mem_image.2 ⟨_, hi, rfl⟩))

/-- A native first-order Sobolev section of the closed disc can have an essentially unbounded
chart value in a chart that contains the boundary point one. The example agrees with the
log-log section almost everywhere in every chart. -/
theorem exists_borderedSobolevSection_logLogTraceSection_not_memLp_top (A : Atlas) :
    ∃ w : BorderedSobolevSection A 2 1,
      (∀ i, A.halfSectionChartData.chartValueL volume 2 1 i w
        =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i logLogTraceSection) ∧
      ∃ i, CenteredClosedDisc.mk 1 (by simp) ∈ A.dom i ∧
        ¬ MemLp (A.halfSectionChartData.chartValueL volume 2 1 i w : ℂ → ℝ) ∞
        (volume.restrict (A.halfImage i : Set ℂ)) := by
  obtain ⟨w, hw⟩ := exists_borderedSobolevSection_logLogTraceSection A
  obtain ⟨i, hone, hi⟩ := exists_chart_not_memLp_top A
  exact ⟨w, hw, i, hone, fun h ↦ hi ((memLp_congr_ae (hw i)).1 h)⟩

example :
    ∃ w : BorderedSobolevSection (CenteredClosedDisc.fiveChartAtlas ℝ) 2 1,
      ∃ i, CenteredClosedDisc.mk 1 (by simp) ∈ (CenteredClosedDisc.fiveChartAtlas ℝ).dom i ∧
        ¬ MemLp ((CenteredClosedDisc.fiveChartAtlas ℝ).halfSectionChartData.chartValueL
          volume 2 1 i w : ℂ → ℝ) ∞
          (volume.restrict ((CenteredClosedDisc.fiveChartAtlas ℝ).halfImage i : Set ℂ)) := by
  obtain ⟨w, -, i, hone, hi⟩ :=
    exists_borderedSobolevSection_logLogTraceSection_not_memLp_top
      (CenteredClosedDisc.fiveChartAtlas ℝ)
  exact ⟨w, i, hone, hi⟩

end TauCeti.CenteredClosedDisc
