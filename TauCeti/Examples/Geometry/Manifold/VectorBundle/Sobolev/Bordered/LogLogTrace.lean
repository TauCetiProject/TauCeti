/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.LogLogTraceExample
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Atlas.ClosedDisc
import TauCeti.Analysis.Sobolev.Local.LogLogExample
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Local.Wkp
import TauCeti.LinearAlgebra.Complex.Determinant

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

private theorem not_memLp_top_of_tendsto_nhdsWithin_atTop
    {D : Set ℂ} (hD : IsOpen D) {b : ℂ} (hb : b ∈ closure D) {f : ℂ → ℝ}
    (hf : Tendsto f (𝓝[D] b) atTop) :
    ¬ MemLp f ∞ (volume.restrict D) := by
  intro h
  let M := eLpNormEssSup f (volume.restrict D)
  have hM : M < (⊤ : ℝ≥0∞) := by
    have htop := h.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at htop
    · exact htop
    · exact h.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, z ∈ D → ‖f z‖ₑ ≤ M :=
    (ae_restrict_iff' hD.measurableSet).1 ae_le_eLpNormEssSup
  have hhigh : ∀ᶠ z in 𝓝[D] b, M.toReal < f z := hf (eventually_gt_atTop _)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hhigh
  have hne := mem_closure_iff.1 hb _ isOpen_ball (mem_ball_self hr)
  refine ((isOpen_ball.inter hD).measure_pos volume hne).ne'
    (measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hbound))
  intro hle
  have hreal := ENNReal.toReal_mono hM.ne (hle hz.2)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
  exact (not_lt_of_ge ((le_abs_self _).trans hreal)) (hsub hz)

private def inverseCayley (ζ w : ℂ) : ℂ :=
  ζ * (I - w) / (w + I)

private theorem hasDerivAt_inverseCayley (ζ : ℂ) {w : ℂ} (hw : w + I ≠ 0) :
    HasDerivAt (inverseCayley ζ) (-(2 * I * ζ) / (w + I) ^ 2) w := by
  unfold inverseCayley
  convert (((hasDerivAt_const w ζ).mul ((hasDerivAt_const w I).sub (hasDerivAt_id w))).div
    ((hasDerivAt_id w).add_const I) hw) using 1
  · rfl
  · simp only [id_eq, Pi.sub_apply, Pi.mul_apply, zero_mul, zero_add, zero_sub, mul_one]
    ring

private theorem det_fderiv_inverseCayley {ζ w : ℂ} (hζ : ζ ≠ 0) (hw : w + I ≠ 0) :
    (fderiv ℝ (inverseCayley ζ) w).det ≠ 0 := by
  let d := -(2 * I * ζ) / (w + I) ^ 2
  have hd : d ≠ 0 := by simp [d, hζ, hw, I_ne_zero]
  have hf := (hasDerivAt_inverseCayley ζ hw).hasFDerivAt.restrictScalars ℝ
  rw [hf.fderiv]
  have hlin : ((ContinuousLinearMap.id ℂ ℂ).smulRight d).toLinearMap =
      LinearMap.mulLeft ℂ d := by
    apply LinearMap.ext
    intro v
    simp [mul_comm]
  change (((ContinuousLinearMap.id ℂ ℂ).smulRight d).toLinearMap.restrictScalars ℝ).det ≠ 0
  rw [hlin]
  exact (LinearMap.det_restrictScalars_pos (by simpa only [LinearMap.det_mulLeft] using hd)).ne'

private theorem memWkpLoc_logLogTraceExample_ball :
    MemWkpLoc 2 (ball (1 : ℂ) 4) 1 logLogTraceExample := by
  have hmaps : MapsTo (fun z : ℂ ↦ (ContinuousLinearEquiv.refl ℝ ℂ) z + -1)
      (ball (1 : ℂ) 4) (ball (0 : ℂ) 4) := by
    intro z hz
    simpa only [ContinuousLinearEquiv.refl_apply, mem_ball, dist_zero_right, ← sub_eq_add_neg,
      dist_eq_norm, sub_zero] using hz
  have h := (memWkpLoc_logLogInterior (p := 2) (U := ball (0 : ℂ) 4) le_rfl Subset.rfl)
    |>.comp_continuousLinearEquiv_add (ContinuousLinearEquiv.refl ℝ ℂ) (-1) hmaps
  convert h using 1
  funext z
  rw [logLogTraceExample_def, logLogInterior_def, ContinuousLinearEquiv.refl_apply,
    ← sub_eq_add_neg, norm_sub_rev]

private def poleFree : Set ℂ := {w | w + I ≠ 0}

private theorem isOpen_poleFree : IsOpen poleFree :=
  isOpen_ne_fun (continuous_id.add continuous_const) continuous_const

private theorem contDiffOn_inverseCayley (ζ : ℂ) :
    ContDiffOn ℝ 1 (inverseCayley ζ) poleFree := by
  have h : ContDiffOn ℂ 1 (inverseCayley ζ) poleFree :=
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffOn).div
      ((contDiff_id.add contDiff_const).contDiffOn) (fun _ hz ↦ hz)
  exact h.restrict_scalars ℝ

private theorem mem_poleFree_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z ∈ poleFree := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, I_im, zero_im] at him
  linarith

private theorem norm_inverseCayley_le_one {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : 0 ≤ z.im) :
    ‖inverseCayley ζ z‖ ≤ 1 := by
  let w : ClosedUpperHalfPlane := ⟨z, hz⟩
  have h := CenteredClosedDisc.norm_le_one ((CenteredClosedDisc.cayleyChart ζ hζ).symm w)
  simpa only [CenteredClosedDisc.coe_cayleyChart_symm_apply, inverseCayley, w] using h

local notation "Disc" => CenteredClosedDisc
local notation "Atlas" => FiniteBundleAtlas ClosedUpperHalfPlane Disc ℝ (Trivial Disc ℝ)

/-- The scalar log-log profile on the native closed disc, as a section of the trivial real line. -/
def logLogTraceSection (z : Disc) : Trivial Disc ℝ z :=
  logLogTraceExample (z : ℂ)

/-- The section has the value of the planar log-log function in the original disc coordinate. -/
theorem logLogTraceSection_apply (z : Disc) :
    (logLogTraceSection z : ℝ) = logLogTraceExample (z : ℂ) := by
  rw [logLogTraceSection]

private theorem coe_chartSymm_eq_inverseCayley (A : Atlas) (i : Fin A.n) {z : ℂ}
    (hz : 0 ≤ z.im) :
    ((A.chart i).symm (closedUpperHalfPlaneModel.symm z) : ℂ) =
      inverseCayley (CenteredClosedDisc.chartCenter (A.center i)) z := by
  simp only [FiniteBundleAtlas.chart, CenteredClosedDisc.chartAt_eq,
    CenteredClosedDisc.coe_cayleyChart_symm_apply, inverseCayley,
    coe_closedUpperHalfPlaneModel_symm_of_im_nonneg hz]

private theorem eq_inverseCayley_halfCoord (A : Atlas) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ A.halfImage i) :
    A.halfCoord i logLogTraceSection z =
      logLogTraceExample (inverseCayley (CenteredClosedDisc.chartCenter (A.center i)) z) := by
  simp only [FiniteBundleAtlas.halfCoord_def, FiniteBundleAtlas.coord_def, FiniteBundleAtlas.triv,
    Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply, logLogTraceSection,
    coe_chartSymm_eq_inverseCayley A i (A.mem_halfImage.1 hz).2.le]

private theorem exists_chartWkp (A : Atlas) (i : Fin A.n) (m : Fin (Module.finrank ℝ ℝ)) :
    ∃ v : Wkp volume (A.halfImage i) 2 1,
      (Wkp.value 1 v : ℂ → ℝ) =ᵐ[volume.restrict (A.halfImage i : Set ℂ)]
        fun z ↦ (Module.finBasis ℝ ℝ).coord m
          (A.halfSectionChartData.coord i logLogTraceSection z) := by
  let ζ := CenteredClosedDisc.chartCenter (A.center i)
  have hζ : ‖ζ‖ = 1 := CenteredClosedDisc.norm_chartCenter _
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ ▸ one_ne_zero)
  let Ω := poleFree ∩ inverseCayley ζ ⁻¹' ball (1 : ℂ) 4
  have hΩ : IsOpen Ω :=
    (contDiffOn_inverseCayley ζ).continuousOn.isOpen_inter_preimage isOpen_poleFree isOpen_ball
  have hclosure : closure (A.halfImage i : Set ℂ) ⊆ Ω := by
    intro z hz
    have him : 0 ≤ z.im := closure_minimal
      (fun w hw ↦ (A.mem_halfImage.1 hw).2.le)
      (isClosed_le continuous_const continuous_im) hz
    refine ⟨mem_poleFree_of_im_nonneg him, ?_⟩
    simp only [mem_preimage, mem_ball, dist_eq_norm]
    calc
      ‖inverseCayley ζ z - 1‖ ≤ ‖inverseCayley ζ z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ < 4 := by
        rw [norm_one]
        have hn := norm_inverseCayley_le_one hζ him
        linarith
  have hloc : MemWkpLoc 2 Ω 1 (fun z ↦ logLogTraceExample (inverseCayley ζ z)) :=
    memWkpLoc_logLogTraceExample_ball.comp_contDiffOn_diffeo (le_refl 1) isOpen_poleFree
      (contDiffOn_inverseCayley ζ) (fun z hz ↦ det_fderiv_inverseCayley hζ0 hz.1)
      inter_subset_left (fun z hz ↦ hz.2)
  have hb := hloc.clm_comp ((Module.finBasis ℝ ℝ).coord m).toContinuousLinearMap
  let O : Opens ℂ := ⟨Ω, hΩ⟩
  obtain ⟨v, hv⟩ := hb.exists_wkp (Ω := O) (A.isCompact_closure_halfImage i) hclosure
  refine ⟨v, hv.trans ?_⟩
  filter_upwards [ae_restrict_mem (A.halfImage i).isOpen.measurableSet] with z hz
  rw [A.halfSectionChartData_coord_of_mem logLogTraceSection hz, eq_inverseCayley_halfCoord A hz]
  rfl

/-- The log-log section is represented in `W^{1,2}` on every finite atlas of the closed disc. -/
theorem exists_borderedSobolevSection_logLogTraceSection (A : Atlas) :
    ∃ w : BorderedSobolevSection A 2 1,
      ∀ i, A.halfSectionChartData.chartValueL volume 2 1 i w
        =ᵐ[volume.restrict (A.halfImage i : Set ℂ)] A.halfCoord i logLogTraceSection :=
  BorderedSobolevSection.exists_chartValueL_ae_eq_halfCoord_of_forall_exists_wkp
    (A := A) (p := 2) (k := 1) (exists_chartWkp A)

private theorem inverseCayley_mem_ball_of_halfImage (A : Atlas) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ A.halfImage i) :
    inverseCayley (CenteredClosedDisc.chartCenter (A.center i)) z ∈ ball 0 1 := by
  let q := closedUpperHalfPlaneModel.symm z
  let y := (A.chart i).symm q
  have hq : q ∈ A.image i := (A.mem_halfImage.1 hz).1
  have hinv : (A.chart i) y = q :=
    (A.chart i).right_inv ((A.closure_image_subset_target i) (subset_closure hq))
  have hpos : 0 < ((A.chart i) y : ℂ).im := by
    rw [hinv, coe_closedUpperHalfPlaneModel_symm_of_im_nonneg (A.mem_halfImage.1 hz).2.le]
    exact (A.mem_halfImage.1 hz).2
  have hy : ‖(y : ℂ)‖ < 1 := by
    apply CenteredClosedDisc.im_cayleyChart_pos_iff.1
    simpa only [FiniteBundleAtlas.chart, CenteredClosedDisc.chartAt_eq] using hpos
  rw [← coe_chartSymm_eq_inverseCayley A i (A.mem_halfImage.1 hz).2.le]
  simpa only [mem_ball, dist_zero_right] using hy

private def discOne : Disc :=
  CenteredClosedDisc.mk 1 (by simp)

private theorem tendsTo_logLog_halfCoord (A : Atlas) {i : Fin A.n} (hi : discOne ∈ A.dom i) :
    Tendsto (A.halfCoord i logLogTraceSection) (𝓝[(A.halfImage i : Set ℂ)] (A.chart i discOne : ℂ))
      atTop := by
  let w : ℂ := A.chart i discOne
  let ζ := CenteredClosedDisc.chartCenter (A.center i)
  have hw : 0 ≤ w.im := (A.chart i discOne).property
  have hp : w ∈ poleFree := mem_poleFree_of_im_nonneg hw
  have hv : inverseCayley ζ w = 1 := by
    rw [← coe_chartSymm_eq_inverseCayley A i hw, closedUpperHalfPlaneModel_symm_coe,
      (A.chart i).left_inv (A.dom_subset_chart_source i hi)]
    simp only [discOne, CenteredClosedDisc.coe_mk]
  have hmaps : Tendsto (inverseCayley ζ) (𝓝[(A.halfImage i : Set ℂ)] w) (𝓝[ball 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc := ((contDiffOn_inverseCayley ζ).continuousOn w hp).continuousAt
        (isOpen_poleFree.mem_nhds hp)
      exact (hv ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun z hz ↦ inverseCayley_mem_ball_of_halfImage A hz
  refine (tendsto_logLogTraceExample.comp hmaps).congr' ?_
  exact eventually_nhdsWithin_of_forall fun z hz ↦ (eq_inverseCayley_halfCoord A hz).symm

private theorem exists_chart_not_memLp_top (A : Atlas) :
    ∃ i, discOne ∈ A.dom i ∧ ¬ MemLp (A.halfCoord i logLogTraceSection) ∞
      (volume.restrict (A.halfImage i : Set ℂ)) := by
  obtain ⟨i, hi⟩ := A.exists_mem_dom discOne
  refine ⟨i, hi, not_memLp_top_of_tendsto_nhdsWithin_atTop (A.halfImage i).isOpen ?_
    (tendsTo_logLog_halfCoord A hi)⟩
  exact A.halfClosedImage_subset_closure_halfImage i
    ((A.halfClosedImage_eq_image_val i).symm ▸ mem_image_of_mem Subtype.val
      (A.mem_image.2 ⟨discOne, hi, rfl⟩))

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
