/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Pompeiu.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Pompeiu.Infinity
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Topology.Algebra.Support

/-!
# Bounds for the reflected Cauchy transform

Reflection across the unit circle sends an interior annulus to an exterior annulus. The area
formula bounds the pullback there, and the decay of the Cauchy transform at infinity controls
the reflected derivative near the centre. Adding the reflected transform to the original
Cauchy transform produces a solution of the conjugate Wirtinger equation whose value is
real on the circle.

## Main declarations

* `TauCeti.UnitDisc.reflectedCauchyTransform`: the holomorphic correction for forcing
  supported inside the disc.
* `TauCeti.UnitDisc.exists_eLpNorm_deriv_reflectedCauchyTransform_le`: the uniform bound for
  the reflected derivative at each finite exponent strictly above one.
* `TauCeti.UnitDisc.exists_realTrace_solution_eLpNorm_fderiv_le`: the solution with its
  real-trace condition and derivative bound.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal NNReal Topology

namespace TauCeti.UnitDisc

private theorem one_le_norm_deriv_inv {z : ℂ} (hz : z ≠ 0) (hz₁ : ‖z‖ ≤ 1) :
    1 ≤ ‖deriv (fun w : ℂ ↦ w⁻¹) z‖ₑ := by
  rw [← ofReal_norm, deriv_inv, norm_neg, norm_inv, norm_pow, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ (by positivity : 0 < ‖z‖ ^ 2)).2 (by
    nlinarith [norm_nonneg z]))

private theorem map_inv_restrict_le {s : Set ℂ} (hs : MeasurableSet s)
    (h₀ : (0 : ℂ) ∉ s) (h₁ : s ⊆ closedBall 0 1) :
    (volume.restrict s).map (fun z : ℂ ↦ z⁻¹) ≤ volume.restrict ((fun z : ℂ ↦ z⁻¹) '' s) := by
  refine Measure.le_iff.2 fun t ht ↦ ?_
  have hst : MeasurableSet (s ∩ (fun z : ℂ ↦ z⁻¹) ⁻¹' t) :=
    hs.inter (ht.preimage measurable_inv)
  rw [Measure.map_apply measurable_inv ht, Measure.restrict_apply (ht.preimage measurable_inv),
    Measure.restrict_apply ht, inter_comm ((fun z : ℂ ↦ z⁻¹) ⁻¹' t) s,
    inter_comm t ((fun z : ℂ ↦ z⁻¹) '' s), ← image_inter_preimage]
  have hd (z : ℂ) (hz : z ∈ s ∩ (fun z : ℂ ↦ z⁻¹) ⁻¹' t) :
      DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) z :=
    differentiableAt_inv (fun h ↦ h₀ (h ▸ hz.1))
  rw [volume_image_eq_lintegral_enorm_deriv_sq hd hst.nullMeasurableSet inv_injective.injOn]
  calc
    _ = ∫⁻ _ in s ∩ (fun z : ℂ ↦ z⁻¹) ⁻¹' t, (1 : ℝ≥0∞) := by simp
    _ ≤ _ := ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem hst] with _ hz
  exact one_le_pow₀ (one_le_norm_deriv_inv (fun h ↦ h₀ (h ▸ hz.1))
    (mem_closedBall_zero_iff.mp (h₁ hz.1)))

/-- Pullback by complex inversion on a subset of the closed unit disc does not increase the
`Lᵖ` seminorm relative to its image. -/
theorem eLpNorm_comp_inv_le_of_subset_closedBall
    {F : Type*} [NormedAddCommGroup F] (g : ℂ → F) (p : ℝ≥0∞) {s : Set ℂ}
    (hs : MeasurableSet s) (h₁ : s ⊆ closedBall 0 1) :
    eLpNorm (fun z ↦ g z⁻¹) p (volume.restrict s) ≤
      eLpNorm g p (volume.restrict ((fun z : ℂ ↦ z⁻¹) '' s)) := by
  have hre : (volume : Measure ℂ).restrict (s \ {0}) = volume.restrict s :=
    Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton _))
  change eLpNorm (g ∘ (·⁻¹)) p (volume.restrict s) ≤ _
  rw [← hre, ← measurableEmbedding_inv.eLpNorm_map_measure]
  refine eLpNorm_mono_measure _ ((map_inv_restrict_le (hs.diff (measurableSet_singleton _))
    (by simp) (sdiff_subset.trans h₁)).trans ?_)
  exact Measure.restrict_mono (image_mono sdiff_subset) le_rfl

private def invCauchy (f : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (cauchyTransform f ∘ (·⁻¹)) 0 0

/-- The conjugated exterior Cauchy transform, reflected into the unit disc and set to zero at the
centre. -/
def reflectedCauchyTransform (f : ℂ → ℂ) : ℂ → ℂ :=
  conj ∘ invCauchy f ∘ conj

/-- Away from the centre the reflected Cauchy transform evaluates at the circle inversion. -/
theorem reflectedCauchyTransform_apply_of_ne_zero (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    reflectedCauchyTransform f z = conj (cauchyTransform f (conj z)⁻¹) := by
  have hc : conj z ≠ 0 := by simpa using hz
  simp [reflectedCauchyTransform, invCauchy, hc]

/-- On the unit circle, the reflected transform is conjugate to the original transform. -/
theorem reflectedCauchyTransform_eqOn_sphere (f : ℂ → ℂ) :
    EqOn (reflectedCauchyTransform f) (fun z ↦ conj (cauchyTransform f z))
      (sphere (0 : ℂ) 1) := by
  intro z hz
  have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  rw [reflectedCauchyTransform_apply_of_ne_zero f (ne_zero_of_norm_ne_zero (by rw [hzn]; norm_num))]
  rw [← map_inv₀, inv_eq_conj hzn, conj_conj]

private theorem continuousAt_invCauchy_zero {f : ℂ → ℂ} (hc : HasCompactSupport f)
    (hf : Integrable f) : ContinuousAt (invCauchy f) 0 := by
  have h := (hc.tendsto_cauchyTransform_cobounded hf).comp
    (Filter.tendsto_inv₀_nhdsNE_zero (α := ℂ))
  simpa only [invCauchy, continuousAt_update_same] using h

private theorem hasDerivAt_invCauchy {f : ℂ → ℂ} (hf : Integrable f)
    {z : ℂ} (hz : z ≠ 0) (hs : z⁻¹ ∉ tsupport f) :
    HasDerivAt (invCauchy f) (deriv (cauchyTransform f) z⁻¹ * -(z ^ 2)⁻¹) z := by
  have hd := hasDerivAt_cauchyTransform_of_notMem_tsupport hf hs
  have h := hd.differentiableAt.hasDerivAt.comp z (hasDerivAt_inv hz)
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  simp [invCauchy, hw]

private theorem differentiableOn_invCauchy {f : ℂ → ℂ} (hc : HasCompactSupport f)
    (hf : Integrable f) {r : ℝ} (hr : 0 < r) (hs : tsupport f ⊆ closedBall 0 r) :
    DifferentiableOn ℂ (invCauchy f) (ball 0 r⁻¹) := by
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 (inv_pos.mpr hr))]
  refine ⟨fun z hz ↦ ?_, continuousAt_invCauchy_zero hc hf⟩
  have hz₀ : z ≠ 0 := hz.2
  refine (hasDerivAt_invCauchy hf hz₀ (fun h ↦ ?_)).differentiableAt.differentiableWithinAt
  have hnorm := mem_closedBall_zero_iff.mp (hs h)
  have hz₁ := mem_ball_zero_iff.mp hz.1
  rw [norm_inv] at hnorm
  exact (not_lt_of_ge hnorm) ((lt_inv_comm₀ (norm_pos_iff.mpr hz₀) hr).mp hz₁)

private theorem exists_radius_closedBall_of_tsupport_subset {f : ℂ → ℂ} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ ball 0 1) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ tsupport f ⊆ closedBall 0 r := by
  rcases (tsupport f).eq_empty_or_nonempty with h | h
  · exact ⟨1 / 2, by norm_num, by norm_num, by simp [h]⟩
  obtain ⟨z, hz, hmax⟩ := hc.isCompact.exists_isMaxOn h continuous_norm.continuousOn
  have hzn := mem_ball_zero_iff.mp (hs hz)
  refine ⟨max ‖z‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hzn (by norm_num), ?_⟩
  exact fun w hw ↦ mem_closedBall_zero_iff.mpr ((hmax hw).trans (le_max_left _ _))

/-- Compact support inside the disc makes the reflected transform holomorphic on an open
neighbourhood of the closed disc. -/
theorem exists_differentiableOn_reflectedCauchyTransform {f : ℂ → ℂ}
    (hf : Integrable f) (hs : tsupport f ⊆ ball 0 1) :
    ∃ R > (1 : ℝ), DifferentiableOn ℂ (reflectedCauchyTransform f) (ball 0 R) := by
  have hc := HasCompactSupport.of_tsupport_subset_ball hs
  obtain ⟨r, hr, hr₁, hs'⟩ := exists_radius_closedBall_of_tsupport_subset hc hs
  refine ⟨r⁻¹, (one_lt_inv₀ hr).mpr hr₁, fun z hz ↦ ?_⟩
  have hzc : conj z ∈ ball (0 : ℂ) r⁻¹ := by
    simpa only [mem_ball_zero_iff, norm_conj] using hz
  have h := (differentiableOn_invCauchy hc hf hr hs').differentiableAt (isOpen_ball.mem_nhds hzc)
  simpa only [reflectedCauchyTransform, conj_conj] using h.conj_conj.differentiableWithinAt

private theorem norm_deriv_reflectedCauchyTransform {f : ℂ → ℂ} (hf : Integrable f)
    {z : ℂ} (hz : z ≠ 0) (hs : (conj z)⁻¹ ∉ tsupport f) :
    ‖deriv (reflectedCauchyTransform f) z‖ =
      ‖deriv (cauchyTransform f) (conj z)⁻¹‖ / ‖z‖ ^ 2 := by
  have hzc : conj z ≠ 0 := by simpa using hz
  have hd := (hasDerivAt_invCauchy hf hzc hs).conj_conj
  rw [conj_conj] at hd
  change HasDerivAt (reflectedCauchyTransform f) _ z at hd
  rw [hd.deriv, norm_conj, norm_mul, norm_neg, norm_inv, norm_pow, norm_conj, div_eq_mul_inv]

private theorem inv_conj_notMem_tsupport {f : ℂ → ℂ}
    (hs : tsupport f ⊆ ball 0 1) {z : ℂ} (hz : z ≠ 0) (hz₁ : ‖z‖ ≤ 1) :
    (conj z)⁻¹ ∉ tsupport f := by
  intro h
  have hn := mem_ball_zero_iff.mp (hs h)
  rw [norm_inv, norm_conj] at hn
  exact (not_lt_of_ge ((one_le_inv₀ (norm_pos_iff.mpr hz)).2 hz₁)) hn

private theorem norm_deriv_reflectedCauchyTransform_le_near_zero {f : ℂ → ℂ}
    (hf : Integrable f) (hs : tsupport f ⊆ ball 0 1)
    {z : ℂ} (hz₀ : z ≠ 0) (hz : ‖z‖ ≤ 1 / 2) :
    ‖deriv (reflectedCauchyTransform f) z‖ ≤ 4 * Real.pi⁻¹ * ∫ w, ‖f w‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
  have hinv : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hn).mpr (hz.trans_lt (by norm_num))
  have hs' : Function.support f ⊆ closedBall (0 : ℂ) (1 : ℝ≥0) :=
    (subset_tsupport f).trans (hs.trans ball_subset_closedBall)
  have hTf := norm_deriv_cauchyTransform_le hf hs'
    (w := (conj z)⁻¹) (by simpa only [sub_zero, NNReal.coe_one, norm_inv, norm_conj] using hinv)
  simp only [sub_zero, NNReal.coe_one, norm_inv, norm_conj] at hTf
  have hM : 0 ≤ Real.pi⁻¹ * ∫ w, ‖f w‖ :=
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hden : (1 / 2 : ℝ) ≤ (‖z‖⁻¹ - 1) * ‖z‖ := by
    rw [sub_mul, inv_mul_cancel₀ hn.ne', one_mul]
    linarith
  rw [norm_deriv_reflectedCauchyTransform hf hz₀
    (inv_conj_notMem_tsupport hs hz₀ (hz.trans (by norm_num)))]
  calc
    _ ≤ (Real.pi⁻¹ * (((‖z‖⁻¹ - 1) ^ 2)⁻¹ * ∫ w, ‖f w‖)) / ‖z‖ ^ 2 :=
      div_le_div_of_nonneg_right hTf (by positivity)
    _ = (Real.pi⁻¹ * ∫ w, ‖f w‖) / (((‖z‖⁻¹ - 1) * ‖z‖) ^ 2) := by
      rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv]
      ring
    _ ≤ (Real.pi⁻¹ * ∫ w, ‖f w‖) / (1 / 4) :=
      div_le_div_of_nonneg_left hM (by norm_num) (by nlinarith)
    _ = _ := by ring

private theorem eLpNorm_deriv_reflectedCauchyTransform_inner_le (p : ℝ≥0∞) {f : ℂ → ℂ}
    (hf : Integrable f) (hs : tsupport f ⊆ ball 0 1) :
    eLpNorm (deriv (reflectedCauchyTransform f)) p (volume.restrict (ball 0 (1 / 2))) ≤
      (volume (ball (0 : ℂ) (1 / 2))) ^ p.toReal⁻¹ *
        (ENNReal.ofReal (4 * Real.pi⁻¹) * eLpNorm f 1 volume) := by
  let S := ball (0 : ℂ) (1 / 2)
  have hzero : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff]
  have hpoint : ∀ᵐ z ∂volume.restrict S,
      ‖deriv (reflectedCauchyTransform f) z‖ ≤ 4 * Real.pi⁻¹ * ∫ w, ‖f w‖ := by
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem (measurableSet_ball : MeasurableSet S)]
      with z hz₀ hz
    exact norm_deriv_reflectedCauchyTransform_le_near_zero hf hs hz₀
      (mem_ball_zero_iff.mp hz).le
  refine (eLpNorm_le_of_ae_bound
    (aestronglyMeasurable_deriv _ _) hpoint).trans_eq ?_
  rw [Measure.restrict_apply_univ, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_norm_eq_lintegral_eNorm hf,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]

private theorem eLpNorm_wirtingerDeriv_cauchyTransform_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) :
    eLpNorm (fun w ↦ wirtingerDeriv (cauchyTransform f) w 1) p volume ≤
      ‖beurlingLp (F := ℂ) p hp hp_top‖₊ * eLpNorm f p volume := by
  let B := beurlingLp (F := ℂ) p hp hp_top
  have hm := hf.continuous.memLp_of_hasCompactSupport hc (p := p) (μ := volume)
  have hB : (fun w ↦ wirtingerDeriv (cauchyTransform f) w 1) =ᵐ[volume] B (hm.toLp f) :=
    hc.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp_of_contDiff_one hf hp hp_top
  rw [eLpNorm_congr_ae hB, ← Lp.eNorm_def, ← eLpNorm_congr_ae hm.coeFn_toLp, ← Lp.eNorm_def]
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast B.le_opNNNorm (hm.toLp f)

private theorem eLpNorm_deriv_reflectedCauchyTransform_annulus_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ ball 0 1) :
    eLpNorm (deriv (reflectedCauchyTransform f)) p
        (volume.restrict (ball 0 1 \ ball 0 (1 / 2))) ≤
      4 * ‖beurlingLp (F := ℂ) p hp hp_top‖₊ * eLpNorm f p volume := by
  let S := ball (0 : ℂ) 1 \ ball 0 (1 / 2)
  let g : ℂ → ℂ := fun w ↦ wirtingerDeriv (cauchyTransform f) w 1
  have hS : MeasurableSet S := measurableSet_ball.diff measurableSet_ball
  have hS₀ : (0 : ℂ) ∉ S := by simp [S]
  have hS₁ : S ⊆ closedBall 0 1 := fun _ hz ↦ ball_subset_closedBall hz.1
  have hpt : ∀ᵐ z ∂volume.restrict S,
      ‖deriv (reflectedCauchyTransform f) z‖ ≤ 4 * ‖g (conj z⁻¹)‖ := by
    filter_upwards [ae_restrict_mem hS] with z hz
    have hhalf : 1 / 2 ≤ ‖z‖ := not_lt.mp fun h ↦ hz.2 (mem_ball_zero_iff.mpr h)
    have hz₀ : z ≠ 0 := fun h ↦ hS₀ (h ▸ hz)
    have hns := inv_conj_notMem_tsupport hs hz₀ (mem_ball_zero_iff.mp hz.1).le
    have hTf := (hasDerivAt_cauchyTransform_of_notMem_tsupport
      (hf.continuous.integrable_of_hasCompactSupport hc) hns).differentiableAt
    rw [norm_deriv_reflectedCauchyTransform (hf.continuous.integrable_of_hasCompactSupport hc)
      hz₀ hns]
    have he : g (conj z⁻¹) = deriv (cauchyTransform f) (conj z)⁻¹ := by
      dsimp only [g]
      rw [map_inv₀, hTf.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
    rw [he, div_le_iff₀ (by positivity)]
    have hnorm : 1 ≤ 4 * ‖z‖ ^ 2 := by nlinarith
    nlinarith [mul_nonneg (norm_nonneg (deriv (cauchyTransform f) (conj z)⁻¹))
      (sub_nonneg.mpr hnorm)]
  have hg : AEStronglyMeasurable g volume :=
    (hc.continuous_wirtingerDeriv_cauchyTransform hf).aestronglyMeasurable
  calc
    _ ≤ 4 * eLpNorm (fun z ↦ g (conj z⁻¹)) p (volume.restrict S) :=
      by simpa only [ENNReal.ofReal_ofNat] using
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_deriv _ _) hpt p
    _ ≤ 4 * eLpNorm (g ∘ conj) p volume := by
      gcongr
      exact (eLpNorm_comp_inv_le_of_subset_closedBall (g ∘ conj) p hS hS₁).trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ = 4 * eLpNorm g p volume := by
      have hconj : MeasurePreserving ((starRingEnd ℂ) : ℂ → ℂ) volume volume :=
        Complex.conjLIE.measurePreserving
      rw [eLpNorm_comp_measurePreserving hg hconj]
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact eLpNorm_wirtingerDeriv_cauchyTransform_le hp hp_top hc hf

private theorem eLpNorm_one_le_disc_of_support {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hs : Function.support f ⊆ closedBall 0 1) :
    eLpNorm f 1 volume ≤
      eLpNorm f p volume * volume (closedBall (0 : ℂ) 1) ^ (1 - p.toReal⁻¹) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp
    (hf.restrict (s := closedBall 0 1))
  rw [Measure.restrict_apply_univ, eLpNorm_restrict_eq_of_support_subset hf hs,
    eLpNorm_restrict_eq_of_support_subset hf hs] at h
  simpa only [ENNReal.toReal_one, div_one, one_div] using h

/-- For each finite exponent strictly above one, the holomorphic correction obtained by
reflecting the Cauchy transform has a disc derivative bound uniform over all smooth data
compactly supported in the disc. The constant does not depend on the distance of the support
to the circle. -/
theorem exists_eLpNorm_deriv_reflectedCauchyTransform_le
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : ℂ → ℂ}, ContDiff ℝ 1 f → tsupport f ⊆ ball 0 1 →
      eLpNorm (deriv (reflectedCauchyTransform f)) p (volume.restrict (ball 0 1)) ≤
        C * eLpNorm f p volume := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let A : ℝ≥0∞ := (volume (ball (0 : ℂ) (1 / 2))) ^ p.toReal⁻¹ * ENNReal.ofReal (4 * Real.pi⁻¹)
  let M : ℝ≥0∞ := volume (closedBall (0 : ℂ) 1) ^ (1 - p.toReal⁻¹)
  let B : ℝ≥0∞ := 4 * ‖beurlingLp (F := ℂ) p hp hp_top‖₊
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) isBounded_ball.measure_lt_top.ne)
    ENNReal.ofReal_ne_top
  have hpReal : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hp_top hp.le
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hpReal)) isBounded_closedBall.measure_lt_top.ne
  have hB : B ≠ ⊤ := by finiteness
  refine ⟨A * M + B, ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hA hM, hB⟩, ?_⟩
  intro f hf hs
  have hc := HasCompactSupport.of_tsupport_subset_ball hs
  have h1 := eLpNorm_one_le_disc_of_support hp.le hf.continuous.aestronglyMeasurable
    ((subset_tsupport f).trans (hs.trans ball_subset_closedBall))
  let innerBall := ball (0 : ℂ) (1 / 2)
  let outerAnnulus := ball (0 : ℂ) 1 \ innerBall
  have hcover : innerBall ∪ outerAnnulus = ball (0 : ℂ) 1 :=
    union_sdiff_cancel (ball_subset_ball (by norm_num))
  calc
    _ ≤ eLpNorm (deriv (reflectedCauchyTransform f)) p
        (volume.restrict innerBall + volume.restrict outerAnnulus) := by
      rw [← hcover]
      exact eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
    _ ≤ _ :=
      eLpNorm_add_measure_le _ hp.le
    _ ≤ A * eLpNorm f 1 volume + B * eLpNorm f p volume := by
      refine add_le_add ?_ (eLpNorm_deriv_reflectedCauchyTransform_annulus_le hp hp_top hc hf hs)
      simpa only [A, ← mul_assoc] using
        eLpNorm_deriv_reflectedCauchyTransform_inner_le p
          (hf.continuous.integrable_of_hasCompactSupport hc) hs
    _ ≤ _ := by
      rw [add_mul]
      calc
        _ ≤ A * (eLpNorm f p volume * M) + B * eLpNorm f p volume := by gcongr
        _ = _ := by ring

private theorem eLpNorm_fderiv_cauchyTransform_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) {f : ℂ → ℂ} (hc : HasCompactSupport f)
    (hf : ContDiff ℝ 1 f) (hs : Function.support f ⊆ closedBall 0 1) :
    eLpNorm (fderiv ℝ (cauchyTransform f)) p volume ≤
      ((‖beurlingLp (F := ℂ) p hp hp_top‖₊ : ℝ≥0∞) + 1) * eLpNorm f p volume := by
  have hfLp := hf.continuous.memLp_of_hasCompactSupport hc (p := p) (μ := volume)
  have hTc := hc.contDiff_cauchyTransform hf
  have hD := (hasWeakFDerivOn_cauchyTransform_of_memLp hp hp_top hfLp hs ⊤).ae_eq_fderiv
    ((hTc.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
    (fun z _ ↦ hTc.differentiable one_ne_zero z)
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hD
  rw [eLpNorm_congr_ae hD.symm]
  exact eLpNorm_wirtingerPartsCLM_beurlingLp_le hp hp_top hfLp

private theorem eLpNorm_fderiv_eq_eLpNorm_deriv_of_differentiableOn
    {v : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hv : DifferentiableOn ℂ v (ball 0 R))
    (p : ℝ≥0∞) :
    eLpNorm (fderiv ℝ v) p (volume.restrict (ball 0 1)) =
      eLpNorm (deriv v) p (volume.restrict (ball 0 1)) := by
  apply eLpNorm_congr_norm_ae (measurable_fderiv ℝ _).aestronglyMeasurable
    (aestronglyMeasurable_deriv _ _)
  filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : ℂ) 1))] with z hz
  have h := hv.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
  exact h.norm_fderiv_restrictScalars_eq_norm_deriv ℝ

/-- Smooth forcing with compact support in the open disc has a solution that is real on the
circle, with an `Lᵖ` bound for its derivative independent of how close the forcing comes to the
circle. The solution is the Cauchy transform plus its holomorphic reflection. -/
theorem exists_realTrace_solution_eLpNorm_fderiv_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : ℂ → ℂ}, ContDiff ℝ 1 f → tsupport f ⊆ ball 0 1 →
      ∃ (u : ℂ → ℂ) (R : ℝ), 1 < R ∧ ContDiffOn ℝ 1 u (ball 0 R) ∧
        EqOn (fun z ↦ conjWirtingerDeriv u z 1) f (ball 0 1) ∧
        (∀ z ∈ sphere (0 : ℂ) 1, (u z).im = 0) ∧
        eLpNorm (fderiv ℝ u) p (volume.restrict (ball 0 1)) ≤ C * eLpNorm f p volume := by
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨C, hC, hbound⟩ := exists_eLpNorm_deriv_reflectedCauchyTransform_le hp hp_top
  let B : ℝ≥0∞ := ‖beurlingLp (F := ℂ) p hp hp_top‖₊ + 1
  have hB : B ≠ ⊤ := by finiteness
  refine ⟨B + C, ENNReal.add_ne_top.mpr ⟨hB, hC⟩, ?_⟩
  intro f hf hs
  have hc := HasCompactSupport.of_tsupport_subset_ball hs
  let u := cauchyTransform f + reflectedCauchyTransform f
  obtain ⟨R, hR, hr⟩ := exists_differentiableOn_reflectedCauchyTransform
    (hf.continuous.integrable_of_hasCompactSupport hc) hs
  have ht := hc.contDiff_cauchyTransform hf
  have hr' : ContDiffOn ℝ 1 (reflectedCauchyTransform f) (ball 0 R) :=
    (hr.contDiffOn isOpen_ball).restrict_scalars ℝ
  refine ⟨u, R, hR, ht.contDiffOn.add hr', ?_, ?_, ?_⟩
  · intro z hz
    have hd := hr.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))
    dsimp only [u]
    rw [conjWirtingerDeriv_add (ht.differentiable one_ne_zero z) (hd.restrictScalars ℝ),
      hd.conjWirtingerDeriv_eq_zero, add_zero, hc.conjWirtingerDeriv_cauchyTransform hf]
  · intro z hz
    simp only [u, Pi.add_apply, reflectedCauchyTransform_eqOn_sphere f hz, Complex.add_im,
      Complex.conj_im, add_neg_cancel]
  have hderiv : fderiv ℝ u =ᵐ[volume.restrict (ball 0 1)]
      fderiv ℝ (cauchyTransform f) + fderiv ℝ (reflectedCauchyTransform f) := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : ℂ) 1))]
      with z hz
    exact fderiv_add (ht.differentiable one_ne_zero z)
      ((hr.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hz))).restrictScalars ℝ)
  rw [eLpNorm_congr_ae hderiv, add_mul]
  refine (eLpNorm_add_le hp.le).trans (add_le_add ?_ ?_)
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_fderiv_cauchyTransform_le hp hp_top hc hf
        ((subset_tsupport f).trans (hs.trans ball_subset_closedBall)))
  · rw [eLpNorm_fderiv_eq_eLpNorm_deriv_of_differentiableOn hR hr]
    exact hbound hf hs

end TauCeti.UnitDisc
