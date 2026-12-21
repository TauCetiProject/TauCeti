/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.Lp.BallAverage

/-!
# Hilbert integrals on annuli with bounded radius ratio

For a locally integrable Banach-valued function, the integral of `f(x - t) / (π t)` over
`a ≤ |t| ≤ b` tends to zero at almost every `x`, uniformly for `a ≤ b ≤ C a`, as `a → 0⁺`.
Cancellation reduces the integral to the mean oscillation at a Lebesgue point. For functions
in `Lᵖ` for `1 ≤ p < ∞`, the same integrals tend uniformly to zero at every `x` as `a → ∞`.
These estimates allow annular cutoffs to vary between consecutive geometric scales.

The estimates use real scalar multiplication, so they apply to both real Banach spaces and
the underlying real spaces of complex Banach spaces. The kernel has the usual normalization
`1 / (π t)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → F}

private theorem measurableSet_hilbertAnnulus (a b : ℝ) :
    MeasurableSet {t : ℝ | a ≤ |t| ∧ |t| ≤ b} := by
  measurability

private theorem hilbert_annulus_bound {a b t : ℝ} (ha : 0 < a)
    (ht : a ≤ |t| ∧ |t| ≤ b) : ‖(Real.pi * t)⁻¹‖ ≤ (Real.pi * a)⁻¹ := by
  rw [norm_inv, norm_mul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le)

/-- The Hilbert kernel is integrable against every locally integrable Banach-valued input
on a positive finite annulus. -/
theorem integrableOn_hilbertKernel_smul {a b : ℝ} (ha : 0 < a) {g : ℝ → F}
    (hg : IntegrableOn g {t : ℝ | a ≤ |t| ∧ |t| ≤ b}) :
    IntegrableOn (fun t ↦ (Real.pi * t)⁻¹ • g t) {t : ℝ | a ≤ |t| ∧ |t| ≤ b} := by
  exact hg.bdd_smul (Real.pi * a)⁻¹ (by fun_prop)
    (ae_restrict_of_forall_mem (measurableSet_hilbertAnnulus a b)
      fun _ ht ↦ hilbert_annulus_bound ha ht)

variable [CompleteSpace F]

private theorem hilbert_annulus_cancel {a b : ℝ} (ha : 0 < a) {g : ℝ → F}
    (hg : IntegrableOn g {t : ℝ | a ≤ |t| ∧ |t| ≤ b}) (v : F) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, (Real.pi * t)⁻¹ • g t) =
      ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, (Real.pi * t)⁻¹ • (g t - v) := by
  let S : Set ℝ := {t | a ≤ |t| ∧ |t| ≤ b}
  have hs : MeasurableSet S := measurableSet_hilbertAnnulus a b
  have hfin : volume S ≠ ∞ :=
    (measure_mono (fun t (ht : t ∈ S) ↦
      mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using ht.2)) |>.trans_lt
      (measure_closedBall_lt_top (x := (0 : ℝ)) (r := b))).ne
  have hk : IntegrableOn (fun t : ℝ ↦ (Real.pi * t)⁻¹) S :=
    Measure.integrableOn_of_bounded hfin (by fun_prop)
      (ae_restrict_of_forall_mem hs fun _ ht ↦ hilbert_annulus_bound ha ht)
  have hzero : (∫ t in S, (Real.pi * t)⁻¹) = 0 := by
    apply setIntegral_eq_zero_of_odd
    · ext t
      simp [S]
    · exact .of_forall fun t ↦ by simp
  simp_rw [smul_sub]
  rw [integral_sub (integrableOn_hilbertKernel_smul ha hg) (hk.smul_const v),
    integral_smul_const, hzero, zero_smul, sub_zero]

/-- The annular Hilbert integral is controlled by mean oscillation around any constant.
The comparison ball may have any radius strictly larger than the outer cutoff. -/
theorem norm_integral_hilbertKernel_le_average_norm_sub
    {a b R : ℝ} (ha : 0 < a) (hR : 0 < R) (hb : b < R) (x : ℝ) (v : F)
    (hf : IntegrableOn f (ball x R)) :
    ‖∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, (Real.pi * t)⁻¹ • f (x - t)‖ ≤
      (2 * R / (Real.pi * a)) * ⨍ y in ball x R, ‖f y - v‖ := by
  let S : Set ℝ := {t | a ≤ |t| ∧ |t| ≤ b}
  have hS : MeasurableSet S := measurableSet_hilbertAnnulus a b
  have hpre : (fun t : ℝ ↦ x - t) ⁻¹' ball x R = ball 0 R := by
    ext t
    simp
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left x).restrict_preimage
    (s := ball x R) measurableSet_ball
  rw [hpre] at hmp
  have hg : IntegrableOn (fun t ↦ f (x - t)) (ball 0 R) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding).2 hf
  have hsub : S ⊆ ball 0 R := fun t ht ↦ by
    simpa [Real.dist_eq] using ht.2.trans_lt hb
  have hgi : IntegrableOn (fun t ↦ ‖f (x - t) - v‖) (ball 0 R) :=
    (hg.sub (integrableOn_const measure_ball_lt_top.ne)).norm
  have hreflect : (∫ t in ball 0 R, ‖f (x - t) - v‖) =
      ∫ y in ball x R, ‖f y - v‖ :=
    hmp.integral_comp (MeasurableEquiv.subLeft x).measurableEmbedding (fun y ↦ ‖f y - v‖)
  calc
    _ = ‖∫ t in S, (Real.pi * t)⁻¹ • (f (x - t) - v)‖ :=
      congrArg norm (hilbert_annulus_cancel ha (hg.mono_set hsub) v)
    _ ≤ (Real.pi * a)⁻¹ * ∫ t in S, ‖f (x - t) - v‖ := by
      rw [← integral_const_mul]
      apply norm_integral_le_of_norm_le ((hgi.mono_set hsub).const_mul _)
      exact ae_restrict_of_forall_mem hS fun t ht ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hilbert_annulus_bound ha ht) (norm_nonneg _)
    _ ≤ (Real.pi * a)⁻¹ * ∫ t in ball 0 R, ‖f (x - t) - v‖ := by
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hgi (.of_forall fun _ ↦ norm_nonneg _) (.of_forall hsub))
        (by positivity)
    _ = _ := by
      rw [hreflect, setAverage_eq, smul_eq_mul, Real.volume_real_ball hR.le]
      field_simp

/-- Vanishing mean oscillation on comparison balls implies uniform vanishing of annular
Hilbert integrals along any filter of eventually positive inner radii. -/
theorem tendstoUniformlyOn_integral_hilbertKernel_of_tendsto_average_norm_sub
    {l : Filter ℝ} (x : ℝ) (v : F) (C : ℝ≥0)
    (hpos : ∀ᶠ a in l, 0 < a)
    (hint : ∀ᶠ a in l, IntegrableOn f (ball x (((C : ℝ) + 1) * a)))
    (havg : Tendsto (fun a ↦ ⨍ y in ball x (((C : ℝ) + 1) * a), ‖f y - v‖)
      l (𝓝 0)) :
    TendstoUniformlyOn
      (fun a c : ℝ ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ c * a},
        (Real.pi * t)⁻¹ • f (x - t))
      (fun _ ↦ 0) l (Icc 1 (C : ℝ)) := by
  have hC : 0 < (C : ℝ) + 1 := by positivity
  have hlim := havg.const_mul (2 * ((C : ℝ) + 1) / Real.pi)
  rw [mul_zero] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hlim.eventually (gt_mem_nhds hδ), hint, hpos] with a hδa hfa ha
  intro c hc
  have hb : c * a < ((C : ℝ) + 1) * a := by nlinarith [hc.2]
  have h := norm_integral_hilbertKernel_le_average_norm_sub ha (mul_pos hC ha) hb x v hfa
  have hcoeff : 2 * (((C : ℝ) + 1) * a) / (Real.pi * a) =
      2 * ((C : ℝ) + 1) / Real.pi := by field_simp
  rw [hcoeff] at h
  simpa only [dist_zero_left] using h.trans_lt hδa

/-- At a Lebesgue point, small annular Hilbert integrals tend uniformly to zero as their
radius tends to zero, with the ratio of outer and inner radii in any fixed bounded interval. -/
theorem tendstoUniformlyOn_integral_hilbertKernel_nhdsGT_zero
    (x : ℝ) (hf : IntegrableAtFilter f (𝓝 x) volume)
    (hx : Tendsto (fun r ↦ ⨍ y in ball x r, ‖f y - f x‖) (𝓝[>] 0) (𝓝 0))
    (C : ℝ≥0) :
    TendstoUniformlyOn
      (fun a c : ℝ ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ c * a},
        (Real.pi * t)⁻¹ • f (x - t))
      (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 (C : ℝ)) := by
  have hC : 0 < (C : ℝ) + 1 := by positivity
  have hr : Tendsto (fun a : ℝ ↦ ((C : ℝ) + 1) * a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_iff_comap.2 (comap_mulLeft_nhdsGT_zero hC).ge
  have hint : ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn f (ball x r) :=
    (((tendsto_closedBall_smallSets x).eventually hf.eventually).filter_mono
      nhdsWithin_le_nhds).mono fun _ h ↦ h.mono_set ball_subset_closedBall
  exact tendstoUniformlyOn_integral_hilbertKernel_of_tendsto_average_norm_sub x (f x) C
    self_mem_nhdsWithin (hr.eventually hint) (hx.comp hr)

/-- Almost every point of a locally integrable Banach-valued function has uniformly vanishing
small annular Hilbert integrals, for every fixed bound on the radius ratio. -/
theorem ae_tendstoUniformlyOn_integral_hilbertKernel_nhdsGT_zero
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, ∀ C : ℝ≥0, TendstoUniformlyOn
      (fun a c : ℝ ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ c * a},
        (Real.pi * t)⁻¹ • f (x - t))
      (fun _ ↦ 0) (𝓝[>] 0) (Icc 1 (C : ℝ)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_ball_norm_sub volume hf]
    with x hx C
  exact tendstoUniformlyOn_integral_hilbertKernel_nhdsGT_zero x (hf x) hx C

/-- For a function in `Lᵖ` with `1 ≤ p < ∞`, the large annular Hilbert integrals vanish at every
point, uniformly when the ratio of their radii is bounded. This includes `p = 1`. -/
theorem tendstoUniformlyOn_integral_hilbertKernel_atTop
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hf : MemLp f p volume)
    (x : ℝ) (C : ℝ≥0) :
    TendstoUniformlyOn
      (fun a c : ℝ ↦ ∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ c * a},
        (Real.pi * t)⁻¹ • f (x - t))
      (fun _ ↦ 0) atTop (Icc 1 (C : ℝ)) := by
  have hC : 0 < (C : ℝ) + 1 := by positivity
  have hr : Tendsto (fun a : ℝ ↦ ((C : ℝ) + 1) * a) atTop atTop :=
    tendsto_id.const_mul_atTop hC
  apply tendstoUniformlyOn_integral_hilbertKernel_of_tendsto_average_norm_sub x 0 C
    (eventually_gt_atTop 0)
  · exact .of_forall fun a ↦
      ((hf.locallyIntegrable hp).integrableOn_isCompact (isCompact_closedBall x _)).mono_set
        ball_subset_closedBall
  · simpa only [Function.comp_def, ballAverage_apply, sub_zero] using
      (tendsto_ballAverage_atTop hf.norm hp hp_top x).comp hr

end TauCeti
