/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic
import TauCeti.MeasureTheory.Function.Monotone
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.SecondMoment

/-!
# Radial moments under Steiner symmetrization

Steiner symmetrization decreases the lower Lebesgue integral of any monotone radial weight
`φ ‖x‖` with `φ : ℝ → ℝ≥0∞` monotone on `[0, ∞)` (`TauCeti.lintegral_steinerSymmetrization_le`),
without measurability or finiteness assumptions on the set or weight. When `φ` is strictly
monotone on `[0, ∞)` and the symmetral has finite weighted integral, equality for a
Lebesgue-measurable set holds precisely when it agrees almost everywhere with its symmetral
(`TauCeti.lintegral_steinerSymmetrization_eq_iff`). Thus any strictly increasing radial weight
detects fixed points of an individual symmetrization step, as needed when identifying limits of
successive steps.

For nonnegative monotone real radial weights `φ : ℝ → ℝ`, integrability on a set passes to its
symmetral (`TauCeti.integrableOn_steinerSymmetrization`), the Bochner integral decreases
(`TauCeti.integral_steinerSymmetrization_le`), and equality for a strictly monotone weight
characterizes almost-everywhere fixed points whenever the weight is integrable on the symmetral
(`TauCeti.integral_steinerSymmetrization_eq_iff`).

Orthogonal coordinates express `‖y + t • e‖ = √(‖y‖ ^ 2 + |t| ^ 2)` as a monotone (respectively
strictly monotone) function of `|t|`. The centered-interval comparison on each line
(`TauCeti.lintegral_eball_le`, `TauCeti.lintegral_eball_eq_iff`) and Tonelli's theorem then give
the ambient comparison, including its equality case.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace symmDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem lintegral_line_steinerSymmetrization (e : E) (he : ‖e‖ = 1)
    {φ : ℝ → ℝ≥0∞} (hφ : MonotoneOn φ (Ici 0)) {s : Set E} (y : (ℝ ∙ e)ᗮ)
    (hy : NullMeasurableSet {t : ℝ | (y : E) + t • e ∈ s} volume) :
    (∫⁻ t : ℝ, (steinerSymmetrization e he s).indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e)) ≤
      (∫⁻ t : ℝ, s.indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e)) ∧
      (StrictMonoOn φ (Ici 0) → volume {t : ℝ | (y : E) + t • e ∈ s} ≠ ∞ →
        ((∫⁻ t : ℝ, (steinerSymmetrization e he s).indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e)) =
          (∫⁻ t : ℝ, s.indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e)) ↔
            {t : ℝ | (y : E) + t • e ∈ s} =ᵐ[volume]
              {t : ℝ | (y : E) + t • e ∈ steinerSymmetrization e he s})) := by
  have hline (u : Set E) (hu : NullMeasurableSet {t : ℝ | (y : E) + t • e ∈ u} volume) :
      (∫⁻ t : ℝ, u.indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e)) =
        ∫⁻ t in {t : ℝ | (y : E) + t • e ∈ u}, φ √(‖y‖ ^ 2 + |t| ^ 2) := by
    rw [← lintegral_indicator₀ hu]
    refine lintegral_congr fun t ↦ ?_
    classical
    simp only [indicator_apply, mem_ofPred_eq, sq_abs, ← norm_add_smul_sq e he y t,
      Real.sqrt_sq (norm_nonneg _)]
  have hyS : NullMeasurableSet {t : ℝ | (y : E) + t • e ∈ steinerSymmetrization e he s} volume := by
    rw [lineSection_steinerSymmetrization]
    exact Metric.isOpen_eball.measurableSet.nullMeasurableSet
  rw [hline _ hyS, hline _ hy, lineSection_steinerSymmetrization]
  refine ⟨lintegral_eball_le (φ := fun r : ℝ ↦ φ √(‖y‖ ^ 2 + r ^ 2))
    (fun _ (hr₁ : 0 ≤ _) _ _ h ↦
      hφ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by gcongr))) _,
    fun hφs hfin ↦ lintegral_eball_eq_iff (φ := fun r : ℝ ↦ φ √(‖y‖ ^ 2 + r ^ 2))
      (fun _ (hr₁ : 0 ≤ _) _ _ h ↦ hφs (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (Real.sqrt_lt_sqrt (by positivity) (by nlinarith))) hy hfin⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Steiner symmetrization decreases the lower Lebesgue integral of any monotone radial weight
`φ ‖x‖` with `φ` monotone on `[0, ∞)`. Neither `s` nor `φ` needs to be measurable, and both
`volume s` and the integral may be infinite. -/
theorem lintegral_steinerSymmetrization_le (e : E) (he : ‖e‖ = 1)
    {φ : ℝ → ℝ≥0∞} (hφ : MonotoneOn φ (Ici 0)) (s : Set E) :
    (∫⁻ x in steinerSymmetrization e he s, φ ‖x‖) ≤ ∫⁻ x in s, φ ‖x‖ := by
  let T := toMeasurable volume s
  let S := steinerSymmetrization e he T
  have hT : NullMeasurableSet T volume := (measurableSet_toMeasurable volume s).nullMeasurableSet
  have hS : NullMeasurableSet S volume := nullMeasurableSet_steinerSymmetrization e he hT
  have hφm : Measurable fun x : E ↦ φ ‖x‖ :=
    hφ.measurable_comp continuous_norm.measurable norm_nonneg
  calc ∫⁻ x in steinerSymmetrization e he s, φ ‖x‖
      ≤ ∫⁻ x in S, φ ‖x‖ :=
        lintegral_mono_set (steinerSymmetrization_mono e he (subset_toMeasurable volume s))
    _ = ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ, S.indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e) := by
        rw [← lintegral_indicator₀ hS]
        exact lintegral_eq_lintegral_lintegral_line e he (hφm.aemeasurable.indicator₀ hS)
    _ ≤ ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ, T.indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_nullMeasurableSet_lineSection e he hT] with y hy
        exact (lintegral_line_steinerSymmetrization e he hφ y hy).1
    _ = ∫⁻ x in T, φ ‖x‖ := by
        rw [← lintegral_indicator₀ hT]
        exact (lintegral_eq_lintegral_lintegral_line e he (hφm.aemeasurable.indicator₀ hT)).symm
    _ = ∫⁻ x in s, φ ‖x‖ := by rw [Measure.restrict_toMeasurable_of_sfinite]

/-- Equality in `lintegral_steinerSymmetrization_le` for a strictly monotone radial weight on
`[0, ∞)` and a Lebesgue-measurable set whose symmetral has finite weighted integral characterizes
almost-everywhere fixed points of the symmetrization. -/
theorem lintegral_steinerSymmetrization_eq_iff (e : E) (he : ‖e‖ = 1)
    {φ : ℝ → ℝ≥0∞} (hφ : StrictMonoOn φ (Ici 0)) {s : Set E} (hs : NullMeasurableSet s volume)
    (hfin : (∫⁻ x in steinerSymmetrization e he s, φ ‖x‖) ≠ ∞) :
    (∫⁻ x in steinerSymmetrization e he s, φ ‖x‖) = (∫⁻ x in s, φ ‖x‖) ↔
      s =ᵐ[volume] steinerSymmetrization e he s := by
  refine ⟨fun heq ↦ ?_, fun h ↦ setLIntegral_congr h.symm⟩
  let S := steinerSymmetrization e he s
  have hS : NullMeasurableSet S volume := nullMeasurableSet_steinerSymmetrization e he hs
  have hφm : Measurable fun x : E ↦ φ ‖x‖ :=
    hφ.monotoneOn.measurable_comp continuous_norm.measurable norm_nonneg
  have hformula (u : Set E) (hu : NullMeasurableSet u volume) :
      (∫⁻ x in u, φ ‖x‖) =
        ∫⁻ y : (ℝ ∙ e)ᗮ, ∫⁻ t : ℝ, u.indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e) := by
    rw [← lintegral_indicator₀ hu]
    exact lintegral_eq_lintegral_lintegral_line e he (hφm.aemeasurable.indicator₀ hu)
  have hvol : volume s ≠ ∞ := by
    refine measure_ne_top_of_setLIntegral_ne_top (t := Metric.ball (0 : E) 1)
      measure_ball_lt_top.ne (zero_le.trans_lt (hφ self_mem_Ici zero_le_one zero_lt_one)).ne'
      (Filter.Eventually.of_forall fun x hx ↦ hφ.monotoneOn zero_le_one (norm_nonneg x) ?_)
      (heq ▸ hfin)
    simpa [Metric.mem_ball, dist_zero_right] using hx
  have hle : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      (∫⁻ t : ℝ, S.indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e)) ≤
        ∫⁻ t : ℝ, s.indicator (fun x ↦ φ ‖x‖) ((y : E) + t • e) := by
    filter_upwards [ae_nullMeasurableSet_lineSection e he hs] with y hy
    exact (lintegral_line_steinerSymmetrization e he hφ.monotoneOn y hy).1
  rw [hformula S hS] at heq hfin
  rw [hformula s hs] at heq
  have hpoint := (lintegral_eq_iff_ae_eq_of_ae_le hfin
    (aemeasurable_lintegral_line e he (hφm.aemeasurable.indicator₀ hs)) hle).mp heq
  have hzero : volume (s ∆ S) = 0 := by
    refine (volume_eq_zero_iff_ae_volume_lineSection_eq_zero e he (hs.symmDiff hS)).mpr ?_
    filter_upwards [hpoint, ae_nullMeasurableSet_lineSection e he hs,
      ae_volume_lineSection_lt_top e he hs hvol] with y hy hys hyfin
    exact measure_symmDiff_eq_zero_iff.mpr
      (((lintegral_line_steinerSymmetrization e he hφ.monotoneOn y hys).2 hφ hyfin.ne).mp hy)
  exact measure_symmDiff_eq_zero_iff.mp hzero

/-- A nonnegative monotone radial weight that is integrable on a set remains integrable on its
Steiner symmetral, without measurability assumptions on the set or weight. -/
theorem integrableOn_steinerSymmetrization (e : E) (he : ‖e‖ = 1)
    {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ici 0)) (hφ0 : 0 ≤ φ 0) {s : Set E}
    (h : IntegrableOn (fun x ↦ φ ‖x‖) s volume) :
    IntegrableOn (fun x ↦ φ ‖x‖) (steinerSymmetrization e he s) volume := by
  have hmeas : Measurable fun x : E ↦ φ ‖x‖ :=
    hφ.measurable_comp continuous_norm.measurable norm_nonneg
  have hnonneg : ∀ x : E, 0 ≤ φ ‖x‖ :=
    fun x ↦ hφ0.trans (hφ self_mem_Ici (norm_nonneg x) (norm_nonneg x))
  have hmono : MonotoneOn (fun r ↦ ENNReal.ofReal (φ r)) (Ici 0) :=
    fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal (hφ hx hy hxy)
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (.of_forall hnonneg)).mp ?_
  exact ne_top_of_le_ne_top
    ((lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
      (.of_forall hnonneg)).mpr h)
    (lintegral_steinerSymmetrization_le e he hmono s)

/-- Steiner symmetrization decreases the Bochner integral of any nonnegative monotone radial
weight integrable on the set, without measurability assumptions on the set or weight. -/
theorem integral_steinerSymmetrization_le (e : E) (he : ‖e‖ = 1)
    {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ici 0)) (hφ0 : 0 ≤ φ 0) {s : Set E}
    (h : IntegrableOn (fun x ↦ φ ‖x‖) s volume) :
    (∫ x in steinerSymmetrization e he s, φ ‖x‖) ≤ ∫ x in s, φ ‖x‖ := by
  have hnonneg : ∀ x : E, 0 ≤ φ ‖x‖ :=
    fun x ↦ hφ0.trans (hφ self_mem_Ici (norm_nonneg x) (norm_nonneg x))
  have hmono : MonotoneOn (fun r ↦ ENNReal.ofReal (φ r)) (Ici 0) :=
    fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal (hφ hx hy hxy)
  have hS := integrableOn_steinerSymmetrization e he hφ hφ0 h
  have hle := lintegral_steinerSymmetrization_le e he hmono s
  rw [← ofReal_integral_eq_lintegral_ofReal hS (.of_forall hnonneg),
    ← ofReal_integral_eq_lintegral_ofReal h (.of_forall hnonneg)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hnonneg)).mp hle

/-- Equality of Bochner integrals of a nonnegative strictly monotone radial weight characterizes
almost-everywhere fixed points of a Steiner symmetrization, provided the weight is integrable on
the symmetral. -/
theorem integral_steinerSymmetrization_eq_iff (e : E) (he : ‖e‖ = 1)
    {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Ici 0)) (hφ0 : 0 ≤ φ 0)
    {s : Set E} (hs : NullMeasurableSet s volume)
    (h : IntegrableOn (fun x ↦ φ ‖x‖) (steinerSymmetrization e he s) volume) :
    (∫ x in steinerSymmetrization e he s, φ ‖x‖) = (∫ x in s, φ ‖x‖) ↔
      s =ᵐ[volume] steinerSymmetrization e he s := by
  have hnonneg : ∀ x : E, 0 ≤ φ ‖x‖ :=
    fun x ↦ hφ0.trans (hφ.monotoneOn self_mem_Ici (norm_nonneg x) (norm_nonneg x))
  have hstrict : StrictMonoOn (fun r ↦ ENNReal.ofReal (φ r)) (Ici 0) :=
    fun _ hx _ hy hxy ↦ (ENNReal.ofReal_lt_ofReal_iff
      (hφ0.trans_lt (hφ self_mem_Ici hy (hx.trans_lt hxy)))).2 (hφ hx hy hxy)
  by_cases hint : IntegrableOn (fun x ↦ φ ‖x‖) s volume
  · have hfin : (∫⁻ x in steinerSymmetrization e he s, ENNReal.ofReal (φ ‖x‖)) ≠ ∞ :=
      (ofReal_integral_eq_lintegral_ofReal h (.of_forall hnonneg)) ▸ ENNReal.ofReal_ne_top
    have heq := lintegral_steinerSymmetrization_eq_iff e he hstrict hs hfin
    rw [← ofReal_integral_eq_lintegral_ofReal h (.of_forall hnonneg),
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnonneg),
      ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) (integral_nonneg hnonneg)] at heq
    exact heq
  · refine iff_of_false (fun heq ↦ hint ?_) (fun hae ↦ hint (h.congr_set_ae hae))
    rw [integral_undef hint] at heq
    have : Nontrivial E := ⟨e, 0, fun h0 ↦ by simp [h0] at he⟩
    have hzero : (∫⁻ x in steinerSymmetrization e he s, ENNReal.ofReal (φ ‖x‖)) = 0 := by
      rw [← ofReal_integral_eq_lintegral_ofReal h (.of_forall hnonneg), heq, ENNReal.ofReal_zero]
    have hae0 : (fun x : E ↦ ENNReal.ofReal (φ ‖x‖)) =ᵐ[volume.restrict
        (steinerSymmetrization e he s)] 0 :=
      (lintegral_eq_zero_iff
        (hstrict.monotoneOn.measurable_comp continuous_norm.measurable norm_nonneg)).mp hzero
    have hpos : ∀ᵐ x ∂volume.restrict (steinerSymmetrization e he s),
        0 < ENNReal.ofReal (φ ‖x‖) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [ae_iff.2 (by simp : volume {x : E | ¬ x ≠ 0} = 0)] with x hx
      exact ENNReal.ofReal_pos.2
        (hφ0.trans_lt (hφ self_mem_Ici (norm_nonneg x) (norm_pos_iff.2 hx)))
    have hvolS : volume (steinerSymmetrization e he s) = 0 := by
      have hbot : ∀ᵐ _ ∂volume.restrict (steinerSymmetrization e he s), False :=
        (hae0.and hpos).mono fun _ ⟨h0, hp⟩ ↦ by
          simp only [Pi.zero_apply] at h0
          exact (h0 ▸ hp).false
      simpa [Measure.restrict_apply_univ] using ae_iff.1 hbot
    rw [volume_steinerSymmetrization e he hs] at hvolS
    rw [IntegrableOn, Measure.restrict_eq_zero.2 hvolS]
    exact integrable_zero_measure

end TauCeti
