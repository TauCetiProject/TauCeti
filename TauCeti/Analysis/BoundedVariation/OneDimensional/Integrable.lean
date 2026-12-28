/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.BoundedVariation.OneDimensional.Translation
import TauCeti.Topology.EMetricSpace.BoundedVariation.AtInfinity

/-!
# Integrable functions of bounded variation on the line

An integrable function of bounded variation on the line tends to `0` at `±∞`. It is therefore
bounded by its total variation `V`, and even by `V / 2`: it has to climb to each of its values and
come down again.

Integrability cannot be dropped: the indicator of `[0, ∞)` has total variation `1` and tends to `1`
at `+∞`. The values lie in an arbitrary normed group, which need not be complete: integrability
supplies the limit.

Conversely, a function of bounded variation with values in a Banach space is integrable as soon as
it has an integrable primitive.

## Main results

* `BoundedVariationOn.tendsto_atTop_zero_of_integrable`,
  `BoundedVariationOn.tendsto_atBot_zero_of_integrable`: an integrable function of bounded
  variation tends to `0` at `±∞`.
* `BoundedVariationOn.two_mul_norm_le_eVariationOn_of_integrable`: `2 ‖f x‖ ≤ V`.
* `BoundedVariationOn.norm_le_eVariationOn_of_integrable`: `‖f x‖ ≤ V`.
* `BoundedVariationOn.integrable_of_integrable_primitive`: a function of bounded variation with an
  integrable primitive is integrable.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BoundedVariationOn

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

/-- An integrable function of bounded variation on the line tends to `0` at `+∞`. -/
theorem tendsto_atTop_zero_of_integrable (hf : BoundedVariationOn f univ) (hfi : Integrable f) :
    Tendsto f atTop (𝓝 0) := by
  -- Since `f` is integrable, it takes arbitrarily small values arbitrarily far to the right.
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ᶠ y in atTop, ‖f y‖ < ε := by
    intro hev
    obtain ⟨a, ha⟩ := eventually_atTop.1 hev
    refine (hfi.measure_norm_ge_lt_top hε).ne (measure_mono_top (fun y hy ↦ ?_)
      (Real.volume_Ici (a := a)))
    exact not_lt.1 (ha y hy)
  -- Far to the right `f` varies little, so all its values there are small.
  have hvar := hf.tendsto_eVariationOn_Ici_zero
  simp only [univ_inter, principal_univ, top_inf_eq] at hvar
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨a, ha⟩ := (hvar.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hε))).exists
  obtain ⟨y, hy, hay⟩ := ((hsmall (ε / 2) (half_pos hε)).and_eventually (Ici_mem_atTop a)).exists
  refine ⟨a, fun x hx ↦ ?_⟩
  have hd : dist (f x) (f y) < ε / 2 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (half_pos hε), ← edist_dist]
    exact (eVariationOn.edist_le f hx hay).trans_lt ha
  linarith [dist_triangle (f x) (f y) 0, dist_zero_right (f y)]

/-- An integrable function of bounded variation on the line tends to `0` at `-∞`. -/
theorem tendsto_atBot_zero_of_integrable (hf : BoundedVariationOn f univ) (hfi : Integrable f) :
    Tendsto f atBot (𝓝 0) := by
  have hneg : BoundedVariationOn (f ∘ Neg.neg) univ := ne_top_of_le_ne_top hf <|
    eVariationOn.comp_le_of_antitoneOn f _ (fun _ _ _ _ h ↦ neg_le_neg h) (mapsTo_univ _ _)
  simpa [Function.comp_def] using
    (hneg.tendsto_atTop_zero_of_integrable hfi.comp_neg).comp tendsto_neg_atBot_atTop

/-- An integrable function of bounded variation on the line is bounded by half its total
variation. -/
theorem two_mul_norm_le_eVariationOn_of_integrable (hf : BoundedVariationOn f univ)
    (hfi : Integrable f) (x : ℝ) : 2 * ‖f x‖ ≤ (eVariationOn f univ).toReal := by
  have h := ENNReal.toReal_mono hf (eVariationOn.two_mul_edist_le_of_tendsto
    (hf.tendsto_atBot_zero_of_integrable hfi) (hf.tendsto_atTop_zero_of_integrable hfi) x)
  simpa [edist_zero_right] using h

/-- An integrable function of bounded variation on the line is bounded by its total variation. -/
theorem norm_le_eVariationOn_of_integrable (hf : BoundedVariationOn f univ) (hfi : Integrable f)
    (x : ℝ) : ‖f x‖ ≤ (eVariationOn f univ).toReal := by
  linarith [hf.two_mul_norm_le_eVariationOn_of_integrable hfi x, norm_nonneg (f x)]

/-- A function `g` of bounded variation on the line, with values in a Banach space, is integrable if
it has an integrable primitive `f`. Completeness is needed: otherwise every integral is `0` by
convention, and `f = 0` is a primitive of each constant `g`. -/
theorem integrable_of_integrable_primitive [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E}
    (hg : BoundedVariationOn g univ) (hf : Integrable f)
    (hfg : ∀ x, f x = f 0 + ∫ t in 0..x, g t) : Integrable g := by
  have hgm := hg.stronglyMeasurable
  have hgint (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable (subset_univ _)
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  -- `g x` differs from the increment `f (x + 1) - f x` by the mean of `g (x + s) - g x` over
  -- `s ∈ [0, 1]`.
  have hbound (x : ℝ) : ‖g x‖ₑ ≤
      ‖f (x + 1) - f x‖ₑ + ∫⁻ s in Ioc 0 1, edist (g (x + s)) (g x) := by
    have hmean : ∫ s in Ioc (0 : ℝ) 1, (g (x + s) - g x) = f (x + 1) - f x - g x := by
      rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub
        (by simpa using (hgint x (x + 1)).comp_add_left x) intervalIntegrable_const,
        intervalIntegral.integral_comp_add_left, hfg (x + 1), hfg x, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left (hgint _ _) (hgint _ _)]
      simp
    calc ‖g x‖ₑ = ‖(f (x + 1) - f x) - (f (x + 1) - f x - g x)‖ₑ := by simp
      _ ≤ ‖f (x + 1) - f x‖ₑ + ‖f (x + 1) - f x - g x‖ₑ := eNorm_sub_le
      _ ≤ _ := by
        rw [← hmean]
        simp_rw [eDist_eq_eNorm_sub]
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
  -- By Tonelli and the translation estimate, the last term integrates to at most the variation.
  have hswap : ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, edist (g (x + s)) (g x) ≤ eVariationOn g univ := by
    rw [lintegral_lintegral_swap ((hgm.comp_measurable measurable_add).edist
      (hgm.comp_measurable measurable_fst)).measurable.aemeasurable]
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, edist (g (x + s)) (g x)
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, eVariationOn g univ :=
          setLIntegral_mono' measurableSet_Ioc fun s hs ↦
            (hg.lintegral_edist_comp_add_right_le s).trans <| mul_le_of_le_one_left' <| by
              simpa [abs_of_pos hs.1] using hs.2
      _ = eVariationOn g univ := by simp
  have hinc : Integrable fun x ↦ f (x + 1) - f x := (hf.comp_add_right 1).sub hf
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_add_left' hinc.aestronglyMeasurable.eNorm]
  exact ENNReal.add_lt_top.2 ⟨hinc.2, hswap.trans_lt hg.lt_top⟩

end BoundedVariationOn
