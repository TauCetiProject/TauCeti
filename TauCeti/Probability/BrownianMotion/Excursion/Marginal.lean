/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Excursion
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# The one-time marginals of the normalized Brownian excursion

Let `e` be a normalized Brownian excursion. At a time `0 < s < 1` the variable `e(s)` has the chi
law with three degrees of freedom and scale `√(s (1 - s))`
(`TauCeti.IsNormalizedExcursion.hasLaw_eval`). This file deduces the mean and the variance of `e(s)`
and two properties of the paths of `e`: almost surely they are nonnegative, and they vanish at the
times `0` and `1`. The definition of a normalized excursion only prescribes the marginals at times
of `(0, 1)`, so the values at `0` and `1` are obtained by continuity: `E e(s) → 0` as `s` tends to
`0` or `1`.

## Main results

* `TauCeti.IsNormalizedExcursion.ae_eval_pos`: for `0 < s < 1`, almost surely `0 < e(s)`.
* `TauCeti.IsNormalizedExcursion.ae_nonneg`: almost surely `0 ≤ e(s)` for all `s`.
* `TauCeti.IsNormalizedExcursion.ae_eval_zero`, `TauCeti.IsNormalizedExcursion.ae_eval_one`: almost
  surely `e(0) = 0` and `e(1) = 0`.
* `TauCeti.IsNormalizedExcursion.integrable_eval`: `e(s)` is integrable.
* `TauCeti.IsNormalizedExcursion.integral_eval`: `E e(s) = 2 √(2 s (1 - s) / π)`.
* `TauCeti.IsNormalizedExcursion.variance_eval`: `Var e(s) = (3 - 8 / π) s (1 - s)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology unitInterval

namespace TauCeti.IsNormalizedExcursion

variable {Ω : Type*} [MeasurableSpace Ω] {e : Ω → C(I, ℝ)} {P : Measure Ω}

/-- At each time of `(0, 1)`, a normalized excursion is almost surely positive. -/
theorem ae_eval_pos (he : IsNormalizedExcursion e P) {s : I} (h0 : 0 < s) (h1 : s < 1) :
    ∀ᵐ ω ∂P, 0 < e ω s :=
  ((he.hasLaw_eval h0 h1).ae_iff (measurable_const.lt measurable_id)).2
    (ae_pos_chiMeasure three_pos)

/-- Almost surely, a normalized excursion is nonnegative at all times. -/
theorem ae_nonneg (he : IsNormalizedExcursion e P) : ∀ᵐ ω ∂P, ∀ s, 0 ≤ e ω s := by
  have hd : Dense (Ioo (0 : I) 1) := by
    simp [dense_iff_closure_eq, closure_Ioo zero_ne_one, eq_univ_iff_forall, le_one']
  obtain ⟨D, hD, hDc, hDd⟩ := hd.exists_countable_dense_subset
  exact ae_forall_apply_mem_of_dense hDc hDd isClosed_Ici fun s hs ↦
    (he.ae_eval_pos (hD hs).1 (hD hs).2).mono fun _ h ↦ h.le

/-- The integrability of `e(s)` for `0 < s < 1`. The restriction on `s` is removed in
`integrable_eval`. -/
private theorem integrable_eval_of_pos_of_lt_one (he : IsNormalizedExcursion e P) {s : I}
    (h0 : 0 < s) (h1 : s < 1) : Integrable (fun ω ↦ e ω s) P :=
  (he.hasLaw_eval h0 h1).integrable <| by
    simpa [Function.id_def] using integrable_pow_chiMeasure 3 _ 1

/-- The mean of `e(s)` for `0 < s < 1`. The restriction on `s` is removed in `integral_eval`. -/
private theorem integral_eval_of_pos_of_lt_one (he : IsNormalizedExcursion e P) {s : I} (h0 : 0 < s)
    (h1 : s < 1) : ∫ ω, e ω s ∂P = 2 * √(2 * (s * (1 - s)) / π) := by
  have hs : 0 < (s : ℝ) * (1 - s) := mul_pos (coe_pos.2 h0) (sub_pos.2 (coe_lt_one.2 h1))
  rw [(he.hasLaw_eval h0 h1).integral_eq, integral_id_chiMeasure zero_le_three (sqrt_pos.2 hs),
    show ((3 : ℝ) + 1) / 2 = 2 by norm_num, Gamma_two, Gamma_three_halves, sqrt_div (by positivity),
    sqrt_mul zero_le_two]
  ring

/-- Almost surely, a normalized excursion vanishes at the end points of `[0, 1]`. -/
private theorem ae_eval_eq_zero (he : IsNormalizedExcursion e P) {s : I}
    (hs : (s : ℝ) * (1 - s) = 0) : ∀ᵐ ω ∂P, e ω s = 0 := by
  -- Approximate `s` by times `u n` of `(0, 1)`; the means of `e (u n)` tend to `0`.
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1
    (show s ∈ closure (Ioo (0 : I) 1) by simp [closure_Ioo zero_ne_one, le_one'])
  refine ae_eq_zero_of_tendsto_of_eLpNorm_le one_ne_zero (g := fun n ω ↦ e ω (u n))
    (c := fun n ↦ ENNReal.ofReal (2 * √(2 * (u n * (1 - u n)) / π)))
    (.of_forall fun ω ↦ ((e ω).continuous.tendsto s).comp hlim) (fun n ↦ ?_) ?_
  · obtain ⟨h0, h1⟩ := hu n
    rw [(he.integrable_eval_of_pos_of_lt_one h0 h1).eLpNorm_one_eq_ofReal_integral_norm,
      ← he.integral_eval_of_pos_of_lt_one h0 h1]
    exact (congrArg _ <| integral_congr_ae <|
      (he.ae_eval_pos h0 h1).mono fun _ h ↦ norm_of_nonneg h.le).le
  · have h : Continuous fun s : I ↦ 2 * √(2 * ((s : ℝ) * (1 - s)) / π) := by fun_prop
    simpa [hs, Function.comp_def] using ENNReal.tendsto_ofReal ((h.tendsto s).comp hlim)

/-- Almost surely, a normalized excursion starts from `0`. -/
theorem ae_eval_zero (he : IsNormalizedExcursion e P) : ∀ᵐ ω ∂P, e ω 0 = 0 :=
  he.ae_eval_eq_zero (by simp)

/-- Almost surely, a normalized excursion ends at `0`. -/
theorem ae_eval_one (he : IsNormalizedExcursion e P) : ∀ᵐ ω ∂P, e ω 1 = 0 :=
  he.ae_eval_eq_zero (by simp)

/-- The value of a normalized excursion at any time of `[0, 1]` is integrable. -/
theorem integrable_eval (he : IsNormalizedExcursion e P) (s : I) :
    Integrable (fun ω ↦ e ω s) P := by
  rcases (nonneg' (t := s)).eq_or_lt with rfl | h0
  · exact (integrable_zero _ _ _).congr (he.ae_eval_zero.mono fun _ h ↦ h.symm)
  rcases (le_one' (t := s)).eq_or_lt with rfl | h1
  · exact (integrable_zero _ _ _).congr (he.ae_eval_one.mono fun _ h ↦ h.symm)
  exact he.integrable_eval_of_pos_of_lt_one h0 h1

/-- **The mean of the normalized excursion**: `E e(s) = 2 √(2 s (1 - s) / π)`, for every time `s` of
`[0, 1]`. -/
theorem integral_eval (he : IsNormalizedExcursion e P) (s : I) :
    ∫ ω, e ω s ∂P = 2 * √(2 * (s * (1 - s)) / π) := by
  rcases (nonneg' (t := s)).eq_or_lt with rfl | h0
  · simp [integral_congr_ae he.ae_eval_zero]
  rcases (le_one' (t := s)).eq_or_lt with rfl | h1
  · simp [integral_congr_ae he.ae_eval_one]
  exact he.integral_eval_of_pos_of_lt_one h0 h1

/-- **The variance of the normalized excursion**: `Var e(s) = (3 - 8 / π) s (1 - s)`, for every time
`s` of `[0, 1]`. -/
theorem variance_eval (he : IsNormalizedExcursion e P) (s : I) :
    Var[fun ω ↦ e ω s; P] = (3 - 8 / π) * (s * (1 - s)) := by
  rcases (nonneg' (t := s)).eq_or_lt with rfl | h0
  · simp [variance_congr he.ae_eval_zero, ← Pi.zero_def, variance_zero]
  rcases (le_one' (t := s)).eq_or_lt with rfl | h1
  · simp [variance_congr he.ae_eval_one, ← Pi.zero_def, variance_zero]
  have hs : 0 < (s : ℝ) * (1 - s) := mul_pos (coe_pos.2 h0) (sub_pos.2 (coe_lt_one.2 h1))
  rw [(he.hasLaw_eval h0 h1).variance_eq, variance_id_chiMeasure zero_le_three (sqrt_pos.2 hs),
    show ((3 : ℝ) + 1) / 2 = 2 by norm_num, Gamma_two, Gamma_three_halves, sq_sqrt hs.le, div_pow,
    div_pow, sq_sqrt pi_pos.le]
  ring

end TauCeti.IsNormalizedExcursion
