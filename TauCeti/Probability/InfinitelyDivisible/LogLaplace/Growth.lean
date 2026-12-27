/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic

/-!
# Growth of the Laplace exponent of a triplet

Let `T = (b, σ², ν)` be a Lévy–Khintchine triplet with `ν` carried by `[0, ∞)`, and let
`ψ_T(s) = -b s + σ² s² / 2 + ∫ (e^{-s x} - 1 + s x 1_{|x| ≤ 1}) ν(dx)` be its Laplace exponent.
The growth of `ψ_T` at `+∞` reads off the parts of the triplet that carry unbounded variation:

* `ψ_T(s) / s²` tends to `σ² / 2`;
* if `ψ_T` does not outgrow a linear function, then `ν` integrates `min 1 x`.

Together, when `ψ_T(s) = O(s)` at `+∞` there is no Gaussian part and the small jumps are summable,
and then `ψ_T(s)` is minus the subordinator Laplace exponent `TauCeti.laplaceExponent` for `s ≥ 0`
(`TauCeti.tripletLogLaplace_eq_of_integrable_min_one`).

## Main results

* `TauCeti.tendsto_levyLaplaceIntegrand_div_atTop`: for `x ≥ 0`, the integrand divided by `s`
  tends to `x 1_{|x| ≤ 1}` as `s → ∞`.
* `TauCeti.tendsto_tripletLogLaplace_div_sq_atTop`: `ψ_T(s) / s² → σ² / 2`.
* `TauCeti.integrable_min_one_of_frequently_tripletLogLaplace_le`: if `ψ_T(s) ≤ C s` for
  arbitrarily large `s`, then `ν` integrates `min 1 x`.

## References

* J. Bertoin, *Lévy Processes*, Cambridge University Press, 1996, §I.1, Proposition 2(i).
* A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, 2nd ed., Springer, 2014,
  §8.1.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TauCeti

variable {T : LevyTriplet} {C : ℝ}

/-- At a jump size `x ≥ 0`, the Laplace integrand divided by `s` tends to the truncated jump
`x 1_{|x| ≤ 1}` as `s → ∞`. -/
theorem tendsto_levyLaplaceIntegrand_div_atTop {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun s ↦ levyLaplaceIntegrand s x / s) atTop (𝓝 (Real.truncate 1 x)) := by
  have h : Tendsto (fun s : ℝ ↦ (Real.exp (-s * x) - 1) / s) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := -1) (B := 0) ?_ ?_ tendsto_id
    · exact .of_forall fun s ↦ by linarith [Real.exp_pos (-s * x)]
    · filter_upwards [eventually_ge_atTop 0] with s hs
      exact sub_nonpos.2 (Real.exp_le_one_iff.2 (by nlinarith))
  have h' := h.add_const (Real.truncate 1 x)
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with s hs
  rw [levyLaplaceIntegrand_def, add_div, mul_div_cancel_left₀ _ hs]

/-- **The Gaussian variance from the Laplace exponent.** If the Lévy measure of
`T = (b, σ², ν)` is carried by `[0, ∞)`, then `ψ_T(s) / s²` tends to `σ² / 2` as `s → ∞`. -/
theorem tendsto_tripletLogLaplace_div_sq_atTop (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x) :
    Tendsto (fun s ↦ tripletLogLaplace T s / s ^ 2) atTop (𝓝 (T.gaussVar / 2)) := by
  have hinv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  -- The jump part is `o(s²)`, by dominated convergence with the bound `2 min 1 x²` for `s ≥ 1`.
  have hjump : Tendsto (fun s ↦ ∫ x, levyLaplaceIntegrand s x / s ^ 2 ∂T.levyMeasure) atTop
      (𝓝 (∫ _, 0 ∂T.levyMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * min 1 (x ^ 2))
      (.of_forall fun s ↦ by fun_prop) ?_ (T.integrable_min_one_sq.const_mul 2) ?_
    · filter_upwards [eventually_ge_atTop 1] with s hs
      filter_upwards [hν] with x hx
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg s),
        div_le_iff₀ (by positivity)]
      refine (abs_levyLaplaceIntegrand_le (by linarith) hx).trans ?_
      nlinarith [one_le_pow₀ (n := 2) hs, (by positivity : 0 ≤ min 1 (x ^ 2))]
    · filter_upwards [hν] with x hx
      have h := (tendsto_levyLaplaceIntegrand_div_atTop hx).mul hinv
      rw [mul_zero] at h
      exact h.congr fun s ↦ by ring
  have h := ((hinv.const_mul (-T.drift)).add_const (T.gaussVar / 2 : ℝ)).add hjump
  rw [mul_zero, zero_add, integral_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with s hs
  rw [integral_div, tripletLogLaplace_def]
  field_simp

/-- For `s ≥ 1`, the Laplace integrand divided by `s` is nonnegative once the indicator of the large
jumps is added: only jumps `x > 1` make it negative, and then it is at least `-1`. -/
private theorem levyLaplaceIntegrand_div_add_indicator_nonneg {s : ℝ} (hs : 1 ≤ s) (x : ℝ) :
    0 ≤ levyLaplaceIntegrand s x / s + {y : ℝ | 1 ≤ |y|}.indicator 1 x := by
  have hs0 : 0 < s := one_pos.trans_le hs
  rcases le_or_gt |x| 1 with hx1 | hx1
  · refine add_nonneg (div_nonneg ?_ hs0.le) (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    rw [levyLaplaceIntegrand_def, Real.truncate_of_abs_le hx1]
    linarith [Real.add_one_le_exp (-s * x)]
  · have hJ : {y : ℝ | 1 ≤ |y|}.indicator (1 : ℝ → ℝ) x = 1 := by simp [hx1.le]
    rw [hJ, levyLaplaceIntegrand_def, Real.truncate_of_lt_abs hx1, ← neg_le_iff_add_nonneg,
      le_div_iff₀ hs0]
    linarith [Real.exp_pos (-s * x)]

/-- **Summable small jumps.** Let the Lévy measure `ν` of `T` be carried by `[0, ∞)`. If
`ψ_T(s) ≤ C s` for arbitrarily large `s`, then `ν` integrates `min 1 x`. -/
theorem integrable_min_one_of_frequently_tripletLogLaplace_le (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x)
    (h : ∃ᶠ s in atTop, tripletLogLaplace T s ≤ C * s) :
    Integrable (fun x ↦ min 1 x) T.levyMeasure := by
  -- Adding the indicator `J` of the large jumps makes the integrand divided by `s` nonnegative
  -- for `s ≥ 1`, and Fatou's lemma applies.
  have hA : MeasurableSet {x : ℝ | 1 ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  let J : ℝ → ℝ := {x | 1 ≤ |x|}.indicator 1
  have hJm : Measurable J := measurable_one.indicator hA
  have hJ : Integrable J T.levyMeasure :=
    (integrable_indicator_iff hA).2 (integrableOn_const (T.measure_abs_ge_lt_top one_pos).ne)
  have hle : ∃ᶠ s in atTop,
      ∫⁻ x, ENNReal.ofReal (levyLaplaceIntegrand s x / s + J x) ∂T.levyMeasure ≤
        ENNReal.ofReal (C + T.drift + ∫ x, J x ∂T.levyMeasure) := by
    refine (h.and_eventually (eventually_ge_atTop 1)).mono fun s ⟨hψ, hs⟩ ↦ ?_
    have hs0 : 0 < s := one_pos.trans_le hs
    have hL := (T.integrable_levyLaplaceIntegrand hν hs0.le).div_const s
    rw [← ofReal_integral_eq_lintegral_ofReal (by exact hL.add hJ)
      (ae_of_all _ (levyLaplaceIntegrand_div_add_indicator_nonneg hs)),
      integral_add hL hJ, integral_div]
    gcongr
    rw [div_le_iff₀ hs0]
    rw [tripletLogLaplace_def] at hψ
    linarith [(by positivity : 0 ≤ T.gaussVar * s ^ 2 / 2)]
  have hfatou : ∫⁻ x, ENNReal.ofReal (Real.truncate 1 x + J x) ∂T.levyMeasure < ∞ := by
    refine (lintegral_congr_ae ?_).trans_lt <| ((lintegral_liminf_le (u := atTop)
      (f := fun s x ↦ ENNReal.ofReal (levyLaplaceIntegrand s x / s + J x)) fun s ↦ by
        fun_prop).trans (liminf_le_of_frequently_le' hle)).trans_lt ENNReal.ofReal_lt_top
    filter_upwards [hν] with x hx
    exact (((ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_levyLaplaceIntegrand_div_atTop hx).add_const (J x))).liminf_eq).symm
  -- The limit integrand is at least `min 1 x`.
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal ?_).2 (hfatou.trans_le' ?_)⟩
  · exact hν.mono fun x hx ↦ le_min zero_le_one hx
  · refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt |x| 1 with hx | hx
    · rw [Real.truncate_of_abs_le hx]
      exact (min_le_right _ _).trans
        (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) x))
    · have hJx : J x = 1 := by simp [J, hx.le]
      rw [Real.truncate_of_lt_abs hx, zero_add, hJx]
      exact min_le_left _ _

end TauCeti
