/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Complex.Summability.Convolution
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Late terms from a simple pole of the minor

If the minor `∑ a_{n+1} ξⁿ / n!` of a formal power series `∑ aₙ xⁿ` (`TauCeti.minor`) is, near
`ξ = 0`, the sum `c/(ξ − ω) + h(ξ)` of a simple pole at `ω` and a function `h` holomorphic on a
larger disc, then the coefficients grow like the pole predicts:
`a_{n+1} = −c n! ω^{−(n+1)} + O(n! ρ^{−(n+1)})` for every radius `ρ > 0` of a closed disc on which
`h` is holomorphic. In particular, if `h` is holomorphic on `|ξ| < |ω| + η`, then
`aₙ = −c (n − 1)! ω^{−n} + O((n − 1)! (|ω| + η′)^{−n})` for every `η′ < η` with `|ω| + η′ > 0`.
This is the *late-terms law* of resurgence: the nearest singularity of the Borel transform fixes
the factorial growth of the coefficients, and the next ones bound the correction.

The pole `c/(ξ − ω)` has the Taylor coefficients `−c ω^{−(n+1)}`, so the coefficients of `h` at
`0` are `minor a n + c ω^{−(n+1)}`, and Cauchy's estimate on the circle of radius `ρ` bounds them
by a constant times `ρ^{−n}`. Multiplying by `n!` gives the statement, since
`a_{n+1} = n! minor a n`. No hypothesis `ω ≠ 0` is needed: for `ω = 0` the identity forces
`c = 0`.

## Main results

* `TauCeti.hasSum_neg_div_pow_succ_mul_pow`: the Taylor series `∑ −c ω^{−(n+1)} ξⁿ` of
  `c/(ξ − ω)` on `‖ξ‖ < ‖ω‖`, over any normed field.
* `HasFPowerSeriesAt.exists_norm_le_mul_inv_pow_of_differentiableOn_closedBall`: Cauchy's estimate
  `‖bₙ‖ ≤ K ρ^{−n}` for the coefficients of a scalar power series whose sum is holomorphic on a
  closed disc of radius `ρ`.
* `TauCeti.isBigO_lateTerms_of_differentiableOn_closedBall`: the late-terms law with `h`
  holomorphic on the closed disc of radius `ρ`.
* `TauCeti.isBigO_lateTerms`: the late-terms law with `h` holomorphic on `|ξ| < |ω| + η`, for
  every `η′ < η`.

## References

* E. Delabaere, *Divergent Series, Summability and Resurgence III. Resurgent Methods and the
  First Painlevé Equation*, Lecture Notes in Mathematics 2155, Springer, 2016, Definitions 3.4
  and 3.5, p. 38 (the minor).
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 8, §9
  (Darboux's method).
-/

public section

open Filter Asymptotics Metric
open scoped Nat Topology NNReal

namespace TauCeti

/-- The Taylor series of a simple pole: for `‖ξ‖ < ‖ω‖`,
`c/(ξ − ω) = ∑ₙ −c ω^{−(n+1)} ξⁿ`. -/
theorem hasSum_neg_div_pow_succ_mul_pow {K : Type*} [NormedField K]
    (c : K) {ω ξ : K} (hξ : ‖ξ‖ < ‖ω‖) :
    HasSum (fun n ↦ -(c / ω ^ (n + 1)) * ξ ^ n) (c / (ξ - ω)) := by
  have hω : ω ≠ 0 := norm_pos_iff.1 ((norm_nonneg ξ).trans_lt hξ)
  have hq : ‖ξ / ω‖ < 1 := by
    rwa [norm_div, div_lt_one (norm_pos_iff.2 hω)]
  convert (hasSum_geometric_of_norm_lt_one hq).mul_left (-(c / ω)) using 1
  · funext n
    rw [div_pow, pow_succ]
    field_simp
  · field_simp
    rw [← div_neg, neg_sub]

/-- **Cauchy's estimate for scalar power series coefficients.** If `f` has the power series
`∑ bₙ (ξ − z)ⁿ` at `z` and is holomorphic on the closed disc of radius `ρ > 0` about `z`, then
`‖bₙ‖ ≤ K ρ^{−n}` for a constant `K` and all `n`. -/
theorem _root_.HasFPowerSeriesAt.exists_norm_le_mul_inv_pow_of_differentiableOn_closedBall
    {f : ℂ → ℂ} {b : ℕ → ℂ} {z : ℂ} {ρ : ℝ}
    (hb : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ b) z) (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (closedBall z ρ)) : ∃ K : ℝ, ∀ n, ‖b n‖ ≤ K * ρ⁻¹ ^ n := by
  have hρ' : ((ρ.toNNReal : ℝ≥0) : ℝ) = ρ := Real.coe_toNNReal _ hρ.le
  have hcauchy := (DifferentiableOn.hasFPowerSeriesOnBall (R := ρ.toNNReal) (by rwa [hρ'])
    (Real.toNNReal_pos.2 hρ)).hasFPowerSeriesAt
  rw [hρ'] at hcauchy
  refine ⟨(2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, ‖f (circleMap z ρ θ)‖, fun n ↦ ?_⟩
  have h := norm_cauchyPowerSeries_le f z ρ n
  rwa [← HasFPowerSeriesAt.eq_formalMultilinearSeries hb hcauchy,
    FormalMultilinearSeries.norm_apply_eq_norm_coef, FormalMultilinearSeries.coeff_ofScalars,
    abs_of_pos hρ] at h

/-- If the minor of `a` converges near `0` to `c/ξ + h(ξ)` with `h` continuous at `0`, then
`c = 0`, since `ξ (∑ minor a n ξⁿ − h(ξ))` tends to `0`. -/
private theorem eq_zero_of_hasSum_minor_div_add {a : ℕ → ℂ} {c : ℂ} {h : ℂ → ℂ}
    (hh : ContinuousAt h 0) (hF : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ minor a n * ξ ^ n) (c / ξ + h ξ)) :
    c = 0 := by
  have hG := (hasFPowerSeriesAt_tsum_mul_pow
    (nhdsWithin_le_nhds (hF.mono fun _ hξ ↦ hξ.summable))).continuousAt
  have ht : Tendsto (fun ξ ↦ ξ * ((∑' n, minor a n * ξ ^ n) - h ξ)) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_id.mul (hG.sub hh).tendsto
  refine tendsto_nhds_unique (f := fun ξ ↦ ξ * ((∑' n, minor a n * ξ ^ n) - h ξ))
    (l := 𝓝[≠] 0) (tendsto_const_nhds.congr' ?_) (ht.mono_left nhdsWithin_le_nhds)
  filter_upwards [nhdsWithin_le_nhds hF, self_mem_nhdsWithin] with ξ hξ hξ₀
  rw [hξ.tsum_eq, add_sub_cancel_right, mul_div_cancel₀ c hξ₀]

/-- **The late-terms law** for a simple pole of the minor. If, near `ξ = 0`, the minor of `a`
converges to `c/(ξ − ω) + h(ξ)`, where `h` is holomorphic on the closed disc of radius `ρ > 0`,
then `a_{n+1} = −c n! ω^{−(n+1)} + O(n! ρ^{−(n+1)})`. -/
theorem isBigO_lateTerms_of_differentiableOn_closedBall {a : ℕ → ℂ} {c ω : ℂ} {h : ℂ → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hh : DifferentiableOn ℂ h (closedBall 0 ρ))
    (hF : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ minor a n * ξ ^ n) (c / (ξ - ω) + h ξ)) :
    (fun n ↦ a (n + 1) + c * n ! / ω ^ (n + 1)) =O[atTop] fun n ↦ (n ! : ℝ) / ρ ^ (n + 1) := by
  -- The Taylor series of the pole `c/(ξ − ω)` at `0`; for `ω = 0` the hypothesis forces `c = 0`.
  have hpole : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ -(c / ω ^ (n + 1)) * ξ ^ n) (c / (ξ - ω)) := by
    by_cases hω : ω = 0
    · subst hω
      obtain rfl : c = 0 := eq_zero_of_hasSum_minor_div_add
        (hh.continuousOn.continuousAt (closedBall_mem_nhds 0 hρ)) (by simpa using hF)
      simp
    · filter_upwards [ball_mem_nhds 0 (norm_pos_iff.2 hω)] with ξ hξ
      exact hasSum_neg_div_pow_succ_mul_pow c (mem_ball_zero_iff.1 hξ)
  -- The coefficients `b n` of `h` at `0`, bounded by Cauchy's estimate.
  set b : ℕ → ℂ := fun n ↦ minor a n + c / ω ^ (n + 1)
  have hb : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ b n * ξ ^ n) (h ξ) := by
    filter_upwards [hF, hpole] with ξ h₁ h₂
    convert h₁.sub h₂ using 1
    · funext n
      ring
    · ring
  obtain ⟨K, hK⟩ := ((hasFPowerSeriesAt_tsum_mul_pow
    (nhdsWithin_le_nhds (hb.mono fun _ hξ ↦ hξ.summable))).congr
      (hb.mono fun _ hξ ↦ hξ.tsum_eq)).exists_norm_le_mul_inv_pow_of_differentiableOn_closedBall
    hρ hh
  refine IsBigO.of_bound (K * ρ) (Eventually.of_forall fun n ↦ ?_)
  have ha : a (n + 1) + c * n ! / ω ^ (n + 1) = n ! * b n := by
    simp only [b, minor_def]
    field_simp
  rw [ha, norm_mul, Complex.norm_natCast, Real.norm_of_nonneg (by positivity)]
  calc (n ! : ℝ) * ‖b n‖ ≤ n ! * (K * ρ⁻¹ ^ n) := by gcongr; exact hK n
    _ = K * ρ * (n ! / ρ ^ (n + 1)) := by
      rw [inv_pow]
      field_simp
      ring

/-- **The late-terms law** (resurgence): if, near `ξ = 0`, the minor of `a` converges to
`c/(ξ − ω) + h(ξ)`, where `h` is holomorphic on the disc `|ξ| < |ω| + η`, then for every
`η′ < η` with `|ω| + η′ > 0`, `a_{n+1} = −c n! ω^{−(n+1)} + O(n! (|ω| + η′)^{−(n+1)})`. -/
theorem isBigO_lateTerms {a : ℕ → ℂ} {c ω : ℂ} {h : ℂ → ℂ} {η η' : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 (‖ω‖ + η)))
    (hF : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ minor a n * ξ ^ n) (c / (ξ - ω) + h ξ))
    (hη' : η' < η) (hpos : 0 < ‖ω‖ + η') :
    (fun n ↦ a (n + 1) + c * n ! / ω ^ (n + 1)) =O[atTop]
      fun n ↦ (n ! : ℝ) / (‖ω‖ + η') ^ (n + 1) :=
  isBigO_lateTerms_of_differentiableOn_closedBall hpos
    (hh.mono (closedBall_subset_ball (by linarith))) hF

end TauCeti
