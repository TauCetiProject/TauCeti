/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Complex.Summability.Convolution
import Mathlib.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Late terms from a simple pole of the minor

Suppose the minor `∑ a_{n+1} ξⁿ / n!` (`TauCeti.minor`) agrees near zero with
`c/(ξ − ω) + h(ξ)`. If `h` is holomorphic on `|ξ| < ρ` and continuous on `|ξ| ≤ ρ` for `ρ > 0`,
then `a_{n+1} = −c n! ω^{−(n+1)} + O(n! ρ^{−(n+1)})`.
When `c ≠ 0` and `ρ > |ω|`, the nearest singularity is a simple pole at `ω` and its contribution
dominates the error. The bound also holds when the pole term vanishes or cancels.

The pole `c/(ξ − ω)` has the Taylor coefficients `−c ω^{−(n+1)}`, so the coefficients of `h` at
`0` are `minor a n + c ω^{−(n+1)}`, and Cauchy's estimate on the circle of radius `ρ` bounds them
by a constant times `ρ^{−n}`. Multiplying by `n!` gives the statement, since
`a_{n+1} = n! minor a n`. No hypothesis `ω ≠ 0` is needed: for `ω = 0` the identity forces
`c = 0`.

## Main results

* `DiffContOnCl.isBigO_lateTerms_remainder` bounds the remainder for `h` holomorphic on
  `|ξ| < ρ` and continuous on `|ξ| ≤ ρ`, with `ρ > 0`.
* `DifferentiableOn.isBigO_lateTerms_remainder` gives the bound for `h` holomorphic on
  `|ξ| < |ω| + η`, for every `η′ < η` with `ρ = |ω| + η′ > 0`.

## References

* E. Delabaere, *Divergent Series, Summability and Resurgence III. Resurgent Methods and the
  First Painlevé Equation*, Lecture Notes in Mathematics 2155, Springer, 2016, Definitions 3.4
  and 3.5, p. 38 (the minor).
* F. W. J. Olver, *Asymptotics and Special Functions*, A K Peters, 1997, Chapter 8, §9
  (Darboux's method).
-/

public section

open Filter Asymptotics Metric
open scoped Nat Topology

namespace TauCeti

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
  rw [hξ.tsum_eq, add_sub_cancel_right, mul_div_cancel₀ c (Set.mem_compl_singleton_iff.mp hξ₀)]

/-- **The late-terms law** for a local decomposition of the minor of `a` as
`c/(ξ − ω) + h(ξ)` near zero. If `h` is holomorphic on `|ξ| < ρ` and continuous on `|ξ| ≤ ρ`
for `ρ > 0`, then `a_{n+1} = −c n! ω^{−(n+1)} + O(n! ρ^{−(n+1)})`. -/
theorem _root_.DiffContOnCl.isBigO_lateTerms_remainder {a : ℕ → ℂ} {c ω : ℂ} {h : ℂ → ℂ}
    {ρ : ℝ} (hh : DiffContOnCl ℂ h (ball 0 ρ)) (hρ : 0 < ρ)
    (hF : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ minor a n * ξ ^ n) (c / (ξ - ω) + h ξ)) :
    (fun n ↦ a (n + 1) + c * n ! / ω ^ (n + 1)) =O[atTop] fun n ↦ (n ! : ℝ) / ρ ^ (n + 1) := by
  -- The Taylor series of the pole `c/(ξ − ω)` at `0`; for `ω = 0` the hypothesis forces `c = 0`.
  have hpole : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ -(c / ω ^ (n + 1)) * ξ ^ n) (c / (ξ - ω)) := by
    by_cases hω : ω = 0
    · subst hω
      obtain rfl : c = 0 := eq_zero_of_hasSum_minor_div_add
        (hh.continuousOn_ball.continuousAt (closedBall_mem_nhds 0 hρ)) (by simpa using hF)
      simp
    · filter_upwards [eball_mem_nhds (0 : ℂ) (eNorm_pos.mpr hω)] with ξ hξ
      have hs := (Complex.one_div_sub_hasFPowerSeriesOnBall_zero hω).hasSum_ofScalars
        (mem_eball_zero_iff.mp hξ)
      convert hs.mul_left (-c) using 1
      · funext n
        simp [div_eq_mul_inv, mul_assoc]
      · rw [← neg_sub ξ ω, div_neg]
        ring
  -- The coefficients `b n` of `h` at `0`, bounded by Cauchy's estimate.
  set b : ℕ → ℂ := fun n ↦ minor a n + c / ω ^ (n + 1)
  have hb : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ b n * ξ ^ n) (h ξ) := by
    filter_upwards [hF, hpole] with ξ h₁ h₂
    convert h₁.sub h₂ using 1
    · funext n
      ring
    · ring
  have hp : HasFPowerSeriesAt h (.ofScalars ℂ b) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    simpa only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul, mul_comm] using hb
  obtain ⟨K, hK⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hh.continuousOn_ball.mono sphere_subset_closedBall)
  refine IsBigO.of_bound (K * ρ) (Eventually.of_forall fun n ↦ ?_)
  have ha : a (n + 1) + c * n ! / ω ^ (n + 1) = n ! * b n := by
    simp only [b, minor_def]
    field_simp
  rw [ha, norm_mul, Complex.norm_natCast, Real.norm_of_nonneg (by positivity)]
  have hle := hh.norm_coeff_taylorSeries_le_of_forall_mem_sphere_norm_le hρ hK n
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars] at hle
  calc (n ! : ℝ) * ‖b n‖ ≤ n ! * (K / ρ ^ n) := by gcongr
    _ = K * ρ * (n ! / ρ ^ (n + 1)) := by field_simp; ring

/-- **The late-terms law** (resurgence): if, near `ξ = 0`, the minor of `a` converges to
`c/(ξ − ω) + h(ξ)`, where `h` is holomorphic on the disc `|ξ| < |ω| + η`, then for every
`η′ < η` with `|ω| + η′ > 0`, `a_{n+1} = −c n! ω^{−(n+1)} + O(n! (|ω| + η′)^{−(n+1)})`. -/
theorem _root_.DifferentiableOn.isBigO_lateTerms_remainder {a : ℕ → ℂ} {c ω : ℂ} {h : ℂ → ℂ}
    {η η' : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 (‖ω‖ + η)))
    (hF : ∀ᶠ ξ in 𝓝 0, HasSum (fun n ↦ minor a n * ξ ^ n) (c / (ξ - ω) + h ξ))
    (hη' : η' < η) (hpos : 0 < ‖ω‖ + η') :
    (fun n ↦ a (n + 1) + c * n ! / ω ^ (n + 1)) =O[atTop]
      fun n ↦ (n ! : ℝ) / (‖ω‖ + η') ^ (n + 1) :=
  DiffContOnCl.isBigO_lateTerms_remainder
    (hh.diffContOnCl_ball (closedBall_subset_ball (add_lt_add_right hη' _))) hpos hF

end TauCeti
