/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.InfinitelyDivisible.Stable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.GrowingWindow
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Annulus

/-!
# The characteristic function at the scale of the norming constants in a stable domain

Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n` and
characteristic function `φ`, and suppose that `(S n - b n) / a n` converges in distribution to a
stable law with index `α` and characteristic function `ψ`. Then `φ(t / a n) ^ n` is, up to a
phase, the characteristic function `ψₙ(t)` of `(S n - b n) / a n`, and `ψₙ(t) → ψ(t)` uniformly for
`t` in a bounded set. A local limit theorem needs more: the convergence of `ψₙ` to `ψ` in `L¹` on a
growing interval `|t| ≤ T |a n|`. This file proves it for every `T > 0` such that `‖φ(u)‖ < 1` for
`0 < |u| ≤ T`. If the `X i` are integers with maximal span `d`, this condition says that
`T < 2 π / d` (`MeasureTheory.Measure.HasMaximalSpan.norm_charFun_lt_one_of_abs_lt`), and inversion
on the integers uses `T = π / d`; if the law of `X 0` is not a lattice law, it holds for every `T`
(`MeasureTheory.Measure.norm_charFun_lt_one_of_not_isLatticeLaw`). The condition cannot be dropped:
if the `X i` are integers, then `‖φ(2 π)‖ = 1`.

The bound behind this is that, for every `θ < 1`, there is `c > 0` with

  `‖φ(t / a n)‖ ^ n ≤ exp (-c |t| ^ (θ α))` for `1 ≤ |t| ≤ T |a n|` and all large `n`.

For `θ > 0` the right-hand side is integrable, and the `L¹` convergence follows by dominated
convergence. The bound replaces the bound by a Gaussian function that a Taylor expansion of `φ`
gives when the variance is finite. The exponent `θ α` can be any number less than `α`.

## Proof

The bound is first proved for some small `T = δ`. Stability gives `r > 1` with
`‖ψ(r t)‖ = ‖ψ(t)‖ ^ 2`, namely `r = 2 ^ (1 / α)`. For large `n` and
`t` in a compact set without `0`, this and the uniform convergence give
`‖φ(r u)‖ ≤ ‖φ(u)‖ ^ κ` at `u = t / a n`, for a given `κ < 2`. Since `|a n| → ∞` and
`|a (n + 1)| = O(|a n|)`, one compact set of `t` is enough to reach every small `u ≠ 0`. Iterating,
`‖φ(r ^ k u)‖ ≤ ‖φ(u)‖ ^ (κ ^ k)` as long as `|r ^ k u| ≤ δ`. A frequency `t` with
`1 ≤ |t| ≤ δ |a n|` is `r ^ k s` with `1 ≤ |s| ≤ r`, where `‖φ(s / a n)‖ ^ n ≤ η < 1`, so
`‖φ(t / a n)‖ ^ n ≤ η ^ (κ ^ k)`; with `κ = r ^ (θ α) = 2 ^ θ`, the exponent `κ ^ k` is at least
`|t| ^ (θ α) / κ`.

To pass from `δ` to `T`, write `ρ = θ α`, which may be assumed nonnegative. At `t = v a n`, for a
fixed small `v > 0` with `φ(v) ≠ 0`, the bound reads `‖φ(v)‖ ^ n ≤ exp (-c (v |a n|) ^ ρ)`, so
`|a n| ^ ρ = O(n)`. On `δ |a n| < |t| ≤ T |a n|`, compactness gives
`‖φ(t / a n)‖ ^ n ≤ exp (-κ' n)` for some `κ' > 0`, and `|t| ^ ρ ≤ (T |a n|) ^ ρ = O(n)`, so this is
again at most `exp (-c' |t| ^ ρ)`.

This argument needs neither the regular variation of `a` nor truncated moments of `X 0`.

## Main results

* `ProbabilityTheory.iIndepFun.exists_norm_charFun_pow_le_exp_of_norm_charFun_lt_one`: the bound
  above; `ProbabilityTheory.iIndepFun.exists_norm_charFun_pow_le_exp`: the bound for some small
  `T`, with no condition on `φ`.
* `ProbabilityTheory.iIndepFun.exists_integrable_norm_charFun_pow_le`: for `T` as above, one
  integrable function that bounds `‖φ(t / a n)‖ ^ n` on `|t| ≤ T |a n|` for all large `n`.
* `ProbabilityTheory.iIndepFun.tendsto_integral_norm_indicator_charFun_sub`: for `T > 0` as above,
  the convergence in `L¹` of `ψₙ`, cut off to `-T |a n| < t ≤ T |a n|`, to `ψ`.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters-Noordhoff, 1971, (4.2.7) in the proof of Theorem 4.2.1, p. 123, where the bound for
  small `T` is derived from Karamata's representation of slowly varying functions; that proof
  treats the rest of the window separately.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology

namespace TauCeti

section Window

/-! ### From a small window to a large one -/

variable {μ : Measure ℝ} {a : ℕ → ℝ} {δ c ρ T : ℝ}

/-- For `ρ ≥ 0`, a bound of `‖charFun μ (t / a n)‖ ^ n` by `exp (-c |t| ^ ρ)` on
`1 ≤ |t| ≤ δ |a n|` forces `|a n| ^ ρ = O(n)`. -/
private theorem exists_eventually_abs_rpow_le [IsFiniteMeasure μ] [NeZero μ] (hδ : 0 < δ)
    (hc : 0 < c) (hρ : 0 ≤ ρ) (hbound : ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * |a n| →
      ‖charFun μ (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ ρ))) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, |a n| ^ ρ ≤ C * n := by
  -- Compare the two sides at `t = v a n`, for a frequency `v ∈ (0, δ]` with `φ(v) ≠ 0`.
  obtain ⟨v, hv, hv0, hvδ⟩ : ∃ v, charFun μ v ≠ 0 ∧ v ∈ Ioc 0 δ := by
    have h0 : ∀ᶠ v in 𝓝 (0 : ℝ), charFun μ v ≠ 0 :=
      continuous_charFun_of_opensMeasurableSpace.continuousAt.eventually_ne
        (by simp [measureReal_eq_zero_iff, NeZero.ne μ])
    exact ((h0.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT hδ)).exists
  set K := |Real.log ‖charFun μ v‖|
  refine ⟨(c + K) / (c * v ^ ρ), by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have habs : |v * a n| = v * |a n| := by rw [abs_mul, abs_of_pos hv0]
  have key : c * (v * |a n|) ^ ρ ≤ (c + K) * n := by
    rcases le_or_gt (v * |a n|) 1 with h1 | h1
    · calc c * (v * |a n|) ^ ρ ≤ c * 1 := by gcongr; exact Real.rpow_le_one (by positivity) h1 hρ
        _ ≤ (c + K) * n := by gcongr; linarith [abs_nonneg (Real.log ‖charFun μ v‖)]
    · have han : a n ≠ 0 := fun h ↦ by norm_num [h] at h1
      have h2 := hn (v * a n) (by rw [habs]; exact h1.le) (by rw [habs]; gcongr)
      rw [mul_div_cancel_right₀ _ han, habs] at h2
      have hlog : n * Real.log ‖charFun μ v‖ ≤ -(c * (v * |a n|) ^ ρ) := by
        simpa only [Real.log_pow, Real.log_exp] using Real.log_le_log (by positivity) h2
      nlinarith [neg_abs_le (Real.log ‖charFun μ v‖)]
  rw [Real.mul_rpow hv0.le (abs_nonneg _)] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- A bound of `‖charFun μ (t / a n)‖ ^ n` by `exp (-c |t| ^ ρ)` on `1 ≤ |t| ≤ δ |a n|` forces
`|t| ^ ρ = O(n)`, uniformly on `1 ≤ |t| ≤ T |a n|`, for every `T`. -/
private theorem exists_eventually_forall_abs_rpow_le [IsFiniteMeasure μ] [NeZero μ] (hδ : 0 < δ)
    (hc : 0 < c) (hbound : ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * |a n| →
      ‖charFun μ (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ ρ))) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ t, 1 ≤ |t| → |t| ≤ T * |a n| → |t| ^ ρ ≤ C * n := by
  rcases le_total ρ 0 with hρ | hρ
  · -- For `ρ ≤ 0`, already `|t| ^ ρ ≤ 1`.
    refine ⟨1, one_pos, (eventually_ge_atTop 1).mono fun n hn t ht1 _ ↦ ?_⟩
    rw [one_mul]
    exact (Real.rpow_le_one_of_one_le_of_nonpos ht1 hρ).trans (by exact_mod_cast hn)
  obtain ⟨C, hC, hgrowth⟩ := exists_eventually_abs_rpow_le hδ hc hρ hbound
  refine ⟨|T| ^ ρ * C + 1, by positivity, hgrowth.mono fun n hn t _ htT ↦ ?_⟩
  calc |t| ^ ρ ≤ (|T| * |a n|) ^ ρ := by
        gcongr
        exact htT.trans (by gcongr; exact le_abs_self T)
    _ = |T| ^ ρ * |a n| ^ ρ := Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
    _ ≤ |T| ^ ρ * (C * n) := by gcongr
    _ ≤ (|T| ^ ρ * C + 1) * n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- A bound of `‖charFun μ (t / a n)‖ ^ n` by `exp (-c |t| ^ ρ)` on `1 ≤ |t| ≤ δ |a n|` extends,
with a smaller constant, to `1 ≤ |t| ≤ T |a n|` for every `T` such that `‖charFun μ u‖ < 1` for
`0 < |u| ≤ T`. -/
private theorem exists_norm_charFun_pow_le_exp_of_abs_le_mul (hδ : 0 < δ) (hc : 0 < c)
    (hbound : ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * |a n| →
      ‖charFun μ (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ ρ)))
    (hT : ∀ u ≠ 0, |u| ≤ T → ‖charFun μ u‖ < 1) :
    ∃ c' > 0, ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ T * |a n| →
      ‖charFun μ (t / a n)‖ ^ n ≤ Real.exp (-(c' * |t| ^ ρ)) := by
  rcases le_or_gt T 0 with hT0 | hT0
  · refine ⟨1, one_pos, .of_forall fun n t ht1 htT ↦ ?_⟩
    linarith [mul_nonpos_of_nonpos_of_nonneg hT0 (abs_nonneg (a n))]
  by_cases h0 : charFun μ = 0
  · refine ⟨1, one_pos, (eventually_ne_atTop 0).mono fun n hn t _ _ ↦ ?_⟩
    simpa [h0, hn] using (Real.exp_pos _).le
  have : IsFiniteMeasure μ := by_contra fun h ↦ h0 (charFun_of_not_isFiniteMeasure h)
  have : NeZero μ := ⟨fun h ↦ h0 (by ext; simp [h])⟩
  obtain ⟨C, hC, hgrowth⟩ := exists_eventually_forall_abs_rpow_le (T := T) hδ hc hbound
  -- By compactness, `‖φ(u)‖ ≤ 1 - κ ≤ exp (-κ)` on `δ ≤ |u| ≤ T`.
  obtain ⟨κ, hκ, hfar⟩ := (isCompact_annulus (0 : ℝ) δ T).exists_forall_le'
    (f := fun u ↦ 1 - ‖charFun μ u‖) (a := 0) (by fun_prop) fun u hu ↦ sub_pos.2 <|
      hT u (fun hu0 ↦ by simp [hu0, hδ.not_ge] at hu) (by simpa using hu.2)
  refine ⟨min c (κ / C), by positivity, ?_⟩
  filter_upwards [hbound, hgrowth] with n hn hgn t ht1 htT
  rcases le_or_gt |t| (δ * |a n|) with htδ | htδ
  · refine (hn t ht1 htδ).trans ?_
    gcongr
    exact min_le_left _ _
  -- For `δ |a n| < |t| ≤ T |a n|`, `|t| ^ ρ ≤ C n`, while `‖φ(t / a n)‖ ≤ exp (-κ)`.
  have han : 0 < |a n| := pos_of_mul_pos_right ((one_pos.trans_le ht1).trans_le htT) hT0.le
  calc ‖charFun μ (t / a n)‖ ^ n ≤ Real.exp (-κ) ^ n := by
        gcongr
        have := hfar (t / a n) (by
          rw [mem_ofPred_eq, Real.dist_0_eq_abs, abs_div]
          exact ⟨(le_div_iff₀ han).2 htδ.le, (div_le_iff₀ han).2 htT⟩)
        linarith [Real.add_one_le_exp (-κ)]
    _ = Real.exp (-(κ * n)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-(min c (κ / C) * |t| ^ ρ)) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        calc min c (κ / C) * |t| ^ ρ ≤ κ / C * (C * n) := by
              gcongr
              · exact min_le_right _ _
              · exact hgn t ht1 htT
          _ = κ * n := by field_simp

end Window

section Modulus

/-! ### Powers of the modulus that converge locally uniformly

The hypothesis `h` says that `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` as `n → ∞`, locally
uniformly in `t`. -/

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] {a : ℕ → ℝ}
  (h : ∀ t, Tendsto (fun x : ℕ × ℝ ↦ ‖charFun μ (x.2 / a x.1)‖ ^ x.1) (atTop ×ˢ 𝓝 t)
    (𝓝 ‖charFun ν t‖))

include h

omit [IsProbabilityMeasure μ] in
/-- The pointwise form of the hypothesis `h`. -/
private theorem tendsto_norm_charFun_div_pow (t : ℝ) :
    Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖) :=
  (h t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The norming constants are eventually nonzero. -/
private theorem eventually_ne_zero (hν : IsStableLaw ν) :
    ∀ᶠ n in atTop, a n ≠ 0 := by
  filter_upwards [(tendsto_norm_charFun_div_pow h 1).eventually_ne
    (hν.norm_charFun_lt_one one_ne_zero).ne] with n hn h0
  simp [h0] at hn

/-- The norming constants satisfy `|a (n + 1)| ≤ K |a n|` for large `n`. -/
private theorem exists_eventually_abs_succ_le (hν : IsStableLaw ν) :
    ∃ K ≥ 0, ∀ᶠ n in atTop, |a (n + 1)| ≤ K * |a n| := by
  have := hν.isProbabilityMeasure
  obtain ⟨c, hc, hc1⟩ := exists_between
    ((Real.sqrt_lt' one_pos).2 (by simpa using hν.norm_charFun_lt_one one_ne_zero))
  have hc0 : 0 < c := (Real.sqrt_nonneg _).trans_lt hc
  -- `‖φ(s / a n)‖ ^ n > c` for `|s| < ε` and large `n`, while `‖φ(1 / a n)‖ ^ n < c ^ 2`.
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1
    ((h 0).eventually (lt_mem_nhds (a := c) (by simpa using hc1)))
  obtain ⟨ε, hε, hεq⟩ := Metric.eventually_nhds_iff_ball.1 hq
  have h1 : ∀ᶠ n in atTop, ‖charFun μ (1 / a n)‖ ^ n < c ^ 2 :=
    (tendsto_norm_charFun_div_pow h 1).eventually (gt_mem_nhds ((Real.sqrt_lt' hc0).1 hc))
  refine ⟨ε⁻¹, by positivity, ?_⟩
  filter_upwards [hp, eventually_ne_zero h hν, (tendsto_add_atTop_nat 1).eventually h1,
    eventually_ge_atTop 1] with n hn han hn1 hn0
  by_contra! hlt
  have han1 : 0 < |a (n + 1)| := (by positivity : 0 ≤ ε⁻¹ * |a n|).trans_lt hlt
  -- The frequency `1 / a (n + 1)` is `s / a n` for `s = a n / a (n + 1)`, and `|s| < ε`.
  have hs : a n / a (n + 1) ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, div_lt_iff₀ han1]
    rwa [inv_mul_lt_iff₀ hε] at hlt
  have hcn := hpq hn (hεq _ hs)
  rw [div_div_cancel_left₀ han, ← one_div] at hcn
  refine (hn1.trans (pow_lt_pow_left₀ hcn hc0.le two_ne_zero)).not_ge ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one _) (by omega)

/-- The norming constants tend to infinity in absolute value. -/
private theorem tendsto_abs_atTop (hν : IsStableLaw ν) : Tendsto (|a ·|) atTop atTop := by
  have := hν.isProbabilityMeasure
  refine tendsto_atTop.2 fun M ↦ ?_
  by_contra hM
  simp only [not_eventually, not_le] at hM
  -- Otherwise `‖φ(v)‖ ^ n = ‖φ((v a n) / a n)‖ ^ n` stays away from `0`, so `‖φ(v)‖ = 1`.
  have hφ (v : ℝ) : ‖charFun μ v‖ = 1 := by
    obtain ⟨m, hm0, hm⟩ := (isCompact_closedBall (0 : ℝ) (|v| * M)).exists_forall_le'
      (f := fun s ↦ ‖charFun ν s‖) (by fun_prop)
      fun s _ ↦ norm_pos_iff.2 (hν.isInfinitelyDivisible.charFun_ne_zero s)
    have hlow :=
      (isCompact_closedBall (0 : ℝ) (|v| * M)).eventually_forall_mem_of_tendsto_prod_nhds
        (f := fun n t ↦ ‖charFun μ (t / a n)‖ ^ n) isOpen_Ioi (fun t _ ↦ h t)
        (fun t ht ↦ (half_lt_self hm0).trans_le (hm t ht))
    by_contra hv
    refine (half_pos hm0).not_ge (ge_of_tendsto_of_frequently (tendsto_pow_atTop_nhds_zero_of_lt_one
      (norm_nonneg _) ((norm_charFun_le_one v).lt_of_ne hv)) ?_)
    refine (hM.and_eventually ((eventually_ne_zero h hν).and hlow)).mono fun n ⟨hn, han, hnm⟩ ↦ ?_
    simpa [han] using (hnm (v * a n) (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul]; gcongr)).le
  refine (hν.norm_charFun_lt_one one_ne_zero).ne
    (tendsto_nhds_unique (tendsto_norm_charFun_div_pow h 1) ?_)
  simp [hφ]

/-- There is `K` such that every small `u ≠ 0` is `t / a n` with `1 ≤ |t| ≤ K` and `n` as large as
prescribed. -/
private theorem exists_forall_eventually_exists_abs_mul_mem (hν : IsStableLaw ν) :
    ∃ K, ∀ N, ∀ᶠ u in 𝓝[≠] 0, ∃ n ≥ N, |u * a n| ∈ Icc 1 K := by
  obtain ⟨K, hK0, hK⟩ := exists_eventually_abs_succ_le h hν
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hK
  refine ⟨K, fun N ↦ ?_⟩
  set N₁ := max N N₀
  have hsmall : ∀ᶠ u in 𝓝[≠] (0 : ℝ), |u * a N₁| < 1 := by
    refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
    simp
  filter_upwards [hsmall, self_mem_nhdsWithin] with u hu hu0
  -- Take the first `n ≥ N₁` with `|u a n| ≥ 1`.
  have hex : ∃ k, 1 ≤ |u * a (N₁ + k)| := by
    obtain ⟨n, hna, hn⟩ := (((tendsto_abs_atTop h hν).eventually_gt_atTop |u|⁻¹).and
      (eventually_ge_atTop N₁)).exists
    refine ⟨n - N₁, ?_⟩
    rw [Nat.add_sub_cancel' hn, abs_mul]
    exact ((inv_lt_iff_one_lt_mul₀' (abs_pos.2 hu0)).1 hna).le
  classical
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦
    hu.not_ge ((Nat.find_eq_zero hex).1 h0)
  have hk1 : |u * a (N₁ + k)| < 1 := not_le.1 (Nat.find_min hex (by omega))
  have hk2 := Nat.find_spec hex
  rw [hk] at hk2
  have hstep := hN₀ (N₁ + k) (by omega)
  refine ⟨N₁ + (k + 1), by omega, hk2, ?_⟩
  calc |u * a (N₁ + (k + 1))| = |u| * |a (N₁ + k + 1)| := by rw [abs_mul, add_assoc]
    _ ≤ |u| * (K * |a (N₁ + k)|) := by gcongr
    _ = K * |u * a (N₁ + k)| := by rw [abs_mul]; ring
    _ ≤ K := mul_le_of_le_one_right hK0 hk1.le

/-- If `‖charFun ν (r t)‖ = ‖charFun ν t‖ ^ 2` for all `t`, then for every `κ < 2` the bound
`‖charFun μ (r u)‖ ≤ ‖charFun μ u‖ ^ κ` holds for all small `u ≠ 0`. -/
private theorem eventually_norm_charFun_mul_le_rpow (hν : IsStableLaw ν) {r κ : ℝ}
    (hr : ∀ t, ‖charFun ν t‖ ^ 2 = ‖charFun ν (r * t)‖)
    (hκ : κ < 2) :
    ∀ᶠ u in 𝓝[≠] 0, ‖charFun μ (r * u)‖ ≤ ‖charFun μ u‖ ^ κ := by
  have := hν.isProbabilityMeasure
  obtain ⟨K, hK⟩ := exists_forall_eventually_exists_abs_mul_mem h hν
  have hpos (t : ℝ) : 0 < ‖charFun ν t‖ :=
    norm_pos_iff.2 (hν.isInfinitelyDivisible.charFun_ne_zero t)
  have hcomp := (isCompact_annulus (0 : ℝ) 1 K).eventually_forall_mem_of_tendsto_prod_nhds
    (f := fun n t ↦ (‖charFun μ (t / a n)‖ ^ n) ^ κ - ‖charFun μ (r * t / a n)‖ ^ n)
    (g := fun t ↦ ‖charFun ν t‖ ^ κ - ‖charFun ν (r * t)‖) isOpen_Ioi
    (fun t _ ↦ ((h t).rpow_const (Or.inl (hpos t).ne')).sub ((h (r * t)).comp
      (tendsto_id.prodMap ((continuous_const_mul r).tendsto t)))) (fun t ht ↦ by
      have ht0 : t ≠ 0 := by
        rintro rfl
        norm_num at ht
      rw [mem_Ioi, sub_pos, ← hr, ← Real.rpow_natCast]
      exact Real.rpow_lt_rpow_of_exponent_gt (hpos t) (hν.norm_charFun_lt_one ht0)
        (by exact_mod_cast hκ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcomp.and (eventually_ne_zero h hν))
  filter_upwards [hK N] with u ⟨n, hn, hu⟩
  obtain ⟨hn1, han⟩ := hN n hn
  have := hn1 (u * a n) (by simpa [Real.dist_eq] using hu)
  rw [mem_Ioi, sub_pos, ← mul_assoc, mul_div_cancel_right₀ _ han, mul_div_cancel_right₀ _ han,
    ← Real.rpow_pow_comm (norm_nonneg _)] at this
  exact (lt_of_pow_lt_pow_left₀ n (by positivity) this).le

/-- The iterates of `eventually_norm_charFun_mul_le_rpow`:
`‖charFun μ (r ^ k u)‖ ≤ ‖charFun μ u‖ ^ (κ ^ k)` as long as `r ^ k u` is small. -/
private theorem exists_forall_norm_charFun_pow_mul_le_rpow (hν : IsStableLaw ν) {r κ : ℝ}
    (hr : ∀ t, ‖charFun ν t‖ ^ 2 = ‖charFun ν (r * t)‖)
    (hr1 : 1 < r) (hκ0 : 0 ≤ κ) (hκ : κ < 2) :
    ∃ δ > 0, ∀ (k : ℕ) (u : ℝ), |r ^ k * u| ≤ δ →
      ‖charFun μ (r ^ k * u)‖ ≤ ‖charFun μ u‖ ^ κ ^ k := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 (eventually_norm_charFun_mul_le_rpow h hν hr hκ))
  refine ⟨δ, hδ, fun k u hu ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  induction k with
  | zero => simp
  | succ k ih =>
    have hr0 : 0 < r := one_pos.trans hr1
    have hlt : |r ^ k * u| < |r ^ (k + 1) * u| := by
      rw [pow_succ', mul_assoc, abs_mul r, abs_of_pos hr0]
      exact lt_mul_of_one_lt_left (by positivity) hr1
    rw [pow_succ', mul_assoc]
    calc ‖charFun μ (r * (r ^ k * u))‖ ≤ ‖charFun μ (r ^ k * u)‖ ^ κ :=
          hball _ (by simpa using hlt.trans_le hu) (by simp [hu0, hr0.ne'])
      _ ≤ (‖charFun μ u‖ ^ κ ^ k) ^ κ := by gcongr; exact ih (hlt.le.trans hu)
      _ = ‖charFun μ u‖ ^ κ ^ (k + 1) := by rw [← Real.rpow_mul (norm_nonneg _), pow_succ]

/-- The bound for an exponent `ρ ≥ 0` with `r ^ ρ < 2`, where `r > 1` is a factor with
`‖charFun ν (r t)‖ = ‖charFun ν t‖ ^ 2`. -/
private theorem exists_norm_charFun_pow_le_exp_of_rpow_lt_two (hν : IsStableLaw ν) {r ρ : ℝ}
    (hr : ∀ t, ‖charFun ν t‖ ^ 2 = ‖charFun ν (r * t)‖) (hr1 : 1 < r) (hρ0 : 0 ≤ ρ)
    (hρ : r ^ ρ < 2) :
    ∃ δ > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * |a n| →
      ‖charFun μ (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ ρ)) := by
  have := hν.isProbabilityMeasure
  have hr0 : 0 < r := one_pos.trans hr1
  obtain ⟨δ, hδ, hiter⟩ :=
    exists_forall_norm_charFun_pow_mul_le_rpow h hν hr hr1 (by positivity) hρ
  -- On `1 ≤ |s| ≤ r`, `‖charFun μ (s / a n)‖ ^ n` is less than some `η < 1` for large `n`.
  obtain ⟨η₀, hη₀, hle⟩ :=
    ν.exists_lt_one_norm_charFun_le_of_not_isLatticeLaw hν.not_isLatticeLaw one_pos r
  obtain ⟨η, hη, hη1⟩ := exists_between hη₀
  have hη0 : 0 < η := ((norm_nonneg _).trans (hle 1 (by simp) (by simpa using hr1.le))).trans_lt hη
  have hbase := (isCompact_annulus (0 : ℝ) 1 r).eventually_forall_mem_of_tendsto_prod_nhds
    (f := fun n s ↦ ‖charFun μ (s / a n)‖ ^ n) isOpen_Iio (fun s _ ↦ h s)
    fun s hs ↦ (hle s (by simpa using hs.1) (by simpa using hs.2)).trans_lt hη
  refine ⟨δ, hδ, -Real.log η / r ^ ρ,
    div_pos (neg_pos.2 (Real.log_neg hη0 hη1)) (by positivity), ?_⟩
  filter_upwards [hbase, eventually_ne_zero h hν] with n hn han t ht1 htδ
  -- Write `t = r ^ k s` with `1 ≤ |s| ≤ r`.
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near ht1 hr1
  have hrk : 0 < r ^ k := pow_pos hr0 k
  have hs : t / r ^ k ∈ {s : ℝ | 1 ≤ dist s 0 ∧ dist s 0 ≤ r} := by
    rw [mem_ofPred_eq, Real.dist_0_eq_abs, abs_div, abs_of_pos hrk, one_le_div₀ hrk,
      div_le_iff₀ hrk, ← pow_succ']
    exact ⟨hk, hk'.le⟩
  have hφ : ‖charFun μ (t / a n)‖ ≤ ‖charFun μ (t / r ^ k / a n)‖ ^ (r ^ ρ) ^ k := by
    have hfreq : t / a n = r ^ k * (t / r ^ k / a n) := by field_simp
    rw [hfreq]
    refine hiter k _ ?_
    rwa [← hfreq, abs_div, div_le_iff₀ (abs_pos.2 han)]
  have hpow : |t| ^ ρ / r ^ ρ ≤ (r ^ ρ) ^ k := by
    rw [Real.rpow_pow_comm hr0.le, ← Real.div_rpow (abs_nonneg t) hr0.le]
    refine Real.rpow_le_rpow (by positivity) ?_ hρ0
    rw [div_le_iff₀ hr0, ← pow_succ]
    exact hk'.le
  calc ‖charFun μ (t / a n)‖ ^ n
      ≤ (‖charFun μ (t / r ^ k / a n)‖ ^ (r ^ ρ) ^ k) ^ n := by gcongr
    _ = (‖charFun μ (t / r ^ k / a n)‖ ^ n) ^ (r ^ ρ) ^ k := Real.rpow_pow_comm (norm_nonneg _) _ _
    _ ≤ η ^ (r ^ ρ) ^ k := by gcongr; exact (hn _ hs).le
    _ ≤ η ^ (|t| ^ ρ / r ^ ρ) := Real.rpow_le_rpow_of_exponent_ge hη0 hη1.le hpow
    _ = Real.exp (-(-Real.log η / r ^ ρ * |t| ^ ρ)) := by
        rw [Real.rpow_def_of_pos hη0]
        ring_nf

/-- The bound for a stable law `ν` with index `α`, for which `r = 2 ^ (1 / α)`. -/
private theorem exists_norm_charFun_pow_le_exp_of_tendsto {α θ T : ℝ}
    (hν : IsStableLawWithIndex α ν) (hθ : θ < 1) (hT : ∀ u ≠ 0, |u| ≤ T → ‖charFun μ u‖ < 1) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ T * |a n| →
      ‖charFun μ (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ (θ * α))) := by
  have := hν.isProbabilityMeasure
  obtain ⟨b, hb⟩ := hν.exists_iidSumLaw_eq_map two_pos
  rw [Nat.cast_ofNat] at hb
  have hr1 : (1 : ℝ) < 2 ^ α⁻¹ :=
    hν.isStableLaw.one_lt_of_iidSumLaw_eq_map one_lt_two (by positivity) hb
  have hα : 0 < α := by simpa using (Real.one_lt_rpow_iff_of_pos two_pos).1 hr1
  wlog hθ0 : 0 ≤ θ generalizing θ
  · -- For `θ < 0`, the case `θ = 0` is stronger, since `|t| ^ (θ α) ≤ 1`.
    obtain ⟨c, hc, hbound⟩ := this one_pos le_rfl
    refine ⟨c, hc, hbound.mono fun n hn t ht1 htT ↦ (hn t ht1 htT).trans ?_⟩
    have : |t| ^ (θ * α) ≤ |t| ^ (0 * α) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by nlinarith)
    gcongr
  obtain ⟨δ, hδ, c, hc, hbound⟩ := exists_norm_charFun_pow_le_exp_of_rpow_lt_two h hν.isStableLaw
    (norm_charFun_pow_of_iidSumLaw_eq_map hb) hr1 (ρ := θ * α) (by positivity) <| by
      rw [← Real.rpow_mul two_pos.le, mul_comm θ, inv_mul_cancel_left₀ hα.ne']
      exact Real.rpow_lt_self_of_one_lt one_lt_two hθ
  exact exists_norm_charFun_pow_le_exp_of_abs_le_mul hδ hc hbound hT

/-- There is `δ > 0` such that `‖charFun μ u‖ < 1` for `0 < |u| ≤ δ`. -/
private theorem exists_forall_norm_charFun_lt_one (hν : IsStableLaw ν) :
    ∃ δ > 0, ∀ u ≠ 0, |u| ≤ δ → ‖charFun μ u‖ < 1 := by
  have hμ : ¬ IsDegenerate μ := fun hμ ↦ (hν.norm_charFun_lt_one one_ne_zero).ne
    (tendsto_nhds_unique (tendsto_norm_charFun_div_pow h 1) (by simp [hμ.norm_charFun_eq_one]))
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_norm_charFun_lt_one hμ))
  exact ⟨δ, hδ, fun u hu0 hu ↦ hball (by simpa using hu) hu0⟩

/-- On `|t| ≤ T |a n|`, the powers `‖charFun μ (t / a n)‖ ^ n` have an integrable bound. -/
private theorem exists_integrable_norm_charFun_pow_le_of_tendsto (hν : IsStableLaw ν) {T : ℝ}
    (hT : ∀ u ≠ 0, |u| ≤ T → ‖charFun μ u‖ < 1) :
    ∃ G : ℝ → ℝ, Integrable G ∧ ∀ᶠ n in atTop, ∀ t, |t| ≤ T * |a n| →
      ‖charFun μ (t / a n)‖ ^ n ≤ G t := by
  obtain ⟨α, hα, hνα⟩ := hν.exists_index
  have hρ : 0 < 1 / 2 * α := mul_pos one_half_pos hα.1
  obtain ⟨c, hc, hbound⟩ := exists_norm_charFun_pow_le_exp_of_tendsto h hνα one_half_lt_one hT
  have hint : Integrable fun t : ℝ ↦ Real.exp (-c * |t| ^ (1 / 2 * α)) := by
    simpa using (integrable_abs_rpow_mul_exp_neg_mul_abs_rpow_iff (q := 0) hρ).2 ⟨by simp, hc⟩
  refine ⟨fun t ↦ Real.exp c * Real.exp (-c * |t| ^ (1 / 2 * α)), hint.const_mul _,
    hbound.mono fun n hn t htT ↦ ?_⟩
  beta_reduce
  rcases le_or_gt 1 |t| with ht1 | ht1
  · rw [neg_mul]
    exact (hn t ht1 htT).trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hc.le))
  · refine (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)).trans ?_
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith [Real.rpow_le_one (abs_nonneg t) ht1.le hρ.le]

end Modulus

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- If `(S n - b n) / a n` converges in distribution to `ν`, then
`‖φ(s / a n)‖ ^ n → ‖charFun ν t‖` as `n → ∞` and `s → t`. -/
private theorem tendsto_norm_charFun_pow_prod_nhds (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (t : ℝ) :
    Tendsto (fun x : ℕ × ℝ ↦ ‖charFun (P.map (X 0)) (x.2 / a x.1)‖ ^ x.1)
      (atTop ×ˢ 𝓝 t) (𝓝 ‖charFun ν t‖) := by
  have := (tendsto_charFun_apply_of_tendsto (hconv.tendsto.comp tendsto_fst)
    (tendsto_snd (f := atTop) (g := 𝓝 t))).norm
  simpa [hindep.norm_charFun_map_sum_range_sub_div hident] using this

/-- **The characteristic function at the scale of the norming constants.** Let `X 0, X 1, …` be
independent identically distributed real random variables with characteristic function `φ` and sums
`S n`, such that `(S n - b n) / a n` converges in distribution to a stable law with index `α`, and
let `T` be such that `‖φ(u)‖ < 1` for `0 < |u| ≤ T`. Then for every `θ < 1` there is `c > 0` such
that, for all large `n`, `‖φ(t / a n)‖ ^ n ≤ exp (-c |t| ^ (θ α))` whenever `1 ≤ |t| ≤ T |a n|`.
Every `T` is allowed if the law of `X 0` is not a lattice law, and every `T < 2 π / d` if it is a
law on the integers of maximal span `d`. Neither the signs of the norming constants `a n` nor the
centering constants `b n` matter. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_norm_charFun_pow_le_exp_of_norm_charFun_lt_one
    {α θ T : ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hθ : θ < 1)
    (hT : ∀ u ≠ 0, |u| ≤ T → ‖charFun (P.map (X 0)) u‖ < 1) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ T * |a n| →
      ‖charFun (P.map (X 0)) (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ (θ * α))) :=
  exists_norm_charFun_pow_le_exp_of_tendsto
    (tendsto_norm_charFun_pow_prod_nhds hindep hident hconv) hν hθ hT

/-- The bound of
`ProbabilityTheory.iIndepFun.exists_norm_charFun_pow_le_exp_of_norm_charFun_lt_one` on a small
window, with no condition on the characteristic function `φ` of `X 0`: if `(S n - b n) / a n`
converges in distribution to a stable law with index `α`, then for every `θ < 1` there are `δ > 0`
and `c > 0` such that, for all large `n`, `‖φ(t / a n)‖ ^ n ≤ exp (-c |t| ^ (θ α))` whenever
`1 ≤ |t| ≤ δ |a n|`. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_norm_charFun_pow_le_exp
    {α θ : ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hθ : θ < 1) :
    ∃ δ > 0, ∃ c > 0, ∀ᶠ n in atTop, ∀ t, 1 ≤ |t| → |t| ≤ δ * |a n| →
      ‖charFun (P.map (X 0)) (t / a n)‖ ^ n ≤ Real.exp (-(c * |t| ^ (θ * α))) := by
  obtain ⟨δ, hδ, hlt⟩ := exists_forall_norm_charFun_lt_one
    (tendsto_norm_charFun_pow_prod_nhds hindep hident hconv) hν.isStableLaw
  exact ⟨δ, hδ, hindep.exists_norm_charFun_pow_le_exp_of_norm_charFun_lt_one hident hν hconv hθ hlt⟩

/-- **An integrable bound on the growing window.** Let `X 0, X 1, …` be independent identically
distributed real random variables with characteristic function `φ` and sums `S n`, such that
`(S n - b n) / a n` converges in distribution to a stable law, and let `T` be such that
`‖φ(u)‖ < 1` for `0 < |u| ≤ T`. Then one integrable function `G` satisfies, for all large `n`,
`‖φ(t / a n)‖ ^ n ≤ G t` whenever `|t| ≤ T |a n|`. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_integrable_norm_charFun_pow_le {T : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLaw ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hT : ∀ u ≠ 0, |u| ≤ T → ‖charFun (P.map (X 0)) u‖ < 1) :
    ∃ G : ℝ → ℝ, Integrable G ∧ ∀ᶠ n in atTop, ∀ t, |t| ≤ T * |a n| →
      ‖charFun (P.map (X 0)) (t / a n)‖ ^ n ≤ G t :=
  exists_integrable_norm_charFun_pow_le_of_tendsto
    (tendsto_norm_charFun_pow_prod_nhds hindep hident hconv) hν hT

/-- **Convergence in `L¹` of the characteristic functions in a stable domain.** Let `X 0, X 1, …`
be independent identically distributed real random variables with characteristic function `φ` and
sums `S n`, such that `(S n - b n) / a n` converges in distribution to a stable law `ν`, and let
`T > 0` be such that `‖φ(u)‖ < 1` for `0 < |u| ≤ T`. Then the characteristic functions of
`(S n - b n) / a n`, cut off to `-T |a n| < t ≤ T |a n|`, converge in `L¹` to that of `ν`, which is
integrable by `TauCeti.IsStableLaw.integrable_charFun`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_integral_norm_indicator_charFun_sub {T : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLaw ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hT0 : 0 < T) (hT : ∀ u ≠ 0, |u| ≤ T → ‖charFun (P.map (X 0)) u‖ < 1) :
    Tendsto (fun n ↦ ∫ t, ‖(Ioc (-(T * |a n|)) (T * |a n|)).indicator
      (charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n)) t - charFun ν t‖)
      atTop (𝓝 0) := by
  obtain ⟨G, hG, hbound⟩ := hindep.exists_integrable_norm_charFun_pow_le hident hν hconv hT
  -- `G` dominates on the whole window, so nothing is left to bound outside the central window.
  refine (tendsto_abs_atTop (tendsto_norm_charFun_pow_prod_nhds hindep hident hconv)
    hν).tendsto_integral_norm_indicator_Ioc_sub (e := 0) (.of_forall fun t ↦ ?_) hG
    (hbound.mono fun n hn t ht ↦ ?_) hT0 (.of_forall fun n t h₁ h₂ ↦ absurd h₂ h₁.not_ge)
    (by simp)
  · simpa using hconv.tendsto_charFun t
  · rw [hindep.norm_charFun_map_sum_range_sub_div hident]
    exact hn t ht

end RandomVariables

end TauCeti
