/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.Real
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Real power series with nonnegative coefficients

For a real power series `∑ cₙ xⁿ` with nonnegative coefficients, this file proves elementary
facts about its sum at the points of the nonnegative real axis where it converges: it is
monotone, it is at least `c₀`, and it lies above its tangent lines. It also shows that a power
series converging at `r₁` whose sum at some `|ρ| < r₁` is below a bound stays below that bound
slightly beyond `ρ`.

## Main results

* `TauCeti.tsum_mul_pow_le_tsum_mul_pow_of_nonneg`: the sum is monotone on the part of `[0, ∞)`
  where the series converges.
* `TauCeti.le_tsum_mul_pow_of_nonneg`: the sum is at least `c₀` at every point of `[0, ∞)` where
  the series converges.
* `TauCeti.tangent_le_mul_tsum_mul_pow_of_nonneg`: if `∑ n cₙ τⁿ` converges at a point `τ > 0`,
  the tangent line at `τ` lies below the sum at every point of `[0, ∞)` where the series
  converges.
* `TauCeti.exists_gt_tsum_mul_pow_lt_of_summable`: a bound on the sum at `ρ` persists slightly
  beyond `ρ`.
-/

public section

namespace TauCeti

variable {c : ℕ → ℝ}

/-- **Monotonicity.** If a real power series with nonnegative coefficients converges at `y`,
then its sum at any `x ∈ [0, y]` is at most its sum at `y`. -/
theorem tsum_mul_pow_le_tsum_mul_pow_of_nonneg (hc : ∀ n, 0 ≤ c n) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : Summable fun n ↦ c n * y ^ n) :
    ∑' n, c n * x ^ n ≤ ∑' n, c n * y ^ n := by
  have hle : ∀ n, c n * x ^ n ≤ c n * y ^ n := fun n ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy n) (hc n)
  exact (hy.of_nonneg_of_le (fun n ↦ mul_nonneg (hc n) (pow_nonneg hx n)) hle).tsum_le_tsum hle hy

/-- A real power series with nonnegative coefficients that converges at `x ≥ 0` has sum at least
its constant coefficient there. -/
theorem le_tsum_mul_pow_of_nonneg (hc : ∀ n, 0 ≤ c n) {x : ℝ} (hx : 0 ≤ x)
    (hs : Summable fun n ↦ c n * x ^ n) : c 0 ≤ ∑' n, c n * x ^ n := by
  simpa using hs.le_tsum 0 fun n _ ↦ mul_nonneg (hc n) (pow_nonneg hx n)

/-- **The tangent line.** Let `φ(u) = ∑ cₙ uⁿ` have nonnegative coefficients, and let `τ > 0`.
If the series of `τ φ′(τ) = ∑ n cₙ τⁿ` and of `φ(u)` at some `u ≥ 0` converge, then
`τ φ(τ) + τ φ′(τ) (u - τ) ≤ τ φ(u)`, i.e. the tangent line of the convex function `φ` at `τ`
lies below `φ` at `u`. -/
theorem tangent_le_mul_tsum_mul_pow_of_nonneg (hc : ∀ n, 0 ≤ c n) {τ u : ℝ} (hτ : 0 < τ)
    (hu : 0 ≤ u) (hψτ : Summable fun n : ℕ ↦ (n : ℝ) * c n * τ ^ n)
    (hφu : Summable fun n ↦ c n * u ^ n) :
    τ * ∑' n, c n * τ ^ n + (∑' n : ℕ, (n : ℝ) * c n * τ ^ n) * (u - τ) ≤
      τ * ∑' n, c n * u ^ n := by
  -- the series of `φ(τ)` is dominated by that of `τ φ′(τ)` from the index `1` on
  have hφτ : Summable fun n ↦ c n * τ ^ n := by
    refine (summable_nat_add_iff 1).1 ((hψτ.comp_injective (add_left_injective 1)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (hc _) (pow_nonneg hτ.le _)) fun n ↦ ?_)
    rw [Function.comp_apply, mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg (hc _) (pow_nonneg hτ.le _))
      (by exact_mod_cast Nat.le_add_left 1 n)
  -- termwise, `τ uⁿ ≥ τⁿ⁺¹ + n τⁿ (u - τ)`, which is Bernoulli's inequality for `u / τ`
  have hterm : ∀ n : ℕ, c n * τ ^ n * τ + (n : ℝ) * c n * τ ^ n * (u - τ) ≤ τ * (c n * u ^ n) := by
    intro n
    have hB := one_add_mul_le_pow (a := u / τ - 1) (by linarith [div_nonneg hu hτ.le]) n
    rw [add_sub_cancel, div_pow] at hB
    have hτn : 0 < τ ^ n := pow_pos hτ n
    have key : τ ^ n * τ + (n : ℝ) * τ ^ n * (u - τ) ≤ τ * u ^ n := by
      have h := mul_le_mul_of_nonneg_left hB (mul_pos hτn hτ).le
      have h₁ : τ ^ n * τ * (1 + n * (u / τ - 1)) = τ ^ n * τ + (n : ℝ) * τ ^ n * (u - τ) := by
        field_simp
      have h₂ : τ ^ n * τ * (u ^ n / τ ^ n) = τ * u ^ n := by
        field_simp
      linarith
    nlinarith [hc n]
  have h := (((hφτ.mul_right τ).add (hψτ.mul_right (u - τ)))).tsum_le_tsum hterm
    (hφu.mul_left τ)
  rw [(hφτ.mul_right τ).tsum_add (hψτ.mul_right (u - τ)), tsum_mul_right, tsum_mul_right,
    tsum_mul_left] at h
  linarith

/-- If `∑ aₙ xⁿ` converges at `r₁` and its sum at some `ρ` with `|ρ| < r₁` is below `B`, then it
converges at some `r' > ρ` with sum below `B`, by continuity of the sum at `ρ`. -/
theorem exists_gt_tsum_mul_pow_lt_of_summable {a : ℕ → ℝ} {ρ r₁ B : ℝ} (hρr₁ : |ρ| < r₁)
    (hs₁ : Summable fun n ↦ a n * r₁ ^ n) (hρB : ∑' n, a n * ρ ^ n < B) :
    ∃ r', ρ < r' ∧ Summable (fun n ↦ a n * r' ^ n) ∧ ∑' n, a n * r' ^ n < B := by
  have hr₁0 : 0 < r₁ := (abs_nonneg ρ).trans_lt hρr₁
  have hrad : ENNReal.ofReal r₁ ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    rw [← Real.eNorm_of_nonneg hr₁0.le]
    exact FormalMultilinearSeries.le_radius_ofScalars_of_summable_at hs₁
  have hmem : ∀ x : ℝ, |x| < r₁ → x ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal r₁) := fun x hx ↦ by
    rwa [mem_eball_zero_iff, eNorm_lt_ofReal_iff, Real.norm_eq_abs]
  have hcont : ContinuousAt (fun x : ℝ ↦ ∑' n, a n * x ^ n) ρ :=
    (hasFPowerSeriesOnBall_tsum_mul_pow a (ENNReal.ofReal_pos.2 hr₁0) hrad).continuousOn
      |>.continuousAt (Metric.isOpen_eball.mem_nhds (hmem ρ hρr₁))
  have hρr₁' : ρ < r₁ := (le_abs_self ρ).trans_lt hρr₁
  obtain ⟨u, hρu, hu⟩ := exists_Ico_subset_of_mem_nhds
    ((eventually_lt_nhds hρr₁').and (hcont.eventually (gt_mem_nhds hρB))) ⟨r₁, hρr₁'⟩
  obtain ⟨hr'₁, hr'B⟩ : (ρ + u) / 2 < r₁ ∧ ∑' n, a n * ((ρ + u) / 2) ^ n < B :=
    hu ⟨by linarith, by linarith⟩
  refine ⟨(ρ + u) / 2, by linarith, ?_, hr'B⟩
  have hr' : |(ρ + u) / 2| < r₁ := abs_lt.2 ⟨by linarith [neg_abs_le ρ], hr'₁⟩
  exact (FormalMultilinearSeries.summable_norm_mul_pow_of_lt_radius a
    ((mem_eball_zero_iff.1 (hmem _ hr')).trans_le hrad)).of_norm

end TauCeti
