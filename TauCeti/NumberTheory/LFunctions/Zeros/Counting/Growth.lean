/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Local
import TauCeti.NumberTheory.LFunctions.Zeros.Divisor

/-!
# Growth of the zero counting function

For an analytic L-function record `d` with analytic conductor `𝔮 = d.analyticConductorAt`, this
file bounds the number of zeros of the completed function in the closed critical strip: there are
at most `B log 𝔮(iT)` of them with height in `(T, T + 1]`, and the counting function
`N = d.zeroCountingFunction` satisfies `N(T) ≤ B T log 𝔮(iT)` for `T ≥ 1`. The constant `B` is
independent of the record within a family, fixed as for the local count
`exists_zeroCount_entireCompletion_closedBall_le_mul_log`: by the degree, a bound on the gamma
shifts with a margin, the polar polynomial, a lower bound `κ` for `‖d.continuedL‖` on
`Re s = 2` and a bound for `∑ ‖a(k)‖ k ^ (-3)`.

The rectangle `[0, 1] × (x - 1/2, x + 1/2]` lies in `closedBall (1/2 + ix) 1`, where the local
count applies, and `𝔮(ix)` is at most a constant times `𝔮(iT)` when `|x| ≤ |T| + 1`. Summing the
windows of height one from `0` to `⌈T⌉` gives the bound for `N(T)`.

## References

* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Theorem 9.2.
* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), §5.3, Proposition 5.7.
-/

public section

open Complex Metric Set Polynomial

namespace TauCeti.LFunctions.AnalyticLFunctionData

/-- A window of height one centred at `x` with `|x| ≤ |T| + 1` holds at most `B log 𝔮(iT)` zeros,
uniformly over the records of a family. -/
private theorem exists_zeroCount_window_le_mul_log {ε : ℝ} (hε : 0 < ε) (n : ℕ) (M : ℝ)
    (P : ℂ[X]) {κ : ℝ} (hκ : 0 < κ) (S₀ : ℝ) :
    ∃ B > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 1 / 2 + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 1 / 2 + ν.re) →
      d.HasDirichletAgreement → d.HasMeromorphicContinuation → d.HasFunctionalEquation →
      d.IsFiniteOrder → d.polarPolynomial = P →
      (∑' k, ‖LSeries.term d.coeff 3 k‖) ≤ S₀ →
      ∀ x T : ℝ, |x| ≤ |T| + 1 → κ ≤ ‖d.continuedL (2 + x * I)‖ →
        (zeroCount d.completed univ (Icc 0 1 ×ℂ Ioc (x - 1 / 2) (x + 1 / 2)) : ℝ) ≤
          B * Real.log (d.analyticConductorAt (T * I)) := by
  obtain ⟨B, hB, hloc⟩ := exists_zeroCount_entireCompletion_closedBall_le_mul_log hε n M P hκ S₀
  set C : ℝ := ((1 + 1 / 3) * (0 + max M 0 + 2) * (max M 0 + 2)) ^ n
  have hC1 : 1 ≤ C := one_le_pow₀ (by nlinarith [le_max_right M 0])
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨B * (1 + Real.log C / Real.log 3), by positivity,
    fun d hd hR hC hD hm hfe hfin hdP hS x T hx hκL ↦ ?_⟩
  -- The window lies in the disc of the local count about `1/2 + ix`.
  have hsub : Icc (0 : ℝ) 1 ×ℂ Ioc (x - 1 / 2) (x + 1 / 2) ⊆ closedBall (1 / 2 + x * I) 1 := by
    rintro z ⟨⟨h0, h1⟩, h2, h3⟩
    rw [mem_closedBall_iff_norm]
    have hre : |(z - (1 / 2 + x * I)).re| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> norm_num <;> linarith
    have him : |(z - (1 / 2 + x * I)).im| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> norm_num <;> linarith
    linarith [norm_le_abs_re_add_abs_im (z - (1 / 2 + x * I))]
  have hcount : zeroCount d.completed univ (Icc 0 1 ×ℂ Ioc (x - 1 / 2) (x + 1 / 2)) ≤
      zeroCount d.entireCompletion univ (closedBall (1 / 2 + x * I) 1) := by
    rw [hm.zeroCount_entireCompletion]
    exact zeroCount_mono hsub (zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support isBounded_closedBall (subset_univ _)))
  -- Move the analytic conductor from height `x` to height `T`.
  have hq : Real.log (d.analyticConductorAt (x * I)) ≤
      (1 + Real.log C / Real.log 3) * Real.log (d.analyticConductorAt (T * I)) := by
    have hle : d.analyticConductorAt (x * I) ≤ C * d.analyticConductorAt (T * I) := by
      simpa only [hd] using d.analyticConductorAt_le_pow_mul_analyticConductorAt_mul_I
        (B := 0) (le_max_right M 0) zero_le_one
        (fun μ hμ ↦ (hR μ hμ).1.trans (le_max_left _ _))
        (fun ν hν ↦ (hC ν hν).1.trans (le_max_left _ _)) (s := x * I) (by simp) (by simpa using hx)
    have h3 : Real.log 3 ≤ Real.log (d.analyticConductorAt (T * I)) :=
      Real.log_le_log (by norm_num) (d.three_le_analyticConductorAt hD.degree_pos.ne' _)
    have hCq : Real.log C ≤
        Real.log C / Real.log 3 * Real.log (d.analyticConductorAt (T * I)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog3]
      exact mul_le_mul_of_nonneg_left h3 hlogC
    refine (Real.log_le_log (d.analyticConductorAt_pos _) hle).trans ?_
    rw [Real.log_mul (by positivity) (d.analyticConductorAt_pos _).ne']
    linarith
  calc (zeroCount d.completed univ (Icc 0 1 ×ℂ Ioc (x - 1 / 2) (x + 1 / 2)) : ℝ)
      ≤ zeroCount d.entireCompletion univ (closedBall (1 / 2 + x * I) 1) := mod_cast hcount
    _ ≤ B * Real.log (d.analyticConductorAt (x * I)) :=
        hloc d hd hR hC hD hm hfe hfin hdP hS x hκL
    _ ≤ B * (1 + Real.log C / Real.log 3) * Real.log (d.analyticConductorAt (T * I)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hq hB.le

/-- **Zeros in a unit window, uniformly in the conductor.** Fix a degree `n`, a bound `M` for the
gamma shifts with a margin `ε > 0` (`ε ≤ 1/2 + Re μ`), a polynomial `P`, a lower bound `κ > 0`
and a bound `S₀`. There is `B > 0` such that every record `d` with these data, Dirichlet
agreement, meromorphic continuation with exact poles, a functional equation, finite order, polar
polynomial `P` and `∑ ‖a(k)‖ k ^ (-3) ≤ S₀` has at most `B log 𝔮(iT)` zeros of its completed
function in the critical strip with height in `(T, T + 1]`, counted with multiplicity, at every
real height `T` with `κ ≤ ‖d.continuedL (2 + i(T + 1/2))‖`. For `T ≥ 0` this count is
`N(T + 1) - N(T)` by `zeroCountingFunction_eq_add`. -/
theorem exists_zeroCount_completed_reProdIm_Ioc_le_mul_log {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    (M : ℝ) (P : ℂ[X]) {κ : ℝ} (hκ : 0 < κ) (S₀ : ℝ) :
    ∃ B > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 1 / 2 + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 1 / 2 + ν.re) →
      d.HasDirichletAgreement → d.HasMeromorphicContinuation → d.HasFunctionalEquation →
      d.IsFiniteOrder → d.polarPolynomial = P →
      (∑' k, ‖LSeries.term d.coeff 3 k‖) ≤ S₀ →
      ∀ T : ℝ, κ ≤ ‖d.continuedL (2 + (T + 1 / 2 : ℝ) * I)‖ →
        (zeroCount d.completed univ (Icc 0 1 ×ℂ Ioc T (T + 1)) : ℝ) ≤
          B * Real.log (d.analyticConductorAt (T * I)) := by
  obtain ⟨B, hB, hwin⟩ := exists_zeroCount_window_le_mul_log hε n M P hκ S₀
  refine ⟨B, hB, fun d hd hR hC hD hm hfe hfin hdP hS T hκL ↦ ?_⟩
  have hx : |T + 1 / 2| ≤ |T| + 1 :=
    (abs_add_le _ _).trans (by norm_num [abs_of_pos])
  have h := hwin d hd hR hC hD hm hfe hfin hdP hS _ T hx hκL
  rwa [add_sub_cancel_right, show T + 1 / 2 + 1 / 2 = T + 1 by ring] at h

/-- **The growth of the zero counting function, uniformly in the conductor.** For a family as in
`exists_zeroCount_completed_reProdIm_Ioc_le_mul_log` there is `B > 0` with
`N(T) ≤ B T log 𝔮(iT)` at every height `T ≥ 1` with `κ ≤ ‖d.continuedL (2 + i(k + 1/2))‖` for
the natural numbers `k < T`. -/
theorem exists_zeroCountingFunction_le_mul_mul_log {ε : ℝ} (hε : 0 < ε) (n : ℕ) (M : ℝ)
    (P : ℂ[X]) {κ : ℝ} (hκ : 0 < κ) (S₀ : ℝ) :
    ∃ B > 0, ∀ d : AnalyticLFunctionData, d.degree = n →
      (∀ μ ∈ d.gammaR, ‖μ‖ ≤ M ∧ ε ≤ 1 / 2 + μ.re) →
      (∀ ν ∈ d.gammaC, ‖ν‖ ≤ M ∧ ε ≤ 1 / 2 + ν.re) →
      d.HasDirichletAgreement → d.HasMeromorphicContinuation → d.HasFunctionalEquation →
      d.IsFiniteOrder → d.polarPolynomial = P →
      (∑' k, ‖LSeries.term d.coeff 3 k‖) ≤ S₀ →
      ∀ T : ℝ, 1 ≤ T →
      (∀ k : ℕ, (k : ℝ) < T → κ ≤ ‖d.continuedL (2 + (k + 1 / 2 : ℝ) * I)‖) →
        (d.zeroCountingFunction T : ℝ) ≤ B * T * Real.log (d.analyticConductorAt (T * I)) := by
  obtain ⟨B, hB, hwin⟩ := exists_zeroCount_window_le_mul_log hε n M P hκ S₀
  refine ⟨2 * B, by positivity, fun d hd hR hC hD hm hfe hfin hdP hS T hT hκL ↦ ?_⟩
  set L := Real.log (d.analyticConductorAt (T * I))
  have hBL : 0 ≤ B * L := mul_nonneg hB.le (Real.log_nonneg (d.one_le_analyticConductorAt _))
  -- Add up the windows `(k, k + 1]` below `⌈T⌉`.
  have hsum : ∀ m : ℕ, m ≤ ⌈T⌉₊ → (d.zeroCountingFunction m : ℝ) ≤ m * (B * L) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      intro hk
      have hkT : (k : ℝ) < T := Nat.lt_ceil.1 (Nat.lt_of_succ_le hk)
      have hx : |(k : ℝ) + 1 / 2| ≤ |T| + 1 := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (zero_le_one.trans hT)]
        linarith
      have h := hwin d hd hR hC hD hm hfe hfin hdP hS _ T hx (hκL k hkT)
      rw [add_sub_cancel_right, add_assoc, add_halves] at h
      rw [Nat.cast_succ, d.zeroCountingFunction_eq_add k.cast_nonneg
        (le_add_of_nonneg_right zero_le_one), Nat.cast_add]
      linarith [ih (Nat.le_of_succ_le hk)]
  have hceil : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hT)]
  calc (d.zeroCountingFunction T : ℝ)
      ≤ d.zeroCountingFunction ⌈T⌉₊ :=
        mod_cast d.monotone_zeroCountingFunction (Nat.le_ceil T)
    _ ≤ ⌈T⌉₊ * (B * L) := hsum _ le_rfl
    _ ≤ 2 * T * (B * L) := mul_le_mul_of_nonneg_right hceil hBL
    _ = 2 * B * T * L := by ring

end TauCeti.LFunctions.AnalyticLFunctionData
