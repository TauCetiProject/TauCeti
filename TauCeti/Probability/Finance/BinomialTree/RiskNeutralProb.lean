/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecificLimits.DivNatCast

/-!
# The risk-neutral probability of the refined Cox-Ross-Rubinstein tree

Fix an interest rate `r`, a volatility `σ`, a horizon `T` and a number `N` of periods. The
Cox-Ross-Rubinstein tree with `N` periods over `[0, T]` has the gross moves
`u = exp (σ √(T / N))` and `d = 1 / u` of the stock and the bank factor `exp (r T / N)` per
period. Its discounted returns are `a = d / exp (r T / N) - 1` and `b = u / exp (r T / N) - 1`,
and the risk-neutral weight `q = -a / (b - a)` is an algebraic weight. When `b ≠ a` and
`0 ≤ q ≤ 1`, `q` is an up-probability.

This file proves the expansion of `q` in powers of `h = √(T / N)`:
`q = 1/2 + c₁ h + c₃ h³ + o(h³)` with `c₁ = (r - σ² / 2) / (2 σ)` and
`c₃ = (12 r² - 4 r σ² + σ⁴) / (48 σ)`. There is no term in `h²`. The consequences are the limits
of `N x (2 q - 1)` and of `N x² · 4 q (1 - q)` as `N → ∞`, with `x = σ h`. For `0 ≤ q ≤ 1` these
two expressions are the mean and the variance of the log-return `log (S_N / S_0)` of the tree
under the product measure with up-probability `q`; this file does not define that measure.

## Main definitions

* `TauCeti.Finance.crrDownReturn r σ T N`: the discounted return `a` of a down move.
* `TauCeti.Finance.crrUpReturn r σ T N`: the discounted return `b` of an up move.
* `TauCeti.Finance.crrRiskNeutralProb r σ T N`: the risk-neutral weight `q = -a / (b - a)`, an
  up-probability when `b ≠ a` and `0 ≤ q ≤ 1`.

## Main statements

* `TauCeti.Finance.crrRiskNeutralProb_eq`: `q = (exp (r T / N) - exp (-x)) / (exp x - exp (-x))`.
* `TauCeti.Finance.crrRiskNeutralProb_mul_one_add_add_one_sub_mul`:
  `q (1 + b) + (1 - q) (1 + a) = 1` when `b ≠ a`.
* `TauCeti.Finance.tendsto_crrRiskNeutralProb_one`: for `σ ≠ 0`, the expansion to third order of
  the probability of the tree with one period of length `t`, as `t → 0+`.
* `TauCeti.Finance.tendsto_crrRiskNeutralProb`: for `σ ≠ 0` and `0 < T`,
  `N √N (q_N - 1/2 - c₁ √(T / N)) → c₃ T √T` as `N → ∞`.
* `TauCeti.Finance.tendsto_mul_two_mul_crrRiskNeutralProb_sub_one` and
  `TauCeti.Finance.tendsto_mul_sq_mul_four_mul_crrRiskNeutralProb_mul_one_sub`:
  `N x_N (2 q_N - 1) → (r - σ² / 2) T` and `N x_N² · 4 q_N (1 - q_N) → σ² T`.

## References

* J. C. Cox, S. A. Ross and M. Rubinstein, Option pricing: a simplified approach, *Journal of
  Financial Economics* 7 (1979), no. 3, 229-263.
* N. H. Bingham, *M345F22 Mathematical Finance*, lecture notes, Imperial College London, 2016,
  author's page: Lecture 17 (14 November 2016),
  https://www.ma.imperial.ac.uk/~bin06/M3A22/2016/m3a22l17.pdf: the expansion to first order
  for a related refinement.
-/

public section

open Filter Topology Asymptotics

namespace TauCeti.Finance

/-- The discounted return `exp (-σ √(T / N) - r T / N) - 1` of a down move in the
Cox-Ross-Rubinstein tree with `N` periods over `[0, T]`. -/
noncomputable def crrDownReturn (r σ T : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-(σ * Real.sqrt (T / N)) - r * T / N) - 1

/-- The discounted return `exp (σ √(T / N) - r T / N) - 1` of an up move in the
Cox-Ross-Rubinstein tree with `N` periods over `[0, T]`. -/
noncomputable def crrUpReturn (r σ T : ℝ) (N : ℕ) : ℝ :=
  Real.exp (σ * Real.sqrt (T / N) - r * T / N) - 1

/-- The risk-neutral weight `q = -a / (b - a)` of the Cox-Ross-Rubinstein tree with `N`
periods over `[0, T]`, with `a` and `b` the discounted returns of a down move and of an up
move. When `b = a` (for example for `σ = 0`), the value is `0`.

The weight `q` is an algebraic weight. It is an up-probability only when `b ≠ a` and
`0 ≤ q ≤ 1`. -/
noncomputable def crrRiskNeutralProb (r σ T : ℝ) (N : ℕ) : ℝ :=
  -crrDownReturn r σ T N / (crrUpReturn r σ T N - crrDownReturn r σ T N)

/-- Unfolds `crrDownReturn`. -/
theorem crrDownReturn_def (r σ T : ℝ) (N : ℕ) :
    crrDownReturn r σ T N = Real.exp (-(σ * Real.sqrt (T / N)) - r * T / N) - 1 := (rfl)

/-- Unfolds `crrUpReturn`. -/
theorem crrUpReturn_def (r σ T : ℝ) (N : ℕ) :
    crrUpReturn r σ T N = Real.exp (σ * Real.sqrt (T / N) - r * T / N) - 1 := (rfl)

/-- Unfolds `crrRiskNeutralProb`. -/
theorem crrRiskNeutralProb_def (r σ T : ℝ) (N : ℕ) :
    crrRiskNeutralProb r σ T N =
      -crrDownReturn r σ T N / (crrUpReturn r σ T N - crrDownReturn r σ T N) := (rfl)

/-- The down return of the tree with no periods is `0`. -/
@[simp]
theorem crrDownReturn_zero (r σ T : ℝ) : crrDownReturn r σ T 0 = 0 := by
  simp [crrDownReturn_def]

/-- The up return of the tree with no periods is `0`. -/
@[simp]
theorem crrUpReturn_zero (r σ T : ℝ) : crrUpReturn r σ T 0 = 0 := by
  simp [crrUpReturn_def]

/-- The risk-neutral probability of the tree with no periods is `0`, a junk value. -/
@[simp]
theorem crrRiskNeutralProb_zero (r σ T : ℝ) : crrRiskNeutralProb r σ T 0 = 0 := by
  simp [crrRiskNeutralProb_def]

variable {r σ T : ℝ} {N : ℕ}

/-- The down return is smaller than the up return exactly when `σ √(T / N)` is positive. -/
theorem crrDownReturn_lt_crrUpReturn_iff :
    crrDownReturn r σ T N < crrUpReturn r σ T N ↔ 0 < σ * Real.sqrt (T / N) := by
  rw [crrDownReturn_def, crrUpReturn_def, sub_lt_sub_iff_right, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- The risk-neutral weight is `(B - d) / (u - d)` with `u = exp x`, `d = exp (-x)`,
`x = σ √(T / N)` and the bank factor `B = exp (r T / N)`. -/
theorem crrRiskNeutralProb_eq (r σ T : ℝ) (N : ℕ) :
    crrRiskNeutralProb r σ T N =
      (Real.exp (r * T / N) - Real.exp (-(σ * Real.sqrt (T / N)))) /
        (Real.exp (σ * Real.sqrt (T / N)) - Real.exp (-(σ * Real.sqrt (T / N)))) := by
  rw [crrRiskNeutralProb_def, crrDownReturn_def, crrUpReturn_def]
  set x := σ * Real.sqrt (T / N)
  set c := r * T / N
  have hd : Real.exp (-x - c) = Real.exp (-c) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hu : Real.exp (x - c) = Real.exp (-c) * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hc : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hnum : -(Real.exp (-x - c) - 1) = Real.exp (-c) * (Real.exp c - Real.exp (-x)) := by
    rw [hd]; linear_combination -hc
  have hden : Real.exp (x - c) - 1 - (Real.exp (-x - c) - 1) =
      Real.exp (-c) * (Real.exp x - Real.exp (-x)) := by
    rw [hd, hu]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- For `b ≠ a`, the weighted sum `q (1 + b) + (1 - q) (1 + a)` of the discounted gross returns
with the risk-neutral weight `q` is `1`. When also `0 ≤ q ≤ 1`, this sum is the mean of the
discounted gross return under the up-probability `q`. -/
theorem crrRiskNeutralProb_mul_one_add_add_one_sub_mul
    (h : crrUpReturn r σ T N ≠ crrDownReturn r σ T N) :
    crrRiskNeutralProb r σ T N * (1 + crrUpReturn r σ T N) +
      (1 - crrRiskNeutralProb r σ T N) * (1 + crrDownReturn r σ T N) = 1 := by
  have hne : crrUpReturn r σ T N - crrDownReturn r σ T N ≠ 0 := sub_ne_zero.2 h
  rw [crrRiskNeutralProb_def]
  field_simp
  ring

/-- The risk-neutral weight of the tree with `N` periods over `[0, T]` is that of the tree
with one period over `[0, T / N]`. -/
theorem crrRiskNeutralProb_eq_div_one (r σ T : ℝ) (N : ℕ) :
    crrRiskNeutralProb r σ T N = crrRiskNeutralProb r σ (T / N) 1 := by
  simp only [crrRiskNeutralProb_eq, Nat.cast_one, div_one, mul_div_assoc]

/-- The numerator `exp (r h²) - cosh (σ h) - c h (exp (σ h) - exp (-σ h))` of
`q - 1/2 - c h` is `(12 r² - 4 r σ² + σ⁴) h⁴ / 24` up to `O(h⁶)` at `0`, when `2 c σ = r - σ²/2`. -/
private lemma crrNumerator_sub_isBigO {c : ℝ} (hc : 2 * c * σ = r - σ ^ 2 / 2) :
    (fun h : ℝ => Real.exp (r * h ^ 2) - (Real.exp (σ * h) + Real.exp (-(σ * h))) / 2 -
        c * h * (Real.exp (σ * h) - Real.exp (-(σ * h))) -
        (12 * r ^ 2 - 4 * r * σ ^ 2 + σ ^ 4) / 24 * h ^ 4) =O[𝓝 0] (· ^ 6) := by
  have exp_comp_sub_sum_isBigO {g : ℝ → ℝ} {n m : ℕ} (k : ℝ) (hg : Tendsto g (𝓝 0) (𝓝 0))
      (hk : ∀ h, g h ^ n = k * h ^ m) :
      (fun h => Real.exp (g h) - ∑ i ∈ Finset.range n, g h ^ i / i.factorial) =O[𝓝 0]
        (· ^ m) :=
    ((Real.exp_sub_sum_range_isBigO_pow n).comp_tendsto hg).trans
      (((isBigO_refl (· ^ m) (𝓝 (0 : ℝ))).const_mul_left k).congr_left fun h => (hk h).symm)
  have e1 := exp_comp_sub_sum_isBigO (g := fun h => r * h ^ 2) (n := 3) (m := 6) (r ^ 3)
    ((by fun_prop : Continuous _).tendsto' 0 0 (by simp)) fun h => by ring
  have e2 := exp_comp_sub_sum_isBigO (g := fun h => σ * h) (n := 6) (m := 6) (σ ^ 6)
    ((by fun_prop : Continuous _).tendsto' 0 0 (by simp)) fun h => by ring
  have e3 := exp_comp_sub_sum_isBigO (g := fun h => -(σ * h)) (n := 6) (m := 6) (σ ^ 6)
    ((by fun_prop : Continuous _).tendsto' 0 0 (by simp)) fun h => by ring
  have e4 := exp_comp_sub_sum_isBigO (g := fun h => σ * h) (n := 5) (m := 5) (σ ^ 5)
    ((by fun_prop : Continuous _).tendsto' 0 0 (by simp)) fun h => by ring
  have e5 := exp_comp_sub_sum_isBigO (g := fun h => -(σ * h)) (n := 5) (m := 5) (-σ ^ 5)
    ((by fun_prop : Continuous _).tendsto' 0 0 (by simp)) fun h => by ring
  have e6 := (((isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul (e4.sub e5)).const_mul_left c).congr_right
    (g₂ := (· ^ 6)) fun h => by ring
  refine ((e1.sub ((e2.add e3).const_mul_left (1 / 2))).sub e6).congr_left fun h => ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_zero]
  linear_combination (h ^ 2 + σ ^ 2 * h ^ 4 / 6) * hc

/-- The expansion to third order of `q (h) = (exp (r h²) - exp (-σ h)) / (exp (σ h) - exp (-σ h))`
at `h = 0`. -/
private lemma tendsto_crrExpansion (hσ : σ ≠ 0) :
    Tendsto (fun h : ℝ => ((Real.exp (r * h ^ 2) - Real.exp (-(σ * h))) /
        (Real.exp (σ * h) - Real.exp (-(σ * h))) - 1 / 2 - (r - σ ^ 2 / 2) / (2 * σ) * h) / h ^ 3)
      (𝓝[≠] 0) (𝓝 ((12 * r ^ 2 - 4 * r * σ ^ 2 + σ ^ 4) / (48 * σ))) := by
  set c := (r - σ ^ 2 / 2) / (2 * σ) with hc_def
  have hc : 2 * c * σ = r - σ ^ 2 / 2 := by rw [hc_def]; field_simp
  have hnum := ((((crrNumerator_sub_isBigO hc).trans_isLittleO
    (isLittleO_pow_pow (by norm_num : 4 < 6))).tendsto_div_nhds_zero.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))).add_const ((12 * r ^ 2 - 4 * r * σ ^ 2 + σ ^ 4) / 24))
  rw [zero_add] at hnum
  have hD : HasDerivAt (fun h : ℝ => Real.exp (σ * h) - Real.exp (-(σ * h))) (2 * σ) 0 :=
    ((((hasDerivAt_id' 0).const_mul σ).exp).sub (((hasDerivAt_id' 0).const_mul σ).neg.exp))
      |>.congr_deriv (by simp only [Pi.neg_apply, mul_zero, neg_zero, Real.exp_zero]; ring)
  have hD' : Tendsto (fun h : ℝ => (Real.exp (σ * h) - Real.exp (-(σ * h))) / h) (𝓝[≠] 0)
      (𝓝 (2 * σ)) := by
    simpa [div_eq_inv_mul] using hD.tendsto_slope_zero
  have hlim := hnum.div hD' (mul_ne_zero two_ne_zero hσ)
  rw [show (12 * r ^ 2 - 4 * r * σ ^ 2 + σ ^ 4) / 24 / (2 * σ) =
    (12 * r ^ 2 - 4 * r * σ ^ 2 + σ ^ 4) / (48 * σ) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have hx : σ * h ≠ -(σ * h) := fun H => mul_ne_zero hσ hh (by linarith)
  have hne : Real.exp (σ * h) - Real.exp (-(σ * h)) ≠ 0 :=
    sub_ne_zero.2 (Real.exp_injective.ne hx)
  simp only [Pi.div_apply]
  generalize Real.exp (σ * h) = u at hne ⊢
  generalize Real.exp (-(σ * h)) = d at hne ⊢
  field_simp
  ring

/-- The expansion to third order of the risk-neutral probability of the tree with one period of
length `t`: `(q - 1/2 - c₁ √t) / (t √t) → (12 r² - 4 r σ² + σ⁴) / (48 σ)` as `t → 0+`, with
`c₁ = (r - σ² / 2) / (2 σ)`. -/
theorem tendsto_crrRiskNeutralProb_one (hσ : σ ≠ 0) :
    Tendsto (fun t : ℝ => (crrRiskNeutralProb r σ t 1 - 1 / 2 -
        (r - σ ^ 2 / 2) / (2 * σ) * Real.sqrt t) / (t * Real.sqrt t))
      (𝓝[>] 0) (𝓝 ((12 * r ^ 2 - 4 * r * σ ^ 2 + σ ^ 4) / (48 * σ))) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (Real.sqrt_pos.2 ht).ne'
  refine ((tendsto_crrExpansion hσ).comp hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h3 : Real.sqrt t ^ 3 = t * Real.sqrt t := by rw [pow_succ, h2]
  simp only [Function.comp_apply, h3, h2, crrRiskNeutralProb_eq, Nat.cast_one, div_one]

/-- The expansion to first order of the risk-neutral probability of the tree with one period of
length `t`: `(q - 1/2) / √t → (r - σ² / 2) / (2 σ)` as `t → 0+`. -/
theorem tendsto_crrRiskNeutralProb_one_sub_half_div_sqrt (hσ : σ ≠ 0) :
    Tendsto (fun t : ℝ => (crrRiskNeutralProb r σ t 1 - 1 / 2) / Real.sqrt t) (𝓝[>] 0)
      (𝓝 ((r - σ ^ 2 / 2) / (2 * σ))) := by
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((tendsto_crrRiskNeutralProb_one (r := r) hσ).mul hid).const_add
    ((r - σ ^ 2 / 2) / (2 * σ))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have := Real.sqrt_pos.2 ht
  field_simp
  ring

/-- The expansion to third order of the risk-neutral probability of the tree with `N` periods
over `[0, T]`:
`N √N (q_N - 1/2 - ((r - σ² / 2) / (2 σ)) √(T / N)) → (12 r² - 4 r σ² + σ⁴) T √T / (48 σ)`.
There is no term of order `1 / N`. -/
theorem tendsto_crrRiskNeutralProb (hσ : σ ≠ 0) (hT : 0 < T) :
    Tendsto (fun N : ℕ => (N : ℝ) * Real.sqrt N *
        (crrRiskNeutralProb r σ T N - 1 / 2 - (r - σ ^ 2 / 2) / (2 * σ) * Real.sqrt (T / N)))
      atTop (𝓝 ((12 * r ^ 2 - 4 * r * σ ^ 2 + σ ^ 4) / (48 * σ) * (T * Real.sqrt T))) := by
  refine (((tendsto_crrRiskNeutralProb_one hσ).comp
    (tendsto_const_div_atTop_nhdsGT_zero_nat hT)).mul_const (T * Real.sqrt T)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have := Real.sqrt_pos.2 hN'
  have := Real.sqrt_pos.2 hT
  rw [Function.comp_apply, ← crrRiskNeutralProb_eq_div_one, Real.sqrt_div' T hN'.le]
  field_simp

/-- The risk-neutral probability of the tree with `N` periods over `[0, T]` tends to `1/2`. -/
theorem tendsto_crrRiskNeutralProb_half (hσ : σ ≠ 0) (hT : 0 < T) :
    Tendsto (fun N : ℕ => crrRiskNeutralProb r σ T N) atTop (𝓝 (1 / 2)) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
  have h := ((tendsto_crrRiskNeutralProb_one_sub_half_div_sqrt (r := r) hσ).mul hs).const_add
    (1 / 2)
  rw [mul_zero, add_zero] at h
  refine (h.comp (tendsto_const_div_atTop_nhdsGT_zero_nat hT)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have := Real.sqrt_pos.2 (div_pos hT (Nat.cast_pos.2 hN))
  rw [Function.comp_apply, crrRiskNeutralProb_eq_div_one r σ T N]
  field_simp
  ring

/-- For `N` large, the risk-neutral probability lies in `(0, 1)`. -/
theorem eventually_crrRiskNeutralProb_mem_Ioo (hσ : σ ≠ 0) (hT : 0 < T) :
    ∀ᶠ N : ℕ in atTop, crrRiskNeutralProb r σ T N ∈ Set.Ioo 0 1 :=
  (tendsto_crrRiskNeutralProb_half hσ hT).eventually (Ioo_mem_nhds (by norm_num) (by norm_num))

/-- `N x_N (2 q_N - 1) → (r - σ² / 2) T` as `N → ∞`, with `x_N = σ √(T / N)` and `q_N` the
risk-neutral probability of the tree with `N` periods over `[0, T]`. -/
theorem tendsto_mul_two_mul_crrRiskNeutralProb_sub_one (hσ : σ ≠ 0) (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ => N * (σ * Real.sqrt (T / N)) * (2 * crrRiskNeutralProb r σ T N - 1))
      atTop (𝓝 ((r - σ ^ 2 / 2) * T)) := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  have h := ((tendsto_crrRiskNeutralProb_one_sub_half_div_sqrt (r := r) hσ).comp
    (tendsto_const_div_atTop_nhdsGT_zero_nat hT)).const_mul (2 * σ * T)
  rw [show 2 * σ * T * ((r - σ ^ 2 / 2) / (2 * σ)) = (r - σ ^ 2 / 2) * T by field_simp] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpos := Real.sqrt_pos.2 (div_pos hT hN')
  have hNt : (N : ℝ) * Real.sqrt (T / N) = T / Real.sqrt (T / N) := by
    rw [eq_div_iff hpos.ne', mul_assoc, Real.mul_self_sqrt (div_pos hT hN').le]
    field_simp
  rw [Function.comp_apply, ← crrRiskNeutralProb_eq_div_one,
    show (N : ℝ) * (σ * Real.sqrt (T / N)) = σ * (N * Real.sqrt (T / N)) by ring, hNt]
  field_simp

/-- `N x_N² · 4 q_N (1 - q_N) → σ² T` as `N → ∞`, with `x_N = σ √(T / N)` and `q_N` the
risk-neutral probability of the tree with `N` periods over `[0, T]`. -/
theorem tendsto_mul_sq_mul_four_mul_crrRiskNeutralProb_mul_one_sub (hT : 0 ≤ T) :
    Tendsto (fun N : ℕ => N * (σ * Real.sqrt (T / N)) ^ 2 *
        (4 * crrRiskNeutralProb r σ T N * (1 - crrRiskNeutralProb r σ T N)))
      atTop (𝓝 (σ ^ 2 * T)) := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  have hq := tendsto_crrRiskNeutralProb_half (r := r) hσ hT
  have h := ((hq.const_mul 4).mul (hq.const_sub 1)).const_mul (σ ^ 2 * T)
  rw [show σ ^ 2 * T * (4 * (1 / 2) * (1 - 1 / 2)) = σ ^ 2 * T by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [mul_pow, Real.sq_sqrt (div_pos hT hN').le]
  field_simp

end TauCeti.Finance
