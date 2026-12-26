/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.Stable.PassageTime
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.Probability.Distributions.Gaussian.DecimalBounds
import TauCeti.Probability.RandomWalk.PassageTime

/-!
# Passage times of the simple random walk: numerical values and the role of the span

Let `Tₙ` be the first time at which the simple random walk is at the level `n`, and let `g` be the
density of the Lévy law `levyMeasure 0 1`.

* At `n = 10` and `m = 100` the two terms of the local limit theorem are
  `(100 / 2) · P(T₁₀ = 100) = 0.24237…` and `g(1) = (2π) ^ (-1/2) e ^ (-1/2) = 0.24197…`.
* The parity condition and the factor `1 / 2` are both needed: `n² P(Tₙ = n² + 1) = 0` for every
  `n`, while `n² P(Tₙ = n²) → 2 g(1)`. So no version with `n² P(Tₙ = m)` over all `m` holds.
* The limit `2 g(1 / 3) = 2 √(27 / (2π)) e ^ (-3/2)` of `n² max_m P(Tₙ = m)` lies between `0.925`
  and `0.9252`. The largest probability of an interval `[x, x + 1]` has the same limit, since such
  an interval contains at most one value of `Tₙ` of positive probability.
* The walk is at the level `0` at time `0`, so `T₀ = 0`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.LocalLimitStablePassageTime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- At `n = 10` and `m = 100` the error in the local limit theorem is at most `1 / 2000`. -/
example (h : IsSimpleRandomWalk P ξ) :
    |(10 : ℝ) ^ 2 / 2 * P.real {ω | hittingAfter (partialSum ξ · ω) {10} 0 = (100 : ℕ)} -
      levyPDFReal 0 1 (100 / 10 ^ 2)| ≤ 1 / 2000 := by
  -- At `1` the Lévy density and the standard normal density agree.
  have hg : levyPDFReal 0 1 (100 / 10 ^ 2) = gaussianPDFReal 0 1 1 := by
    rw [levyPDFReal_of_lt (by norm_num), gaussianPDFReal_def]
    norm_num
  have hbounds := gaussianPDFReal_zero_one_one_mem_Ioo
  have hT := h.measureReal_hittingAfter_natCast_eq_add_two_mul (n := 10) (by norm_num) 45
  rw [show 10 + 2 * 45 = 100 by norm_num, show ((10 : ℕ) : ℤ) = 10 by norm_num] at hT
  rw [hT, hg, abs_le]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  constructor <;> linarith [hbounds.1, hbounds.2]

/-- Along the times `m = n²`, which have the parity of `n`, `n² P(Tₙ = n²) → 2 g(1)`. -/
example (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ 2 * P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = (n ^ 2 : ℕ)})
      atTop (𝓝 (2 * levyPDFReal 0 1 1)) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
  filter_upwards [h.localLimit_hittingAfter (ε / 2) (half_pos hε), eventually_ne_atTop 0]
    with n hn hn0
  have hpar : n ^ 2 ≡ n [MOD 2] := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.ModEq, Nat.pow_mod, h]
  have h₁ := hn (n ^ 2) hpar
  rw [Nat.cast_pow (α := ℝ), div_self (by positivity)] at h₁
  rw [Metric.mem_closedBall, Real.dist_eq]
  rw [abs_le] at h₁ ⊢
  constructor <;> linarith [h₁.1, h₁.2]

/-- The parity condition is needed, whatever the constant `C` in front of the probabilities:
`P(Tₙ = n² + 1) = 0` for every `n`, while `g((n² + 1) / n²) → g(1) > 0`. -/
example (h : IsSimpleRandomWalk P ξ) (C : ℝ) :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |C * (n : ℝ) ^ 2 * P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} -
        levyPDFReal 0 1 (m / (n : ℝ) ^ 2)| ≤ ε := by
  intro H
  have hg : 0 < levyPDFReal 0 1 1 := by
    rw [levyPDFReal_of_lt one_pos]
    norm_num
    positivity
  have hlim : Tendsto (fun n : ℕ ↦ levyPDFReal 0 1 ((n ^ 2 + 1 : ℕ) / (n : ℝ) ^ 2)) atTop
      (𝓝 (levyPDFReal 0 1 1)) := by
    refine ((continuous_levyPDFReal 0 1).tendsto 1).comp ?_
    have hinv : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 (1 + 0)) :=
      ((tendsto_pow_atTop two_ne_zero).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_add 1
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    push_cast
    field_simp
  obtain ⟨n, hn, hgn⟩ :=
    ((H _ (half_pos hg)).and (hlim.eventually_const_lt (half_lt_self hg))).exists
  have hzero := h.measure_hittingAfter_natCast_eq_eq_zero (n := n) (m := n ^ 2 + 1) fun j hj ↦ by
    grind [Nat.even_pow]
  have h₁ := hn (n ^ 2 + 1)
  rw [measureReal_def, hzero, ENNReal.toReal_zero, mul_zero, zero_sub, abs_neg] at h₁
  exact absurd ((le_abs_self _).trans h₁) (not_le.2 hgn)

/-- For the intervals of length `1` the largest probability has the limit `2 g(1 / 3)`, the same as
for a single value. -/
example (h : IsSimpleRandomWalk P ξ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * ⨆ x : ℝ, P.real {ω |
        (((hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0 : ℕ) : ℝ) ∈ Set.Icc x (x + 1)})
      atTop (𝓝 (2 * levyPDFReal 0 1 (1 / 3))) := by
  have hlim := h.tendsto_sq_mul_iSup_measureReal_hittingAfter_mem_Icc zero_le_one
  rwa [Nat.floor_eq_zero.2 (by norm_num), Nat.cast_zero, zero_add, mul_one] at hlim

/-- For large `n` the largest probability of a value of `Tₙ` lies between `0.925 / n²` and
`0.9252 / n²`, since `2 g(1 / 3) = 0.9250…`. -/
example (h : IsSimpleRandomWalk P ξ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * ⨆ m : ℕ,
      P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} ∈ Set.Ioo 0.925 0.9252 := by
  have hval : 2 * levyPDFReal 0 1 (1 / 3) =
      2 * (√27 * (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2)) ^ 3) := by
    have hmode := levyPDFReal_add_div_three 0 zero_le_one
    rw [zero_add, div_one] at hmode
    rw [hmode, Real.sqrt_div (by norm_num), ← Real.exp_natCast_mul, div_eq_mul_inv]
    norm_num
  have hs₁ : 5.19615 < √27 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs₂ : √27 < 5.19616 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hπ₁ := Real.inv_sqrt_two_mul_pi_gt_d8
  have hπ₂ := Real.inv_sqrt_two_mul_pi_lt_d8
  have he₁ := Real.exp_neg_half_gt_d8
  have he₂ := Real.exp_neg_half_lt_d8
  have hmem : 2 * levyPDFReal 0 1 (1 / 3) ∈ Set.Ioo 0.925 0.9252 := by
    rw [hval]
    constructor
    · calc (0.925 : ℝ) < 2 * (5.19615 * 0.39894228 * 0.60653065 ^ 3) := by norm_num
        _ < _ := by gcongr
    · calc _ < 2 * (5.19616 * 0.39894229 * 0.60653067 ^ 3) := by gcongr
        _ < (0.9252 : ℝ) := by norm_num
  exact h.tendsto_sq_mul_iSup_measureReal_hittingAfter.eventually (isOpen_Ioo.mem_nhds hmem)

/-- The walk starts at the level `0`, so the passage time to `0` is `0`. -/
example (ω : Ω) : hittingAfter (partialSum ξ · ω) {((0 : ℕ) : ℤ)} 0 = (0 : ℕ) :=
  (hittingAfter_eq_start (by simp)).trans (Nat.cast_withTop 0).symm

end TauCeti.Examples.LocalLimitStablePassageTime
