/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Logarithmically convex sequences

A real sequence `a` with `a j ^ 2 ≤ c a (j - 1) a (j + 1)` for `0 < j < k` and a constant `c ≥ 0`
is logarithmically convex up to the factor `c`. If `a 0` and `a k` are nonnegative, it is bounded on
`[0, k]` by the geometric interpolation of its end values,

`a j ^ k ≤ c ^ (j (k - j) k / 2) a 0 ^ (k - j) a k ^ j`,

where the division by `2` is exact.

The absolute values `|a j|` satisfy the same inequalities, which reduces the bound to nonnegative
sequences. For positive sequences it is the discrete chord inequality
`TauCeti.natCast_mul_le_of_two_mul_le_add` applied to `log (a j) + (log c / 2) j²`, which the
hypothesis makes convex. A vanishing term forces every interior term to vanish, since the
hypothesis spreads zeros to both neighbours.

This is the form in which interpolation inequalities
`‖D^j u‖ ≤ C ‖u‖ ^ (1 - j / k) ‖D^k u‖ ^ (j / k)` for intermediate derivatives follow from a
one-step inequality `‖D^j u‖ ^ 2 ≤ C ‖D^(j-1) u‖ ‖D^(j+1) u‖`.

The weighted condition `x (k + 1) ≤ x k ^ a * x (k + 2) ^ b` with `a + b = 1` and `b < 1 / 2` is
stronger than log-convexity where the sequence grows. A nonnegative sequence that satisfies it for
all `k` and is multiplied by a constant `C > 1` over some period is zero.

## Main results

* `TauCeti.pow_le_mul_pow_mul_pow_of_sq_le_mul`: the geometric interpolation bound.
* `TauCeti.le_mul_rpow_mul_rpow_of_pow_le`: the `k`-th root of such a bound, with the real exponents
  `1 - j / k` and `j / k`.
* `TauCeti.le_mul_rpow_mul_rpow_of_sq_le_mul`: the real-power form of the geometric interpolation
  bound, `a j ≤ c ^ (j (k - j) / 2) a 0 ^ (1 - j / k) a k ^ (j / k)`.
* `TauCeti.eq_zero_of_le_rpow_mul_rpow_of_add_eq_mul`: the vanishing of quasi-periodic sequences
  with a weighted log-convexity condition.
-/

public section

namespace TauCeti

/-- If `a i ^ 2 ≤ c a (i - 1) a (i + 1)` for `0 < i < k`, a vanishing term `a m = 0`, `m ≤ k`,
forces every interior term `a j`, `0 < j < k`, to vanish. -/
private theorem eq_zero_of_sq_le_mul {a : ℕ → ℝ} {c : ℝ} {k m : ℕ} (ham : 0 ≤ a m)
    (h : ∀ j, 0 < j → j < k → a j ^ 2 ≤ c * a (j - 1) * a (j + 1)) (hmk : m ≤ k) (hm : a m ≤ 0)
    {j : ℕ} (hj0 : 0 < j) (hjk : j < k) : a j = 0 := by
  have hm0 : a m = 0 := le_antisymm hm ham
  have hspread : ∀ i, 0 < i → i < k → (a (i - 1) = 0 ∨ a (i + 1) = 0) → a i = 0 := by
    intro i hi hik hn
    have := h i hi hik
    rcases hn with hn | hn <;> simpa [hn] using this
  rcases le_or_gt m j with hmj | hjm
  · have hup : ∀ i, m ≤ i → i < k → a i = 0 := by
      intro i hmi
      induction i, hmi using Nat.le_induction with
      | base => exact fun _ ↦ hm0
      | succ i _ ih =>
        exact fun hik ↦ hspread _ (by omega) hik (Or.inl (by simpa using ih (by omega)))
    exact hup j hmj hjk
  · exact Nat.decreasingInduction (motive := fun i _ ↦ 0 < i → a i = 0)
      (fun i him ih hi ↦ hspread i hi (by omega) (Or.inr (ih (by omega))))
      (fun _ ↦ hm0) hjm.le hj0

/-- `j (k - j) k` is even, so that `c ^ (j (k - j) k / 2)` is an exact square root. -/
private theorem two_dvd_mul_sub_mul (j k : ℕ) : 2 ∣ j * (k - j) * k := by
  rcases Nat.even_or_odd j with hj | hj
  · exact ((hj.mul_right _).mul_right _).two_dvd
  rcases Nat.even_or_odd k with hk | hk
  · exact (hk.mul_left _).two_dvd
  · exact (((Nat.Odd.sub_odd hk hj).mul_left _).mul_right _).two_dvd

/-- The nonnegative case of `TauCeti.pow_le_mul_pow_mul_pow_of_sq_le_mul`. -/
private theorem pow_le_mul_pow_mul_pow_of_sq_le_mul_of_nonneg {a : ℕ → ℝ} {c : ℝ} {k : ℕ}
    (hc : 0 ≤ c) (ha : ∀ j ≤ k, 0 ≤ a j)
    (h : ∀ j, 0 < j → j < k → a j ^ 2 ≤ c * a (j - 1) * a (j + 1)) {j : ℕ} (hj : j ≤ k) :
    a j ^ k ≤ c ^ (j * (k - j) * k / 2) * a 0 ^ (k - j) * a k ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  rcases hj.eq_or_lt with rfl | hjk
  · simp
  by_cases hpos : ∀ i ≤ k, 0 < a i
  · -- logarithmic convexity; the hypothesis at `j` forces `0 < c`
    have hc0 : 0 < c := hc.lt_of_ne fun hc0 ↦ by
      have := h j hj0 hjk
      rw [← hc0, zero_mul, zero_mul] at this
      exact absurd this (not_le.2 (pow_pos (hpos j hj) 2))
    set γ := Real.log c / 2
    have hconv := natCast_mul_le_of_two_mul_le_add (d := fun i ↦ Real.log (a i) + γ * i ^ 2)
      (k := k) (fun i hi hik ↦ by
        have h' := Real.log_le_log (by have := hpos i hik.le; positivity) (h i hi hik)
        rw [Real.log_pow, Real.log_mul (by have := hpos (i - 1) (by omega); positivity)
          (hpos (i + 1) (by omega)).ne', Real.log_mul hc0.ne' (hpos (i - 1) (by omega)).ne'] at h'
        push_cast [Nat.cast_sub hi] at h' ⊢
        simp only [γ]
        nlinarith) hj
    simp only [Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hconv
    have hexp : ((j * (k - j) * k / 2 : ℕ) : ℝ) = j * (k - j) * k / 2 := by
      rw [Nat.cast_div (two_dvd_mul_sub_mul j k) two_ne_zero]
      push_cast [Nat.cast_sub hj]
      ring
    have hlog : Real.log (a j ^ k) ≤
        Real.log (c ^ (j * (k - j) * k / 2) * a 0 ^ (k - j) * a k ^ j) := by
      rw [Real.log_pow, Real.log_mul (by have := hpos 0 (by omega); positivity)
        (pow_ne_zero _ (hpos k le_rfl).ne'), Real.log_mul (pow_ne_zero _ hc0.ne')
        (pow_ne_zero _ (hpos 0 (by omega)).ne'), Real.log_pow, Real.log_pow, Real.log_pow, hexp]
      push_cast [Nat.cast_sub hj]
      simp only [γ] at hconv
      nlinarith
    exact (Real.log_le_log_iff (pow_pos (hpos j hj) k) (by
      have := hpos 0 (by omega); have := hpos k le_rfl; positivity)).1 hlog
  · -- a vanishing term forces all interior terms to vanish
    push Not at hpos
    obtain ⟨m, hmk, hm⟩ := hpos
    rw [eq_zero_of_sq_le_mul (ha m hmk) h hmk hm hj0 hjk, zero_pow (by omega)]
    have := ha 0 (by omega); have := ha k le_rfl
    positivity

/-- A sequence that is logarithmically convex up to the factor `c ≥ 0`, in the sense
`a j ^ 2 ≤ c a (j - 1) a (j + 1)` for `0 < j < k`, and nonnegative at the end points `0` and `k`,
is bounded by the geometric interpolation of its end values:
`a j ^ k ≤ c ^ (j (k - j) k / 2) a 0 ^ (k - j) a k ^ j` for `j ≤ k`. The division by `2` is exact,
since `j (k - j) k` is even. -/
theorem pow_le_mul_pow_mul_pow_of_sq_le_mul {a : ℕ → ℝ} {c : ℝ} {k : ℕ} (hc : 0 ≤ c)
    (ha₀ : 0 ≤ a 0) (haₖ : 0 ≤ a k)
    (h : ∀ j, 0 < j → j < k → a j ^ 2 ≤ c * a (j - 1) * a (j + 1)) {j : ℕ} (hj : j ≤ k) :
    a j ^ k ≤ c ^ (j * (k - j) * k / 2) * a 0 ^ (k - j) * a k ^ j := by
  -- the absolute values satisfy the same inequalities and are nonnegative
  have habs := pow_le_mul_pow_mul_pow_of_sq_le_mul_of_nonneg (a := fun i ↦ |a i|) hc
    (fun _ _ ↦ abs_nonneg _) (fun i hi hik ↦ by
      simp only [sq_abs, mul_assoc]
      exact (h i hi hik).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_mul _ _).le) hc)) hj
  simp only [abs_of_nonneg ha₀, abs_of_nonneg haₖ] at habs
  exact (le_abs_self _).trans ((abs_pow _ _).trans_le habs)

/-- Taking `k`-th roots in a geometric bound: if `x ^ k ≤ D ^ k A ^ (k - j) B ^ j` with `j ≤ k`,
`k ≠ 0` and `A`, `B`, `D` nonnegative, then `x ≤ D A ^ (1 - j / k) B ^ (j / k)`. -/
theorem le_mul_rpow_mul_rpow_of_pow_le {j k : ℕ} (hk : k ≠ 0) (hjk : j ≤ k) {x A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (h : x ^ k ≤ D ^ k * A ^ (k - j) * B ^ j) :
    x ≤ D * A ^ (1 - (j : ℝ) / k) * B ^ ((j : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine le_of_pow_le_pow_left₀ hk (by positivity) (h.trans_eq ?_)
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hA, ← Real.rpow_mul_natCast hB,
    show (1 - (j : ℝ) / k) * k = ((k - j : ℕ) : ℝ) by rw [Nat.cast_sub hjk]; field_simp,
    show (j : ℝ) / k * k = (j : ℕ) by field_simp, Real.rpow_natCast, Real.rpow_natCast]

/-- The real-power form of `TauCeti.pow_le_mul_pow_mul_pow_of_sq_le_mul`: a sequence that is
logarithmically convex up to the factor `c ≥ 0`, in the sense `a j ^ 2 ≤ c a (j - 1) a (j + 1)`
for `0 < j < k`, and nonnegative at the end points `0` and `k`, satisfies
`a j ≤ c ^ (j (k - j) / 2) a 0 ^ (1 - j / k) a k ^ (j / k)` for `j ≤ k`. -/
theorem le_mul_rpow_mul_rpow_of_sq_le_mul {a : ℕ → ℝ} {c : ℝ} {k : ℕ} (hc : 0 ≤ c)
    (ha₀ : 0 ≤ a 0) (haₖ : 0 ≤ a k)
    (h : ∀ j, 0 < j → j < k → a j ^ 2 ≤ c * a (j - 1) * a (j + 1)) {j : ℕ} (hj : j ≤ k) :
    a j ≤ c ^ (((j * (k - j) : ℕ) : ℝ) / 2) * a 0 ^ (1 - (j : ℝ) / k) * a k ^ ((j : ℝ) / k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · obtain rfl : j = 0 := by omega
    simp
  refine le_mul_rpow_mul_rpow_of_pow_le hk hj ha₀ haₖ (by positivity)
    ((pow_le_mul_pow_mul_pow_of_sq_le_mul hc ha₀ haₖ h hj).trans_eq ?_)
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hc,
    Nat.cast_div (two_dvd_mul_sub_mul j k) two_ne_zero]
  push_cast
  congr 1
  ring

/-- **Vanishing of quasi-periodic sequences with a weighted log-convexity condition.** Let `x` be a
nonnegative sequence with `x (k + 1) ≤ x k ^ a * x (k + 2) ^ b` for all `k`, where `a + b = 1` and
`b < 1 / 2`. If `x (k + m) = C * x k` for all `k`, with a constant `C > 1`, then `x = 0`. -/
theorem eq_zero_of_le_rpow_mul_rpow_of_add_eq_mul {x : ℕ → ℝ} {m : ℕ} {C a b : ℝ}
    (hx : ∀ k, 0 ≤ x k) (hC : 1 < C) (hab : a + b = 1) (hb : b < 1 / 2)
    (h : ∀ k, x (k + 1) ≤ x k ^ a * x (k + 2) ^ b) (hper : ∀ k, x (k + m) = C * x k) (k : ℕ) :
    x k = 0 := by
  by_contra hk
  have hC0 : 0 < C := one_pos.trans hC
  have hiter (i : ℕ) : x (k + i * m) = C ^ i * x k := by
    simpa using Function.apply_add_nsmul_eq_pow_mul hper i k
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm ↦ hk <| by
    have := hper k
    rw [hm, add_zero] at this
    nlinarith
  -- A zero would propagate to all later terms, but `x (k + i * m) ≠ 0` for all `i`.
  have hpos (j : ℕ) : 0 < x j := (hx j).lt_of_ne' fun hj ↦ by
    have hzero (i : ℕ) (hi : j ≤ i) : x i = 0 := by
      induction i, hi using Nat.le_induction with
      | base => exact hj
      | succ i _ ih =>
        refine (hx _).antisymm' ((h i).trans_eq ?_)
        rw [ih, Real.zero_rpow (by linarith), zero_mul]
    have := hiter j
    rw [hzero _ ((Nat.le_mul_of_pos_right j hm).trans (Nat.le_add_left _ k))] at this
    exact mul_ne_zero (pow_ne_zero j hC0.ne') hk this.symm
  -- Sum the logarithms of the inequalities over one period.
  have hlog (j : ℕ) : Real.log (x (j + 1)) ≤ a * Real.log (x j) + b * Real.log (x (j + 2)) := by
    rw [← Real.log_rpow (hpos _), ← Real.log_rpow (hpos _), ← Real.log_mul
      (Real.rpow_pos_of_pos (hpos _) _).ne' (Real.rpow_pos_of_pos (hpos _) _).ne']
    exact Real.log_le_log (hpos _) (h j)
  have hshift (j : ℕ) : ∑ i ∈ Finset.range m, Real.log (x (i + (j + 1))) =
      ∑ i ∈ Finset.range m, Real.log (x (i + j)) + Real.log C := by
    have h1 := Finset.sum_range_succ (fun i ↦ Real.log (x (i + j))) m
    have h2 := Finset.sum_range_succ' (fun i ↦ Real.log (x (i + j))) m
    rw [add_comm m j, hper, Real.log_mul hC0.ne' (hpos j).ne'] at h1
    simp only [add_assoc, add_comm 1 j, zero_add] at h1 h2
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range m) ↦ hlog i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift 1, hshift 0] at hsum
  simp only [add_zero] at hsum
  obtain rfl : a = 1 - b := by linarith
  nlinarith [Real.log_pos hC]

end TauCeti
