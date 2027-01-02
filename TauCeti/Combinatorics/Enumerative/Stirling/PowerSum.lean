/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.Data.Nat.Choose.Sum

/-!
# Sums of powers through Stirling numbers of the second kind

Expanding `tᵐ = ∑ⱼ S(m, j) t^(j↓)` in falling factorials `t^(j↓) = t (t - 1) ⋯ (t - j + 1)`, with
the Stirling numbers of the second kind `S(m, j)` as coefficients, reduces a sum of `m`-th powers
over consecutive integers to sums of falling factorials. These telescope: the discrete
antiderivative of `t^(j↓)` is `t^((j+1)↓) / (j + 1)`. Hence
`∑_{k < n} kᵐ = ∑ⱼ S(m, j) n^((j+1)↓) / (j + 1)`,
a closed form with `m + 1` terms for every `n`. The analogous formula in powers of `n` has the
Bernoulli numbers in its coefficients (Mathlib's `sum_range_pow`).

Since `n^((j+1)↓) / (j + 1) = j! C(n, j + 1)`, the formula has a form without denominators in the
natural numbers. Over an arbitrary ring, and for an arbitrary integer interval, multiplying by
`(m + 1)!` clears the denominators.

## Main results

* `Nat.sum_range_pow_eq_sum_factorial_mul_stirlingSecond_mul_choose`: in `ℕ`,
  `∑_{k < n} kᵐ = ∑_{j ≤ m} j! S(m, j) C(n, j + 1)`.
* `Nat.factorial_mul_sum_Ico_pow_eq_sum_stirlingSecond_mul_descPochhammer`: over every ring,
  `(m + 1)!` times the sum of `tᵐ` over the integers `p ≤ t < q`.
* `TauCeti.sum_Ico_pow_eq_sum_stirlingSecond_mul_descPochhammer_div`: the sum of `tᵐ` over the
  integers `p ≤ t < q`, over a division ring in which `(m + 1)!` is not zero.
* `TauCeti.sum_range_pow_eq_sum_stirlingSecond_mul_descPochhammer_div`: the sum over `0 ≤ k < n`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., Addison-Wesley, 1994:
  §2.6 for sums of powers through falling factorials, and (6.10), p. 262, for the expansion of
  powers.
-/

public section

open Finset Polynomial
open scoped Nat

namespace Nat

/-- **Sums of powers through Stirling numbers**, without denominators:
`∑_{k < n} kᵐ = ∑_{j ≤ m} j! S(m, j) C(n, j + 1)`. -/
theorem sum_range_pow_eq_sum_factorial_mul_stirlingSecond_mul_choose (m n : ℕ) :
    ∑ k ∈ range n, k ^ m =
      ∑ j ∈ range (m + 1), j ! * stirlingSecond m j * n.choose (j + 1) := by
  simp only [pow_eq_sum_stirlingSecond_mul_descFactorial, descFactorial_eq_factorial_mul_choose]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_range_choose_right, mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- **Sums of powers over an integer interval, with denominators cleared.** Over every ring and for
integers `p ≤ q`, `(m + 1)!` times the sum of `tᵐ` over `p ≤ t < q` is the sum over `j ≤ m` of
`(m + 1)! / (j + 1) · S(m, j)` times the difference of the falling factorial of degree `j + 1` at
`q` and at `p`. The quotients `(m + 1)! / (j + 1)` are exact.

For `q < p` the interval is empty while the right side need not vanish. -/
theorem factorial_mul_sum_Ico_pow_eq_sum_stirlingSecond_mul_descPochhammer {R : Type*} [Ring R]
    (m : ℕ) {p q : ℤ} (h : p ≤ q) :
    ((m + 1)! : R) * ∑ t ∈ Ico p q, (t : R) ^ m =
      ∑ j ∈ range (m + 1), (((m + 1)! / (j + 1) * m.stirlingSecond j : ℕ) : R) *
        ((descPochhammer R (j + 1)).eval (q : R) - (descPochhammer R (j + 1)).eval (p : R)) := by
  simp only [TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hdvd : j + 1 ∣ (m + 1)! := Nat.dvd_factorial j.succ_pos (mem_range.1 hj)
  have hcoeff : ((m + 1)! : R) * m.stirlingSecond j =
      ((m + 1)! / (j + 1) * m.stirlingSecond j : ℕ) * (j + 1) := by
    norm_cast
    rw [mul_right_comm, Nat.div_mul_cancel hdvd]
  rw [← TauCeti.sum_Ico_descPochhammer_eval j h]
  simp only [← mul_sum, ← mul_assoc, hcoeff]

end Nat

namespace TauCeti

/-- **Sums of powers over an integer interval.** For integers `p ≤ q`, the sum of `tᵐ` over
`p ≤ t < q` is `∑_{j ≤ m} S(m, j) (q^((j+1)↓) - p^((j+1)↓)) / (j + 1)`, where `x^(i↓)` is the
falling factorial `x (x - 1) ⋯ (x - i + 1)`. This holds in a division ring in which `(m + 1)!` is
not zero, for example in one of characteristic zero, with
`hm := Nat.cast_ne_zero.2 (m + 1).factorial_ne_zero`. -/
theorem sum_Ico_pow_eq_sum_stirlingSecond_mul_descPochhammer_div {K : Type*} [DivisionRing K]
    {m : ℕ} (hm : ((m + 1)! : K) ≠ 0) {p q : ℤ} (h : p ≤ q) :
    ∑ t ∈ Ico p q, (t : K) ^ m =
      ∑ j ∈ range (m + 1), (m.stirlingSecond j : K) *
        ((descPochhammer K (j + 1)).eval (q : K) - (descPochhammer K (j + 1)).eval (p : K)) /
          (j + 1) := by
  refine mul_left_cancel₀ hm ?_
  rw [m.factorial_mul_sum_Ico_pow_eq_sum_stirlingSecond_mul_descPochhammer h, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hdvd : j + 1 ∣ (m + 1)! := Nat.dvd_factorial j.succ_pos (mem_range.1 hj)
  have hfac : ((m + 1)! : K) = ((m + 1)! / (j + 1) : ℕ) * ((j + 1 : ℕ) : K) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  have hj0 : ((j + 1 : ℕ) : K) ≠ 0 := right_ne_zero_of_mul (hfac ▸ hm)
  have hcancel (x : K) : ((j + 1 : ℕ) : K) * (x / (j + 1 : ℕ)) = x := by
    rw [(Nat.cast_commute (j + 1) _).eq, div_mul_cancel₀ x hj0]
  simp only [hfac, ← Nat.cast_add_one, Nat.cast_mul, mul_assoc, hcancel]

/-- **Sums of powers through Stirling numbers**: `∑_{k < n} kᵐ = ∑_{j ≤ m} S(m, j) n^((j+1)↓) /
(j + 1)`, where `n^(i↓)` is the falling factorial `n (n - 1) ⋯ (n - i + 1)`, in a division ring in
which `(m + 1)!` is not zero. It is the case `p = 0`, `q = n` of
`TauCeti.sum_Ico_pow_eq_sum_stirlingSecond_mul_descPochhammer_div`. The form without denominators
is `Nat.sum_range_pow_eq_sum_factorial_mul_stirlingSecond_mul_choose`. -/
theorem sum_range_pow_eq_sum_stirlingSecond_mul_descPochhammer_div {K : Type*} [DivisionRing K]
    {m : ℕ} (hm : ((m + 1)! : K) ≠ 0) (n : ℕ) :
    ∑ k ∈ range n, (k : K) ^ m =
      ∑ j ∈ range (m + 1),
        (m.stirlingSecond j : K) * (descPochhammer K (j + 1)).eval (n : K) / (j + 1) := by
  have h := sum_Ico_pow_eq_sum_stirlingSecond_mul_descPochhammer_div hm (Int.natCast_nonneg n)
  simpa [Int.Ico_eq_finset_map, descPochhammer_ne_zero_eval_zero] using h

end TauCeti
