/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coefficients of Ramanujan's bilateral summation

The terms of the bilateral basic hypergeometric series `₁ψ₁` use regular quotients at negative
indices. In particular the denominator parameter may be zero, or a positive power of the base:
these give a nonzero or terminating negative tail, respectively. Neither case requires division
by that parameter.

`ramanujanOnePsiOneTerm a b q z j` is the term with integer index `j`. For nonnegative indices
it is `(a; q)_j z^j / (b; q)_j`; at index `-n` it is
`(∏ r < n, (b - q^(r+1)) / (a - q^(r+1))) z^(-n)`.
The formula is totalized using field division. For nonzero `q` and `z`, the only denominator
factor that the bilateral recurrence needs to be nonzero is the one at the current index.
For nonzero `q` and `z`, the shift by `N` of the specialization `b = q^(N+1)` is the term at
index `-N` times the q-binomial term with parameter `a/q^N`. At index `j` this needs the
reciprocal factors `a - q^(n+1)` with `n < N` and the factors `1 - q^(n+1)` with `n < j` to be
nonzero; beyond index `-N` the negative tail vanishes.
The comparison with `List.qPochhammerRatio` identifies these terms with the regular quotient
wherever that quotient is defined.

## References

* George Gasper, *Lecture notes for an introductory minicourse on q-series* (1995),
  equations (2.1.8)–(2.1.9).
* Mourad E. H. Ismail, *A simple proof of Ramanujan's ₁ψ₁ sum*,
  Proc. Amer. Math. Soc. 63 (1977), 185–186. The reduction of the specialization
  `b = q^(N+1)` to the q-binomial theorem follows this proof.
-/

public section

namespace TauCeti

open Finset

variable {K : Type*} [Field K]

/-- The term with integer index `j` of Ramanujan's `₁ψ₁` series, with the regular finite
quotient on the negative half-line. -/
def ramanujanOnePsiOneTerm (a b q z : K) (j : ℤ) : K :=
  (if 0 ≤ j then qPochhammer a q j.toNat / qPochhammer b q j.toNat
    else ∏ r ∈ range (-j).toNat, (b - q ^ (r + 1)) / (a - q ^ (r + 1))) * z ^ j

/-- The nonnegative half-line is the ordinary unilateral product quotient. -/
@[simp]
theorem ramanujanOnePsiOneTerm_natCast (a b q z : K) (n : ℕ) :
    ramanujanOnePsiOneTerm a b q z n = qPochhammer a q n * z ^ n / qPochhammer b q n := by
  simp [ramanujanOnePsiOneTerm, div_mul_eq_mul_div]

/-- The nonnegative half-line at a numeral index. This includes the indices `0` and `1`, so
`simp` proves `ramanujanOnePsiOneTerm_zero` and `ramanujanOnePsiOneTerm_one` with it. -/
@[simp]
theorem ramanujanOnePsiOneTerm_ofNat (a b q z : K) (n : ℕ) :
    ramanujanOnePsiOneTerm a b q z (ofNat(n) : ℤ) =
      qPochhammer a q ofNat(n) * z ^ (ofNat(n) : ℕ) / qPochhammer b q ofNat(n) :=
  ramanujanOnePsiOneTerm_natCast a b q z n

/-- The term with index zero is one, including at zero parameters. -/
theorem ramanujanOnePsiOneTerm_zero (a b q z : K) :
    ramanujanOnePsiOneTerm a b q z 0 = 1 := by
  simp

/-- At index `1` the term is `(1-a)z/(1-b)`. -/
theorem ramanujanOnePsiOneTerm_one (a b q z : K) :
    ramanujanOnePsiOneTerm a b q z 1 = (1 - a) / (1 - b) * z := by
  simp [div_mul_eq_mul_div]

/-- The negative half-line is a finite product of polynomial ratios. This includes `n = 0`. -/
@[simp]
theorem ramanujanOnePsiOneTerm_neg_natCast (a b q z : K) (n : ℕ) :
    ramanujanOnePsiOneTerm a b q z (-n) =
      (∏ r ∈ range n, (b - q ^ (r + 1)) / (a - q ^ (r + 1))) * z ^ (-(n : ℤ)) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [ramanujanOnePsiOneTerm, ite_eq_right (by omega)]
    simp only [neg_neg, Int.toNat_natCast]

/-- At index `-1` the term is `(b-q)/((a-q)z)`. -/
@[simp]
theorem ramanujanOnePsiOneTerm_neg_one (a b q z : K) :
    ramanujanOnePsiOneTerm a b q z (-1) = (b - q) / (a - q) / z := by
  simpa [div_eq_mul_inv] using ramanujanOnePsiOneTerm_neg_natCast a b q z 1

/-- The terms commute with ring homomorphisms between fields, applied to every parameter, to
the base and to the argument. No exclusions are needed for the totalized terms. -/
@[simp]
theorem map_ramanujanOnePsiOneTerm {L F : Type*} [Field L] [FunLike F K L] [RingHomClass F K L]
    (f : F) (a b q z : K) (j : ℤ) :
    f (ramanujanOnePsiOneTerm a b q z j) = ramanujanOnePsiOneTerm (f a) (f b) (f q) (f z) j := by
  unfold ramanujanOnePsiOneTerm
  split_ifs <;> simp [map_prod, map_div₀, map_zpow₀]

/-- The negative-index terms agree with the shifted finite quotient. -/
theorem ramanujanOnePsiOneTerm_neg_natCast_eq_qPochhammer (a b z : K) {q : K}
    (hq : q ≠ 0) (n : ℕ) :
    ramanujanOnePsiOneTerm a b q z (-n) =
      qPochhammer (b * (q ^ n)⁻¹) q n / qPochhammer (a * (q ^ n)⁻¹) q n * z ^ (-(n : ℤ)) := by
  rw [ramanujanOnePsiOneTerm_neg_natCast, qPochhammer_div_qPochhammer_mul_inv_pow a b hq]

/-- At an admissible index the coefficient is the regular quotient times the argument power. -/
theorem ramanujanOnePsiOneTerm_eq_qPochhammerRatio (a b z : K) (q : Kˣ) (j : ℤ)
    (h : j ∈ [a].qPochhammerRatioDomain [b] q) :
    ramanujanOnePsiOneTerm a b q z j = [a].qPochhammerRatio [b] q j h * z ^ j := by
  rcases le_or_gt 0 j with hj | hj
  · simp [ramanujanOnePsiOneTerm, hj, List.qPochhammerRatio_of_nonneg hj h,
      Ring.inverse_eq_inv, div_eq_mul_inv]
  · rw [List.qPochhammerRatio_of_neg hj h]
    have hj' : j = -(((-j).toNat : ℕ) : ℤ) := by omega
    conv_rhs => rw [hj']
    rw [hj', ramanujanOnePsiOneTerm_neg_natCast_eq_qPochhammer a b z q.ne_zero]
    simp only [neg_neg, Int.toNat_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      zpow_neg, zpow_natCast, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Ring.inverse_eq_inv, div_eq_mul_inv]

/-- Consecutive terms on the negative half-line, including the step from zero to `-1`. -/
theorem ramanujanOnePsiOneTerm_neg_natCast_succ (a b q z : K) (n : ℕ) :
    ramanujanOnePsiOneTerm a b q z (-((n + 1 : ℕ) : ℤ)) =
      ((b - q ^ (n + 1)) / (a - q ^ (n + 1)) / z) *
        ramanujanOnePsiOneTerm a b q z (-n) := by
  rw [ramanujanOnePsiOneTerm_neg_natCast, ramanujanOnePsiOneTerm_neg_natCast, prod_range_succ]
  by_cases hz : z = 0
  · simp only [hz, zpow_neg, zpow_natCast, zero_pow (Nat.succ_ne_zero n), inv_zero,
      mul_zero, div_zero, zero_mul]
  simp only [Nat.cast_add, Nat.cast_one, neg_add_rev, zpow_add₀ hz, zpow_neg_one]
  ring

/-- A positive-power denominator parameter terminates the negative tail, without requiring an
individual negative-index denominator Pochhammer product to be defined. -/
theorem ramanujanOnePsiOneTerm_pow_neg_natCast_eq_zero (a q z : K) {N n : ℕ}
    (hN : 0 < N) (hNn : N ≤ n) :
    ramanujanOnePsiOneTerm a (q ^ N) q z (-n) = 0 := by
  rw [ramanujanOnePsiOneTerm_neg_natCast]
  have hzero : (∏ r ∈ range n, (q ^ N - q ^ (r + 1)) / (a - q ^ (r + 1))) = 0 := by
    apply prod_eq_zero (mem_range.mpr (show N - 1 < n by omega))
    simp [Nat.sub_add_cancel hN]
  rw [hzero, zero_mul]

/-- A terminating numerator also cuts off the positive tail. -/
theorem ramanujanOnePsiOneTerm_inv_pow_natCast_eq_zero (b z : K) {q : K} (hq : q ≠ 0)
    {N n : ℕ} (hNn : N < n) :
    ramanujanOnePsiOneTerm (q⁻¹ ^ N) b q z n = 0 := by
  rw [ramanujanOnePsiOneTerm_natCast,
    qPochhammer_eq_zero_of_mul_pow_eq_one hNn (by simp [hq]), zero_mul, zero_div]

/-- Consecutive terms on the nonnegative half-line, without excluding numerator zeros. -/
theorem ramanujanOnePsiOneTerm_natCast_succ (a b q z : K) (n : ℕ) :
    ramanujanOnePsiOneTerm a b q z (n + 1 : ℕ) =
      ((1 - a * q ^ n) / (1 - b * q ^ n) * z) * ramanujanOnePsiOneTerm a b q z n := by
  simp only [ramanujanOnePsiOneTerm_natCast, qPochhammer_succ, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The bilateral adjacent-term equation. For nonzero `q` and `z`, the only denominator factor
that must be nonzero is the one at the current index, on the positive or negative half-line as
appropriate. -/
theorem ramanujanOnePsiOneTerm_add_one_mul {a b q z : K} (hq : q ≠ 0) (hz : z ≠ 0)
    (j : ℤ) (hb : 0 ≤ j → 1 - b * q ^ j ≠ 0) (ha : j < 0 → a - q ^ (-j) ≠ 0) :
    (1 - b * q ^ j) * ramanujanOnePsiOneTerm a b q z (j + 1) =
      (1 - a * q ^ j) * z * ramanujanOnePsiOneTerm a b q z j := by
  cases j with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
      ramanujanOnePsiOneTerm_natCast_succ a b q z]
    simp only [zpow_natCast]
    have hbn : 1 - b * q ^ n ≠ 0 := by simpa using hb (by simp)
    field_simp [hbn]
  | negSucc n =>
    have hnext : Int.negSucc n + 1 = -(n : ℤ) := by omega
    have hcurr : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    have han := ha (by omega)
    rw [hcurr, neg_neg, zpow_natCast] at han
    rw [hnext, hcurr, ramanujanOnePsiOneTerm_neg_natCast_succ a b q z]
    simp only [zpow_neg, zpow_natCast]
    field_simp [hq, hz, han]
    ring

/-- The nonnegative-index case of `ramanujanOnePsiOneTerm_pow_succ_sub_natCast`. -/
private theorem ramanujanOnePsiOneTerm_pow_succ_natCast_sub (a : K) {q z : K} (hq : q ≠ 0)
    (hz : z ≠ 0) (N k : ℕ) (hpow : ∀ n < k, 1 - q ^ (n + 1) ≠ 0)
    (ha : ∀ n < N, a - q ^ (n + 1) ≠ 0) :
    ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z ((k : ℤ) - N) =
      ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z (-N) *
        ramanujanOnePsiOneTerm (a * (q ^ N)⁻¹) q q z k := by
  have hbase (k : ℕ) : q ^ ((k : ℤ) - N) = (q ^ N)⁻¹ * q ^ k := by
    rw [zpow_sub₀ hq, zpow_natCast, zpow_natCast, div_eq_inv_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := hpow k k.lt_succ_self
    have hden : q ^ (N + 1) * q ^ ((k : ℤ) - N) = q ^ (k + 1) := by
      rw [← zpow_natCast q (N + 1), ← zpow_natCast q (k + 1), ← zpow_add₀ hq]
      congr 1
      omega
    have hrecip (hj : (k : ℤ) - N < 0) : a - q ^ (-((k : ℤ) - N)) ≠ 0 := by
      have hindex : -((k : ℤ) - N) = ((N - k - 1 + 1 : ℕ) : ℤ) := by omega
      rw [hindex, zpow_natCast]
      exact ha (N - k - 1) (by omega)
    have hstep := ramanujanOnePsiOneTerm_add_one_mul hq hz ((k : ℤ) - N)
      (fun _ ↦ by rw [hden]; exact hk) hrecip
    rw [show (k : ℤ) - N + 1 = ((k + 1 : ℕ) : ℤ) - N by omega, hden, hbase,
      ih fun n hn ↦ hpow n (hn.trans k.lt_succ_self)] at hstep
    rw [ramanujanOnePsiOneTerm_natCast_succ]
    apply (mul_left_cancel₀ hk)
    convert hstep using 1
    simp only [div_eq_mul_inv]
    linear_combination
      (ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z (-N) *
        (1 - (a * (q ^ N)⁻¹) * q ^ k) * z *
        ramanujanOnePsiOneTerm (a * (q ^ N)⁻¹) q q z k) * mul_inv_cancel₀ hk

/-- Shifting the first potentially nonzero negative term to index zero turns the specialization
`b = q^(N+1)` into the term at index `-N` times the ordinary q-binomial series with parameter
`a/q^N`, at every integer index `j`. Besides `q ≠ 0` and `z ≠ 0`, this needs the first `N`
reciprocal factors `a - q^(n+1)` and the factors `1 - q^(n+1)` below a nonnegative `j` to be
nonzero, so `q` may be a root of unity of order greater than `j`. Negative indices `j` need
neither of the latter. -/
theorem ramanujanOnePsiOneTerm_pow_succ_sub_natCast (a : K) {q z : K} (hq : q ≠ 0)
    (hz : z ≠ 0) (N : ℕ) (j : ℤ) (hpow : ∀ n < j.toNat, 1 - q ^ (n + 1) ≠ 0)
    (ha : ∀ n < N, a - q ^ (n + 1) ≠ 0) :
    ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z (j - N) =
      ramanujanOnePsiOneTerm a (q ^ (N + 1)) q z (-N) *
        ramanujanOnePsiOneTerm (a * (q ^ N)⁻¹) q q z j := by
  cases j with
  | ofNat k => exact ramanujanOnePsiOneTerm_pow_succ_natCast_sub a hq hz N k hpow ha
  | negSucc n =>
    have hleft : Int.negSucc n - (N : ℤ) = -((n + N + 1 : ℕ) : ℤ) := by omega
    have hright : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hleft, hright,
      ramanujanOnePsiOneTerm_pow_neg_natCast_eq_zero a q z (N := N + 1) (by omega) (by omega)]
    have hzero := ramanujanOnePsiOneTerm_pow_neg_natCast_eq_zero (a * (q ^ N)⁻¹) q z
      (N := 1) (n := n + 1) (by omega) (by omega)
    rw [pow_one] at hzero
    rw [hzero, mul_zero]

end TauCeti
