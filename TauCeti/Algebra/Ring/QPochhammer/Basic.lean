/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Int.MulPred
import TauCeti.Data.Nat.Triangle

/-!
# q-factorials and q-Pochhammer products

For a parameter `q` in a commutative semiring, the q-integer `[n]_q = ∑_{i < n} q ^ i` is
Mathlib's finite geometric sum; `mul_neg_geom_sum` gives `(1 - q) [n]_q = 1 - q ^ n` and
`one_geom_sum` gives `[n]_1 = n`. This file defines the two products built from it,

* the q-factorial `[n]_q! = ∏_{i = 1}^{n} [i]_q`, and
* the finite q-Pochhammer product `(x; q)_n = ∏_{i < n} (1 - x q ^ i)`,

and proves the elementary identities relating them. The polynomial identities among them involve
no division, so they hold in positive characteristic and at roots of unity, and with coefficient
ring `R[q]` and `q = X` they are identities in `R[q]`. The identities with quotients or inverses
carry the hypotheses they need, such as `(q; q)_n ≠ 0` or that `q` is a unit. In particular
`(q; q)_N = ∏_{i = 1}^{N} (1 - q ^ i)` is the factorial polynomial whose multiples define the
cyclotomic (Habiro) completion of `R[q]`.

For a unit `q` the product also extends to integer indices, by
`(a; q)_{-n} = 1 / ((1 - a q⁻¹) ⋯ (1 - a q⁻ⁿ)) = 1 / (a q⁻ⁿ; q)_n`. This is defined only on an
explicit domain, the indices for which every such factor is a unit, so the inverse of a non-unit
is never given a junk value. The integer-indexed products are the coefficients of bilateral basic
hypergeometric series and of the regular quotients `(a; q)_j / (b; q)_j` at negative `j`.

These are the asymmetric (Gaussian) conventions of basic hypergeometric series. The q-integers
here are not the symmetric quantum integers `TauCeti.qInt` (at a loop parameter) or
`TauCeti.quantumInteger`, and `TauCeti.qFactorial` is not built from them; see
`TauCeti.quantumFactorial` and `TauCeti.laurentQuantumFactorial` for the symmetric quantum
factorial.

## Main definitions

* `TauCeti.qFactorial q n`: the q-factorial `[n]_q! = ∏_{i < n} ∑_{j ≤ i} q ^ j`.
* `TauCeti.qPochhammer x q n`: the finite q-Pochhammer product `(x; q)_n`.
* `TauCeti.qPochhammerIntDomain a q`: for a unit `q`, the integers `j` at which `(a; q)_j` is
  defined, namely those for which `1 - a q ^ i` is a unit whenever `j ≤ i < 0`.
* `TauCeti.qPochhammerInt a q j hj`: the integer-indexed q-Pochhammer product `(a; q)_j` for
  `j` in that domain.

## Main results

* `TauCeti.qFactorial_base_one`: `[n]_1! = n!`.
* `TauCeti.map_qFactorial`, `TauCeti.map_qPochhammer`: both products commute with ring
  homomorphisms; `Polynomial.map_qFactorial`, `Polynomial.map_qPochhammer` and the `eval`
  versions are the coefficient-change and evaluation forms on `R[X]`.
* `TauCeti.qPochhammer_add`: concatenation, `(x; q)_{m + n} = (x; q)_m (x q ^ m; q)_n`, with
  the shift law `TauCeti.qPochhammer_succ'`: `(x; q)_{n + 1} = (1 - x) (x q; q)_n`. For `x = q`,
  `TauCeti.qPochhammer_self_mul_qPochhammer_pow_succ`: `(q; q)_m (q^{m+1}; q)_n = (q; q)_{m+n}`,
  and over a field `TauCeti.qPochhammer_pow_succ_eq_div`.
* `TauCeti.qPochhammer_eq_prod_qPochhammer_pow`: the factors sorted by exponent modulo `d`,
  `(x; q)_{d N} = ∏_{r < d} (x q ^ r; q ^ d)_N`.
* `TauCeti.mul_sum_sum_mul_pow_mul_qPochhammer`: summation by parts, a formula for `x` times the
  sum of the terms `(b_0 + ⋯ + b_n) q ^ n (x; q)_n`, and its special case
  `TauCeti.sum_range_mul_pow_mul_qPochhammer`: the telescoping sum
  `∑_{n < N} x q ^ n (x; q)_n = 1 - (x; q)_N`.
* `TauCeti.sum_range_succ_pow_div_qPochhammer`: over a field, if `(q; q)_n ≠ 0`, then
  `∑_{j ≤ n} q ^ j / (q; q)_j = 1 / (q; q)_n`.
* `TauCeti.one_sub_pow_mul_qFactorial`: `(1 - q) ^ n [n]_q! = (q; q)_n`.
* `TauCeti.qPochhammer_base_one`: at base `q = 1`, `(x; 1)_n = (1 - x) ^ n`.
* `TauCeti.qPochhammer_eq_zero_iff`: without zero divisors, `(x; q)_n = 0` exactly when
  `x q ^ i = 1` for some `i < n`.
* `TauCeti.qPochhammer_ne_zero_of_pow_ne_one`: without zero divisors, if `q ^ n = 1` and
  `x ^ n ≠ 1`, then no `(x; q)_k` vanishes.
* `TauCeti.qFactorial_base_zero`, `TauCeti.qFactorial_dvd_of_le`, `TauCeti.isUnit_qFactorial_iff`:
  `q = 0` specialization, divisibility by index, and unit characterization for `[n]_q!`.
* `TauCeti.qPochhammer_base_zero`, `TauCeti.qPochhammer_dvd_of_le`,
  `TauCeti.isUnit_qPochhammer_iff`, `TauCeti.isUnit_qPochhammer_pow_succ_iff`,
  `TauCeti.isUnit_qPochhammer_self_iff`: `q = 0` specialization,
  divisibility by index, and unit characterizations for `(x; q)_n` and `(q; q)_n`.
* `TauCeti.qPochhammer_mul_pow_inv`: reversal of the factors, `(x q ^ n; q⁻¹)_n = (x q; q)_n` for a
  unit `q`. As the value of a polynomial, `Polynomial.eval_mul_pow_qPochhammer_X_C_inv`.
* `TauCeti.qPochhammer_inv`, `TauCeti.qPochhammer_inv_self`: for units `x` and `q`,
  `(x⁻¹; q⁻¹)_n = (-1) ^ n x⁻ⁿ q^{-n(n-1)/2} (x; q)_n`, and in particular
  `(q⁻¹; q⁻¹)_n = (-1) ^ n q^{-n(n+1)/2} (q; q)_n`.
* `TauCeti.ringInverse_qPochhammer_inv_self`: the same inversion of `q` in the reciprocal of
  `(q; q)_n`.
* `TauCeti.qPochhammer_inv_pow_mul_pow_mul_qPochhammer_self`: for a unit `q`, the evaluation of
  `(q^{-N}; q)_s`, `s ≤ N`, by the products `(q; q)_N` and `(q; q)_{N-s}`, without division.
  Over a field, `TauCeti.qPochhammer_inv_pow_eq_div` is the quotient form.
* `TauCeti.prod_div_pow_sub_one_eq`: in a field, with `t = x⁻¹`,
  `∏_{j = 1}^{d} x / (x ^ j - 1) = t^{d(d-1)/2} / (t; t)_d`.
* `TauCeti.prod_pow_succ_sub_one_eq`: in a field, with `t = x⁻¹`,
  `∏_{j = 1}^{d} (x ^ j - 1) = x^{d(d+1)/2} (t; t)_d`.
* `TauCeti.qPochhammerInt_natCast`: on natural indices `(a; q)_j` is the finite product.
* `TauCeti.qPochhammerInt_neg_natCast_mul_qPochhammer`: `(a; q)_{-n} (a q⁻ⁿ; q)_n = 1`.
* `TauCeti.qPochhammerInt_add`: concatenation `(a; q)_{i + j} = (a; q)_i (a q ^ i; q)_j` for all
  integers `i`, `j` with the three products defined.
* `TauCeti.mul_qPochhammer_eq_of_add_one_mul`: if `r (i + 1) (1 - a q ^ i) = r i (1 - b q ^ i)` for
  all integers `i`, then `r (j + m) (a q ^ j; q)_m = r j (b q ^ j; q)_m`.
* `TauCeti.map_qPochhammerInt`: ring homomorphisms preserve the integer-indexed product.
* `TauCeti.mem_qPochhammerIntDomain_inv_iff`, `TauCeti.qPochhammerInt_inv`: for units `a` and `q`,
  `(a⁻¹; q⁻¹)_j` is defined exactly when `(a; q)_j` is, and then
  `(a⁻¹; q⁻¹)_j = (-a⁻¹) ^ j q⁻¹ ^ (j (j - 1) / 2) (a; q)_j`.

## References

* George Gasper, *Lecture notes for an introductory minicourse on q-series* (1995),
  equation (1.3.10).
* G. Gasper, M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and
  its Applications 96, Cambridge University Press, 2004, §1.2 and Appendix I.
* W. J. G. Ong, notes of P. Scholze's course *V5A2 – The Habiro Ring of a Number Field*, Bonn,
  winter 2024/25 (6 March 2025 version,
  https://wgabrielong.github.io/academic-writing/notes/bonn-winter-24-25/V5A2-Habiro-Rings/Habiro_Rings_Notes.pdf),
  Definition 1.1, Table 1 and Proposition 2.1.
-/

public section

open Finset

open scoped Nat

namespace TauCeti

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The q-factorial `[n]_q! = [1]_q [2]_q ⋯ [n]_q`, where `[i]_q = ∑_{j < i} q ^ j` is the
q-integer. This is the asymmetric (Gaussian) q-factorial; it is not built from the symmetric
quantum integer `TauCeti.qInt`, and `TauCeti.quantumFactorial` is the symmetric convention. -/
def qFactorial (q : R) (n : ℕ) : R :=
  ∏ i ∈ range n, ∑ j ∈ range (i + 1), q ^ j

/-- The defining product formula for the q-factorial. -/
theorem qFactorial_def (q : R) (n : ℕ) :
    qFactorial q n = ∏ i ∈ range n, ∑ j ∈ range (i + 1), q ^ j :=
  (rfl)

/-- `[0]_q! = 1`. -/
@[simp]
theorem qFactorial_zero (q : R) : qFactorial q 0 = 1 := by
  simp [qFactorial_def]

/-- `[n + 1]_q! = [n]_q! [n + 1]_q`. -/
theorem qFactorial_succ (q : R) (n : ℕ) :
    qFactorial q (n + 1) = qFactorial q n * ∑ j ∈ range (n + 1), q ^ j := by
  simp [qFactorial_def, prod_range_succ]

/-- Raising the entry `m v` of a family `m` by one, for `v ∈ s`, multiplies the product of the
q-factorials `[m b]_q!` over `b ∈ s` by the q-integer `[m v + 1]_q`. -/
theorem prod_qFactorial_add_ite {ι : Type*} [DecidableEq ι] (q : R) {s : Finset ι} {v : ι}
    (hv : v ∈ s) (m : ι → ℕ) :
    ∏ b ∈ s, qFactorial q (m b + if v = b then 1 else 0) =
      (∏ b ∈ s, qFactorial q (m b)) * ∑ j ∈ range (m v + 1), q ^ j := by
  rw [← mul_prod_erase s _ hv, ← mul_prod_erase s (fun b ↦ qFactorial q (m b)) hv,
    ite_eq_left rfl, qFactorial_succ, mul_right_comm]
  congr 2
  exact prod_congr rfl fun b hb ↦ by rw [ite_eq_right (ne_of_mem_erase hb).symm, add_zero]

/-- The q-factorial as the product `[n]_q! = ∏_{d = 1}^{n} [d]_q` over `Icc 1 n`. -/
theorem qFactorial_eq_prod_Icc (q : R) (n : ℕ) :
    qFactorial q n = ∏ d ∈ Icc 1 n, ∑ j ∈ range d, q ^ j := by
  induction n with
  | zero => simp
  | succ n ih => rw [qFactorial_succ, ih, prod_Icc_succ_top (by omega)]

/-- `[1]_q! = 1`. -/
@[simp]
theorem qFactorial_one (q : R) : qFactorial q 1 = 1 := by
  simp [qFactorial_def]

/-- At `q = 1` the q-factorial is the ordinary factorial: `[n]_1! = n!`. -/
@[simp]
theorem qFactorial_base_one (n : ℕ) : qFactorial (1 : R) n = n ! := by
  simp [qFactorial_def, ← prod_range_add_one_eq_factorial]

/-- The q-factorial commutes with ring homomorphisms. -/
@[simp]
theorem map_qFactorial {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (q : R)
    (n : ℕ) : f (qFactorial q n) = qFactorial (f q) n := by
  simp [qFactorial_def, map_prod, map_sum]

/-- Specializing the `q`-factorial at `q = 0` gives `1`. -/
@[simp] theorem qFactorial_base_zero (n : ℕ) : qFactorial (0 : R) n = 1 := by
  simp [qFactorial_def, zero_geom_sum]

/-- If `m ≤ n`, then `[m]_q!` divides `[n]_q!`. -/
theorem qFactorial_dvd_of_le (q : R) {m n : ℕ} (h : m ≤ n) :
    qFactorial q m ∣ qFactorial q n := by
  rw [qFactorial_def, qFactorial_def]
  exact prod_dvd_prod_of_subset _ _ _ (range_mono h)

/-- `[n]_q!` is a unit if and only if `[k]_q` is a unit for all `1 ≤ k ≤ n`. -/
theorem isUnit_qFactorial_iff (q : R) (n : ℕ) :
    IsUnit (qFactorial q n) ↔ ∀ k < n, IsUnit (∑ j ∈ range (k + 1), q ^ j) := by
  simp [qFactorial_def, IsUnit.prod_iff]

end CommSemiring

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The finite q-Pochhammer product `(x; q)_n = (1 - x) (1 - x q) ⋯ (1 - x q ^ (n - 1))` with
base `q`. -/
def qPochhammer (x q : R) (n : ℕ) : R :=
  ∏ i ∈ range n, (1 - x * q ^ i)

/-- The defining product formula for the finite q-Pochhammer product. -/
theorem qPochhammer_def (x q : R) (n : ℕ) :
    qPochhammer x q n = ∏ i ∈ range n, (1 - x * q ^ i) :=
  (rfl)

/-- The empty q-Pochhammer product is one: `(x; q)_0 = 1`. -/
@[simp]
theorem qPochhammer_zero (x q : R) : qPochhammer x q 0 = 1 := by
  simp [qPochhammer_def]

/-- `(x; q)_1 = 1 - x`. -/
@[simp]
theorem qPochhammer_one (x q : R) : qPochhammer x q 1 = 1 - x := by
  simp [qPochhammer_def]

/-- Splitting off the last factor: `(x; q)_{n + 1} = (x; q)_n (1 - x q ^ n)`. -/
theorem qPochhammer_succ (x q : R) (n : ℕ) :
    qPochhammer x q (n + 1) = qPochhammer x q n * (1 - x * q ^ n) := by
  simp [qPochhammer_def, prod_range_succ]

/-- **Summation by parts for q-Pochhammer products.** With the partial sums `s_n = ∑_{m ≤ n} b_m`,
`x ∑_{n < N} s_n q ^ n (x; q)_n = ∑_{n < N} b_n (x; q)_n - (∑_{n < N} b_n) (x; q)_N`, since
`x q ^ n (x; q)_n = (x; q)_n - (x; q)_{n + 1}`. -/
theorem mul_sum_sum_mul_pow_mul_qPochhammer (x q : R) (b : ℕ → R) (N : ℕ) :
    x * ∑ n ∈ range N, (∑ m ∈ range (n + 1), b m) * q ^ n * qPochhammer x q n =
      ∑ n ∈ range N, b n * qPochhammer x q n - (∑ n ∈ range N, b n) * qPochhammer x q N := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [sum_range_succ _ N, mul_add, ih, qPochhammer_succ]
    ring

/-- Telescoping sum of q-Pochhammer products: `∑_{n < N} x q ^ n (x; q)_n = 1 - (x; q)_N`. This is
`TauCeti.mul_sum_sum_mul_pow_mul_qPochhammer` for the coefficients `1, 0, 0, …`. -/
theorem sum_range_mul_pow_mul_qPochhammer (x q : R) (N : ℕ) :
    ∑ n ∈ range N, x * q ^ n * qPochhammer x q n = 1 - qPochhammer x q N := by
  cases N with
  | zero => simp
  | succ N =>
    simpa [mul_add, mul_sum, mul_assoc, sum_range_succ'] using
      mul_sum_sum_mul_pow_mul_qPochhammer x q (Pi.single 0 1) (N + 1)

/-- Concatenation of q-Pochhammer products: `(x; q)_{m + n} = (x; q)_m (x q ^ m; q)_n`. -/
theorem qPochhammer_add (x q : R) (m n : ℕ) :
    qPochhammer x q (m + n) = qPochhammer x q m * qPochhammer (x * q ^ m) q n := by
  simp [qPochhammer_def, prod_range_add, pow_add, mul_assoc]

/-- Concatenation for `(q; q)`: `(q; q)_m (q ^ (m + 1); q)_n = (q; q)_{m + n}`. -/
theorem qPochhammer_self_mul_qPochhammer_pow_succ (q : R) (m n : ℕ) :
    qPochhammer q q m * qPochhammer (q ^ (m + 1)) q n = qPochhammer q q (m + n) := by
  rw [qPochhammer_add, pow_succ']

/-- Cancelling a unit prefix of a q-Pochhammer product leaves the shifted tail. -/
theorem qPochhammer_add_mul_inv (x q : R) (m n : ℕ) (u : Rˣ)
    (hu : (u : R) = qPochhammer x q m) :
    qPochhammer x q (m + n) * ↑(u⁻¹) = qPochhammer (x * q ^ m) q n := by
  rw [Units.mul_inv_eq_iff_eq_mul, hu, qPochhammer_add, mul_comm]

/-- The shift law, splitting off the first factor: `(x; q)_{n + 1} = (1 - x) (x q; q)_n`. -/
theorem qPochhammer_succ' (x q : R) (n : ℕ) :
    qPochhammer x q (n + 1) = (1 - x) * qPochhammer (x * q) q n := by
  rw [add_comm, qPochhammer_add, qPochhammer_one, pow_one]

/-- With `x = 0` every factor is one: `(0; q)_n = 1`. -/
@[simp]
theorem qPochhammer_zero_left (q : R) (n : ℕ) : qPochhammer 0 q n = 1 := by
  simp [qPochhammer_def]

/-- With `x = 1`, the first factor of every nonempty q-Pochhammer product vanishes. -/
@[simp]
theorem qPochhammer_one_left (q : R) (n : ℕ) : qPochhammer 1 q (n + 1) = 0 := by
  rw [qPochhammer_succ']
  simp

/-- At `q = 1` the q-Pochhammer product is a power: `(x; 1)_n = (1 - x) ^ n`. -/
@[simp]
theorem qPochhammer_base_one (x : R) (n : ℕ) : qPochhammer x 1 n = (1 - x) ^ n := by
  simp [qPochhammer_def]

/-- `(q; q)_n = ∏_{i = 1}^{n} (1 - q ^ i)`, the form in which `(q; q)_n` is the factorial
polynomial. -/
theorem qPochhammer_self (q : R) (n : ℕ) :
    qPochhammer q q n = ∏ i ∈ range n, (1 - q ^ (i + 1)) := by
  simp [qPochhammer_def, pow_succ']

/-- Grouping the factors of `(x; q)_{d N}` by exponent modulo `d` gives `d` products of length `N`
with common base `q ^ d`: `(x; q)_{d N} = ∏_{r < d} (x q ^ r; q ^ d)_N`. -/
theorem qPochhammer_eq_prod_qPochhammer_pow (x q : R) (d N : ℕ) :
    qPochhammer x q (d * N) = ∏ r ∈ range d, qPochhammer (x * q ^ r) (q ^ d) N := by
  simp only [qPochhammer_def, prod_range_mul_eq_prod_prod]
  rw [prod_comm]
  exact prod_congr rfl fun r _ ↦ prod_congr rfl fun j _ ↦ by ring

/-- Grouping the factors of `(q; q)_{d*N}` by exponent modulo `d` gives `d` products
of length `N` with common base `q ^ d`. -/
theorem prod_qPochhammer_progressions (q : R) (d N : ℕ) :
    (∏ r ∈ range d, qPochhammer (q ^ (r + 1)) (q ^ d) N) =
      qPochhammer q q (d * N) := by
  simp only [qPochhammer_eq_prod_qPochhammer_pow, pow_succ']

/-- The factors of `(a q; q)_n` use the powers of `q` from `1` through `n`. -/
theorem qPochhammer_mul_eq_prod_Icc (a q : R) (n : ℕ) :
    qPochhammer (a * q) q n = ∏ i ∈ Icc 1 n, (1 - a * q ^ i) := by
  rw [qPochhammer_def, ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1, pow_succ', mul_assoc]

/-- The finite q-Pochhammer product commutes with ring homomorphisms. -/
@[simp]
theorem map_qPochhammer {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (x q : R)
    (n : ℕ) : f (qPochhammer x q n) = qPochhammer (f x) (f q) n := by
  simp [qPochhammer_def, map_prod]

/-- The q-factorial and the q-Pochhammer product are related by
`(1 - q) ^ n [n]_q! = (q; q)_n`. -/
theorem one_sub_pow_mul_qFactorial (q : R) (n : ℕ) :
    (1 - q) ^ n * qFactorial q n = qPochhammer q q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qFactorial_succ, qPochhammer_succ, ← ih, ← pow_succ', ← mul_neg_geom_sum]
    ring

/-- A q-Pochhammer product vanishes as soon as one of its factors does: if `x q ^ i = 1` for
some `i < n`, then `(x; q)_n = 0`. -/
theorem qPochhammer_eq_zero_of_mul_pow_eq_one {x q : R} {n i : ℕ} (hi : i < n)
    (h : x * q ^ i = 1) : qPochhammer x q n = 0 :=
  prod_eq_zero (mem_range.mpr hi) (by rw [h, sub_self])

/-- Without zero divisors, `(x; q)_n = 0` exactly when `x q ^ i = 1` for some `i < n`. -/
theorem qPochhammer_eq_zero_iff [NoZeroDivisors R] [Nontrivial R] {x q : R} {n : ℕ} :
    qPochhammer x q n = 0 ↔ ∃ i < n, x * q ^ i = 1 := by
  simp [qPochhammer_def, prod_eq_zero_iff, sub_eq_zero, eq_comm (a := (1 : R))]

/-- If `q ^ n = 1` and `x ^ n ≠ 1`, no q-Pochhammer product `(x; q)_k` vanishes in a ring without
zero divisors. -/
theorem qPochhammer_ne_zero_of_pow_ne_one [NoZeroDivisors R] {x q : R} {n : ℕ} (hq : q ^ n = 1)
    (hx : x ^ n ≠ 1) (k : ℕ) : qPochhammer x q k ≠ 0 := by
  have : Nontrivial R := nontrivial_of_ne _ _ hx
  rw [Ne, qPochhammer_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  refine hx ?_
  calc x ^ n = (q ^ n) ^ i * x ^ n := by rw [hq, one_pow, one_mul]
    _ = (x * q ^ i) ^ n := by ring
    _ = 1 := by rw [hi, one_pow]

/-- The inverse-parameter formula: for units `x` and `q`,
`(x⁻¹; q⁻¹)_n = (-1) ^ n x⁻ⁿ q^{-n(n-1)/2} (x; q)_n`. -/
theorem qPochhammer_inv (x q : Rˣ) (n : ℕ) :
    qPochhammer (↑x⁻¹ : R) ↑q⁻¹ n =
      (-1) ^ n * (↑x⁻¹ : R) ^ n * (↑q⁻¹ : R) ^ (n * (n - 1) / 2) * qPochhammer (x : R) q n := by
  -- Each factor is `1 - x⁻¹ q⁻ⁱ = (-1) x⁻¹ q⁻ⁱ (1 - x qⁱ)`.
  have hfactor (i : ℕ) :
      1 - (↑x⁻¹ : R) * ↑q⁻¹ ^ i = -1 * ↑x⁻¹ * ↑q⁻¹ ^ i * (1 - x * q ^ i) := by
    have hx : (↑x⁻¹ : R) * x = 1 := x.inv_mul
    have hq : (↑q⁻¹ : R) ^ i * q ^ i = 1 := by rw [← mul_pow, q.inv_mul, one_pow]
    linear_combination -((↑q⁻¹ : R) ^ i * q ^ i) * hx - hq
  simp only [qPochhammer_def, hfactor, prod_mul_distrib, prod_const, card_range]
  rw [prod_pow_eq_pow_sum (range n) (fun i ↦ i), sum_range_id]

/-- The inverse-parameter formula for `(q; q)_n`: for a unit `q`,
`(q⁻¹; q⁻¹)_n = (-1) ^ n q^{-n(n+1)/2} (q; q)_n`. -/
theorem qPochhammer_inv_self (q : Rˣ) (n : ℕ) :
    qPochhammer (↑q⁻¹ : R) ↑q⁻¹ n =
      (-1) ^ n * (↑q⁻¹ : R) ^ (n * (n + 1) / 2) * qPochhammer (q : R) q n := by
  rw [qPochhammer_inv, Nat.mul_succ_div_two_eq_add_mul_sub_one_div_two, pow_add,
    mul_assoc ((-1 : R) ^ n)]

/-- Inversion of the parameters in the reciprocal of `(x; q)_n`: for units `x` and `q`,
`((x⁻¹; q⁻¹)_n)⁻¹ʳ = (-1) ^ n x ^ n q ^ (n (n - 1) / 2) ((x; q)_n)⁻¹ʳ`. -/
theorem ringInverse_qPochhammer_inv (x q : Rˣ) (n : ℕ) :
    Ring.inverse (qPochhammer (↑x⁻¹ : R) ↑q⁻¹ n) =
      (-1) ^ n * (x : R) ^ n * (q : R) ^ (n * (n - 1) / 2) *
        Ring.inverse (qPochhammer (x : R) q n) := by
  have hu : (-1) ^ n * (↑x⁻¹ : R) ^ n * (↑q⁻¹ : R) ^ (n * (n - 1) / 2) =
      (((-1) ^ n * x ^ n * q ^ (n * (n - 1) / 2))⁻¹ : Rˣ) := by
    simp [mul_comm, mul_left_comm, mul_assoc, ← inv_pow]
  rw [qPochhammer_inv, hu, Ring.inverse_mul (Or.inl (Units.isUnit _)), Ring.inverse_unit]
  simp [mul_comm]

/-- Inversion of the parameter in the reciprocal of `(q; q)_n`: for a unit `q`,
`((q⁻¹; q⁻¹)_n)⁻¹ʳ = (-1) ^ n q ^ (n (n + 1) / 2) ((q; q)_n)⁻¹ʳ`. -/
theorem ringInverse_qPochhammer_inv_self (q : Rˣ) (n : ℕ) :
    Ring.inverse (qPochhammer (↑q⁻¹ : R) ↑q⁻¹ n) =
      (-1) ^ n * (q : R) ^ (n * (n + 1) / 2) * Ring.inverse (qPochhammer (q : R) q n) := by
  rw [ringInverse_qPochhammer_inv, Nat.mul_succ_div_two_eq_add_mul_sub_one_div_two, pow_add,
    mul_assoc ((-1 : R) ^ n)]

/-- Reversal of the factors: `(x q ^ n; q⁻¹)_n = (x q; q)_n` for a unit `q`. Both products have the
factors `1 - x q ^ i` with `1 ≤ i ≤ n`. -/
theorem qPochhammer_mul_pow_inv (x : R) (q : Rˣ) (n : ℕ) :
    qPochhammer (x * (q : R) ^ n) ↑q⁻¹ n = qPochhammer (x * q) q n := by
  rw [qPochhammer_def, qPochhammer_def, ← prod_range_reflect]
  refine prod_congr rfl fun i hi ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
  have h : (q : R) ^ d * (↑q⁻¹ : R) ^ d = 1 := by rw [← mul_pow, q.mul_inv, one_pow]
  rw [show i + d + 1 - 1 - i = d by lia]
  linear_combination -(x * (q : R) ^ (i + 1)) * h

/-- The q-Pochhammer product at a negative power of its base, as in a terminating basic
hypergeometric series: for a unit `q`,
`(q^{-(r+s)}; q)_s q^{s(r+s)} (q; q)_r = (-1) ^ s q^{s(s-1)/2} (q; q)_{r+s}`. -/
theorem qPochhammer_inv_pow_mul_pow_mul_qPochhammer_self (q : Rˣ) (r s : ℕ) :
    qPochhammer ((↑q⁻¹ : R) ^ (r + s)) q s * (q : R) ^ (s * (r + s)) * qPochhammer (q : R) q r =
      (-1) ^ s * (q : R) ^ (s * (s - 1) / 2) * qPochhammer (q : R) q (r + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h₁ : (↑q⁻¹ : R) ^ (r + s + 1) * q = ↑q⁻¹ ^ (r + s) := by
      rw [pow_succ, mul_assoc, q.inv_mul, mul_one]
    have h₂ : (1 - (↑q⁻¹ : R) ^ (r + s + 1)) * q ^ (r + s + 1) = -(1 - q * q ^ (r + s)) := by
      rw [sub_mul, ← mul_pow, q.inv_mul]
      ring
    rw [← add_assoc, qPochhammer_succ', h₁, qPochhammer_succ _ _ (r + s), Nat.triangle_succ]
    linear_combination
      (q : R) ^ s * (qPochhammer ((↑q⁻¹ : R) ^ (r + s)) q s * (q : R) ^ (s * (r + s)) *
        qPochhammer (q : R) q r) * h₂ - (1 - (q : R) * q ^ (r + s)) * (q : R) ^ s * ih

/-- At `q = 0`, `(x; 0)_{n + 1} = 1 - x`. -/
@[simp]
theorem qPochhammer_base_zero_succ (x : R) (n : ℕ) : qPochhammer x (0 : R) (n + 1) = 1 - x := by
  simp [qPochhammer_succ']

/-- At `q = 0` and `n ≠ 0`, `(x; 0)_n = 1 - x`. -/
theorem qPochhammer_base_zero (x : R) {n : ℕ} (hn : n ≠ 0) : qPochhammer x (0 : R) n = 1 - x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact qPochhammer_base_zero_succ x k

/-- If `m ≤ n`, then `(x; q)_m` divides `(x; q)_n`. -/
theorem qPochhammer_dvd_of_le (x q : R) {m n : ℕ} (h : m ≤ n) :
    qPochhammer x q m ∣ qPochhammer x q n := by
  rw [qPochhammer_def, qPochhammer_def]
  exact prod_dvd_prod_of_subset _ _ _ (range_mono h)

/-- `(x; q)_n` is a unit if and only if each factor `1 - x q ^ i` (`i < n`) is a unit. -/
theorem isUnit_qPochhammer_iff (x q : R) (n : ℕ) :
    IsUnit (qPochhammer x q n) ↔ ∀ i < n, IsUnit (1 - x * q ^ i) := by
  simp [qPochhammer_def, IsUnit.prod_iff]

/-- `(q ^ (m + 1); q)_n` is a unit if and only if each `1 - q ^ (m + i + 1)` (`i < n`) is a unit. -/
theorem isUnit_qPochhammer_pow_succ_iff (q : R) (m n : ℕ) :
    IsUnit (qPochhammer (q ^ (m + 1)) q n) ↔ ∀ i < n, IsUnit (1 - q ^ (m + i + 1)) := by
  simp only [isUnit_qPochhammer_iff, ← pow_add, add_right_comm]

/-- `(q; q)_n` is a unit if and only if each `1 - q ^ (i + 1)` (`i < n`) is a unit. -/
theorem isUnit_qPochhammer_self_iff (q : R) (n : ℕ) :
    IsUnit (qPochhammer q q n) ↔ ∀ i < n, IsUnit (1 - q ^ (i + 1)) := by
  simpa using isUnit_qPochhammer_pow_succ_iff q 0 n

end CommRing

section Field

variable {K : Type*} [Field K]

/-- A q-Pochhammer product starting at a positive power of its base, as a quotient:
`(q ^ (m + 1); q)_n = (q; q)_{m + n} / (q; q)_m` if `(q; q)_m ≠ 0`. -/
theorem qPochhammer_pow_succ_eq_div {q : K} {m : ℕ} (hm : qPochhammer q q m ≠ 0) (n : ℕ) :
    qPochhammer (q ^ (m + 1)) q n = qPochhammer q q (m + n) / qPochhammer q q m := by
  rw [eq_div_iff hm, mul_comm, qPochhammer_self_mul_qPochhammer_pow_succ]

/-- A q-Pochhammer product starting at a negative power of its base, as a quotient: for `k ≤ n`,
`(q⁻ⁿ; q)_k = (-1) ^ k q^{k(k-1)/2} (q; q)_n / (q^{kn} (q; q)_{n-k})` if `q ≠ 0` and
`(q; q)_{n-k} ≠ 0`. -/
theorem qPochhammer_inv_pow_eq_div {q : K} (hq : q ≠ 0) {n k : ℕ} (h : k ≤ n)
    (hnk : qPochhammer q q (n - k) ≠ 0) :
    qPochhammer (q ^ n)⁻¹ q k = (-1) ^ k * q ^ (k * (k - 1) / 2) * qPochhammer q q n /
      (q ^ (k * n) * qPochhammer q q (n - k)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.add_sub_cancel] at hnk ⊢
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hq) hnk), ← mul_assoc, ← inv_pow]
  simpa using qPochhammer_inv_pow_mul_pow_mul_qPochhammer_self (Units.mk0 q hq) r k

/-- With `t = x⁻¹`, `x / (x ^ (j + 1) - 1) = tʲ / (1 - t tʲ)`; when `x ^ (j + 1) = 1` both sides
are `0`. -/
theorem div_pow_succ_sub_one_eq {x : K} (hx : x ≠ 0) (j : ℕ) :
    x / (x ^ (j + 1) - 1) = x⁻¹ ^ j / (1 - x⁻¹ * x⁻¹ ^ j) := by
  rw [← pow_succ']
  simp only [inv_pow]
  rcases eq_or_ne (x ^ (j + 1)) 1 with h | h
  · simp [h]
  · have h1 : x ^ (j + 1) - 1 ≠ 0 := sub_ne_zero.mpr h
    field_simp
    ring

/-- With `t = x⁻¹`, `∏_{j = 1}^{d} x / (x ^ j - 1) = t^{d(d-1)/2} / (t; t)_d`. -/
theorem prod_div_pow_sub_one_eq {x : K} (hx : x ≠ 0) (d : ℕ) :
    ∏ j ∈ range d, x / (x ^ (j + 1) - 1) = x⁻¹ ^ d.choose 2 / qPochhammer x⁻¹ x⁻¹ d := by
  rw [prod_congr rfl fun j _ ↦ div_pow_succ_sub_one_eq hx j, prod_div_distrib, prod_pow_eq_pow_sum,
    sum_range_id, Nat.choose_two_right, qPochhammer_def]

/-- With `t = x⁻¹`, `∏_{j = 1}^{d} (x ^ j - 1) = x^{d(d-1)/2 + d} (t; t)_d`. -/
theorem prod_pow_succ_sub_one_eq {x : K} (hx : x ≠ 0) (d : ℕ) :
    ∏ j ∈ range d, (x ^ (j + 1) - 1) = x ^ (d.choose 2 + d) * qPochhammer x⁻¹ x⁻¹ d := by
  have hsum : ∑ j ∈ range d, (j + 1) = d.choose 2 + d := by
    simp [sum_add_distrib, sum_range_id, Nat.choose_two_right]
  rw [prod_pow_sub_one hx (range d) (· + 1), hsum]
  simp only [qPochhammer_self, inv_pow]

/-- The partial sums of the terms `q ^ j / (q; q)_j` are the reciprocal products:
`∑_{j ≤ n} q ^ j / (q; q)_j = 1 / (q; q)_n`, as long as `(q; q)_n` does not vanish. -/
theorem sum_range_succ_pow_div_qPochhammer {q : K} {n : ℕ} (hn : qPochhammer q q n ≠ 0) :
    ∑ j ∈ range (n + 1), q ^ j / qPochhammer q q j = (qPochhammer q q n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := qPochhammer_succ q q n
    rw [← pow_succ'] at h
    rw [h, mul_ne_zero_iff] at hn
    obtain ⟨hn, hq⟩ := hn
    rw [sum_range_succ, ih hn, h]
    field_simp
    ring

/-- Reversing a shifted finite quotient removes negative powers of the base. In particular,
this identity does not divide by either parameter. -/
theorem qPochhammer_div_qPochhammer_mul_inv_pow (a b : K) {q : K} (hq : q ≠ 0) (n : ℕ) :
    qPochhammer (b * (q ^ n)⁻¹) q n / qPochhammer (a * (q ^ n)⁻¹) q n =
      ∏ r ∈ range n, (b - q ^ (r + 1)) / (a - q ^ (r + 1)) := by
  rw [qPochhammer_def, qPochhammer_def, ← prod_div_distrib, ← prod_range_reflect]
  refine prod_congr rfl fun r hr ↦ ?_
  have hrn : r + 1 ≤ n := mem_range.mp hr
  have hp : q ^ n = q ^ (n - 1 - r) * q ^ (r + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  have hfactor (c : K) :
      1 - c * (q ^ (n - 1 - r) * q ^ (r + 1))⁻¹ * q ^ (n - 1 - r) =
        (q ^ (r + 1) - c) / q ^ (r + 1) := by
    field_simp [hq]
  rw [hfactor, hfactor, div_div_div_cancel_right₀ (pow_ne_zero _ hq)]
  rw [← neg_sub b (q ^ (r + 1)), ← neg_sub a (q ^ (r + 1)), neg_div_neg_eq]

end Field

/-! ### Integer-indexed q-Pochhammer products

For a unit `q`, the finite product extends to negative indices by
`(a; q)_{-n} = 1 / ((1 - a q⁻¹) (1 - a q⁻²) ⋯ (1 - a q⁻ⁿ))`, the reciprocal of
`(a q⁻ⁿ; q)_n`. This is defined only when every displayed factor is a unit; the domain is kept
explicit, so no inverse of a non-unit is ever assigned a value. -/

section Int

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The domain of the integer-indexed q-Pochhammer product `(a; q)_j` for a unit `q`: the
integers `j` such that every factor `1 - a q ^ i` with `j ≤ i < 0` is a unit. Every `j ≥ 0` lies
in it. -/
def qPochhammerIntDomain (a : R) (q : Rˣ) : Set ℤ :=
  {j | ∀ i : ℤ, j ≤ i → i < 0 → IsUnit (1 - a * ↑(q ^ i))}

/-- Membership in the domain of `(a; q)_j`, unfolded. -/
theorem mem_qPochhammerIntDomain {a : R} {q : Rˣ} {j : ℤ} :
    j ∈ qPochhammerIntDomain a q ↔ ∀ i : ℤ, j ≤ i → i < 0 → IsUnit (1 - a * ↑(q ^ i)) :=
  Iff.rfl

/-- Every nonnegative index lies in the domain of the integer-indexed q-Pochhammer product. -/
@[simp]
theorem mem_qPochhammerIntDomain_of_nonneg {a : R} {q : Rˣ} {j : ℤ} (hj : 0 ≤ j) :
    j ∈ qPochhammerIntDomain a q :=
  fun _ hi hi₀ ↦ absurd (hj.trans hi) hi₀.not_ge

/-- Every natural index lies in the domain of the integer-indexed q-Pochhammer product. -/
theorem natCast_mem_qPochhammerIntDomain (a : R) (q : Rˣ) (n : ℕ) :
    (n : ℤ) ∈ qPochhammerIntDomain a q :=
  mem_qPochhammerIntDomain_of_nonneg n.cast_nonneg

/-- The domain of the integer-indexed q-Pochhammer product is closed upwards. -/
theorem mem_qPochhammerIntDomain_of_le {a : R} {q : Rˣ} {j k : ℤ} (hjk : j ≤ k)
    (hj : j ∈ qPochhammerIntDomain a q) : k ∈ qPochhammerIntDomain a q :=
  fun i hi hi₀ ↦ hj i (hjk.trans hi) hi₀

/-- `(↑(q ^ j) : R) * ↑q ^ m = ↑(q ^ (j + m))` for a unit `q`. -/
private theorem val_zpow_mul_pow (q : Rˣ) (j : ℤ) (m : ℕ) :
    (↑(q ^ j) : R) * ↑q ^ m = ↑(q ^ (j + m)) := by
  rw [zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]

/-- An index `j` lies in the domain of `(a; q)_j` exactly when `(a q ^ j; q)_{-j}` is a unit,
where `-j` is truncated at zero; for `j = -n` this is the denominator `(a q⁻ⁿ; q)_n`. -/
theorem mem_qPochhammerIntDomain_iff_isUnit {a : R} {q : Rˣ} {j : ℤ} :
    j ∈ qPochhammerIntDomain a q ↔ IsUnit (qPochhammer (a * ↑(q ^ j)) q (-j).toNat) := by
  simp only [mem_qPochhammerIntDomain, qPochhammer_def, IsUnit.prod_iff, mem_range, mul_assoc,
    val_zpow_mul_pow]
  refine ⟨fun h m hm ↦ h _ (by omega) (by omega), fun h i hji hi ↦ ?_⟩
  have := h (i - j).toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this

/-- `-n` lies in the domain of `(a; q)_{-n}` exactly when `(a q⁻ⁿ; q)_n` is a unit. -/
theorem neg_natCast_mem_qPochhammerIntDomain_iff {a : R} {q : Rˣ} {n : ℕ} :
    -(n : ℤ) ∈ qPochhammerIntDomain a q ↔ IsUnit (qPochhammer (a * ↑(q ^ (-(n : ℤ)))) q n) := by
  rw [mem_qPochhammerIntDomain_iff_isUnit, neg_neg, Int.toNat_natCast]

/-- The **integer-indexed q-Pochhammer product** `(a; q)_j` for a unit `q` and an index `j` in
its domain. For `j ≥ 0` it is the finite product `(a; q)_j`; for `j = -n < 0` it is
`1 / ((1 - a q⁻¹) ⋯ (1 - a q⁻ⁿ)) = 1 / (a q⁻ⁿ; q)_n`, the inverse of a unit. -/
noncomputable def qPochhammerInt (a : R) (q : Rˣ) (j : ℤ) (hj : j ∈ qPochhammerIntDomain a q) :
    R :=
  if 0 ≤ j then qPochhammer a q j.toNat
  else ↑(mem_qPochhammerIntDomain_iff_isUnit.mp hj).unit⁻¹

variable {a : R} {q : Rˣ}

/-- For a nonnegative index the integer-indexed product is the finite product. -/
theorem qPochhammerInt_of_nonneg {j : ℤ} (hj₀ : 0 ≤ j) (hj : j ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q j hj = qPochhammer a q j.toNat :=
  ite_eq_left hj₀

/-- On natural indices the integer-indexed product agrees with the finite product. -/
@[simp]
theorem qPochhammerInt_natCast (n : ℕ) (hn : (n : ℤ) ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q n hn = qPochhammer a q n := by
  rw [qPochhammerInt_of_nonneg n.cast_nonneg, Int.toNat_natCast]

/-- `(a; q)_0 = 1`, for every `a`. -/
theorem qPochhammerInt_zero (h : (0 : ℤ) ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q 0 h = 1 :=
  qPochhammerInt_natCast 0 h

/-- `(a; q)_1 = 1 - a`. -/
theorem qPochhammerInt_one (h : (1 : ℤ) ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q 1 h = 1 - a := by
  simpa using qPochhammerInt_natCast 1 h

/-- At a numeral index the integer-indexed product is the finite product. -/
@[simp]
theorem qPochhammerInt_ofNat (n : ℕ)
    (h : (ofNat(n) : ℤ) ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q ofNat(n) h = qPochhammer a q ofNat(n) :=
  qPochhammerInt_natCast n h

/-- For `j ≤ 0`, `(a; q)_j (a q ^ j; q)_{-j} = 1`: a nonpositive-index product is the inverse of
the finite product `(a q ^ j; q)_{-j}`. -/
theorem qPochhammerInt_mul_qPochhammer_of_nonpos {j : ℤ} (hj₀ : j ≤ 0)
    (hj : j ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q j hj * qPochhammer (a * ↑(q ^ j)) q (-j).toNat = 1 := by
  rcases hj₀.lt_or_eq with hj₀ | rfl
  · rw [qPochhammerInt, ite_eq_right hj₀.not_ge, IsUnit.val_inv_mul]
  · simp

/-- `(a; q)_{-n} (a q⁻ⁿ; q)_n = 1`. -/
theorem qPochhammerInt_neg_natCast_mul_qPochhammer (n : ℕ)
    (hn : -(n : ℤ) ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q (-n) hn * qPochhammer (a * ↑(q ^ (-(n : ℤ)))) q n = 1 := by
  simpa using qPochhammerInt_mul_qPochhammer_of_nonpos (by omega) hn

/-- The value of the integer-indexed product at a negative index:
`(a; q)_{-n} = Ring.inverse ((a q⁻ⁿ; q)_n)`, the inverse of a unit on the domain. -/
theorem qPochhammerInt_neg_natCast (n : ℕ) (hn : -(n : ℤ) ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q (-n) hn = Ring.inverse (qPochhammer (a * ↑(q ^ (-(n : ℤ)))) q n) := by
  rw [← one_mul (Ring.inverse _),
    Ring.eq_mul_inverse_iff_mul_eq _ _ _ (neg_natCast_mem_qPochhammerIntDomain_iff.mp hn)]
  exact qPochhammerInt_neg_natCast_mul_qPochhammer n hn

/-- `(a; q)_j (a q ^ j; q)_N = (a; q)_{j + N}` when `j + N ≥ 0`. -/
private theorem qPochhammerInt_mul_qPochhammer_of_nonneg {j : ℤ}
    (hj : j ∈ qPochhammerIntDomain a q) (N : ℕ) (hjN : 0 ≤ j + N) :
    qPochhammerInt a q j hj * qPochhammer (a * ↑(q ^ j)) q N = qPochhammer a q (j + N).toNat := by
  rcases le_or_gt 0 j with hj₀ | hj₀
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hj₀
    rw [qPochhammerInt_natCast, zpow_natCast, Units.val_pow_eq_pow_val, ← qPochhammer_add,
      ← Nat.cast_add, Int.toNat_natCast]
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hj₀.le
    obtain ⟨k, rfl⟩ : ∃ k, N = n + k := ⟨N - n, by omega⟩
    have hshift : a * ↑(q ^ (-(n : ℤ))) * ↑q ^ n = a := by
      rw [mul_assoc, val_zpow_mul_pow, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    rw [qPochhammer_add, ← mul_assoc, qPochhammerInt_neg_natCast_mul_qPochhammer, one_mul, hshift,
      show (-(n : ℤ) + ↑(n + k)).toNat = k by omega]

/-- **Concatenation with a natural second index**: `(a; q)_{i + N} = (a; q)_i (a q ^ i; q)_N`
for every integer `i` and natural `N` with both products defined. -/
theorem qPochhammerInt_add_natCast {i : ℤ} (N : ℕ) (hi : i ∈ qPochhammerIntDomain a q)
    (hiN : i + N ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q (i + N) hiN = qPochhammerInt a q i hi * qPochhammer (a * ↑(q ^ i)) q N := by
  rcases le_or_gt 0 (i + N) with h₀ | h₀
  · rw [qPochhammerInt_of_nonneg h₀, qPochhammerInt_mul_qPochhammer_of_nonneg hi N h₀]
  · -- Both sides are left inverses of the unit `(a q ^ (i + N); q)_{-(i + N)}`.
    refine (mem_qPochhammerIntDomain_iff_isUnit.mp hiN).mul_left_inj.mp ?_
    have hshift : a * ↑(q ^ i) * ↑q ^ N = a * ↑(q ^ (i + N)) := by
      rw [mul_assoc, val_zpow_mul_pow]
    have hlen : N + (-(i + N)).toNat = (-i).toNat := by omega
    rw [qPochhammerInt_mul_qPochhammer_of_nonpos h₀.le, mul_assoc, ← hshift, ← qPochhammer_add,
      hlen, qPochhammerInt_mul_qPochhammer_of_nonpos (by omega)]

/-- The recursion `(a; q)_{j + 1} = (a; q)_j (1 - a q ^ j)`, for every integer `j` with both
products defined. -/
theorem qPochhammerInt_add_one {j : ℤ} (hj : j ∈ qPochhammerIntDomain a q)
    (hj₁ : j + 1 ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q (j + 1) hj₁ = qPochhammerInt a q j hj * (1 - a * ↑(q ^ j)) := by
  simpa using qPochhammerInt_add_natCast 1 hj (by simpa using hj₁)

/-- If `q ^ n = 1`, shifting a parameter by an integer power of `q` does not change its `n`-th
power: `(a q ^ j) ^ n = a ^ n`. -/
theorem mul_zpow_pow_eq_pow_of_pow_eq_one {n : ℕ} (hq : (q : R) ^ n = 1) (j : ℤ) :
    (a * ↑(q ^ j)) ^ n = a ^ n := by
  have hqn : q ^ n = 1 := Units.ext (by simpa using hq)
  have hqj : (q ^ j) ^ n = 1 := by rw [← zpow_natCast, zpow_comm, zpow_natCast, hqn, one_zpow]
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hqj, Units.val_one, mul_one]

/-- If `r (i + 1) (1 - a q ^ i) = r i (1 - b q ^ i)` for every integer `i`, then
`r (j + m) (a q ^ j; q)_m = r j (b q ^ j; q)_m` for every integer `j` and natural `m`. -/
theorem mul_qPochhammer_eq_of_add_one_mul {b : R} {r : ℤ → R}
    (h : ∀ i : ℤ, r (i + 1) * (1 - a * ↑(q ^ i)) = r i * (1 - b * ↑(q ^ i))) (j : ℤ) (m : ℕ) :
    r (j + m) * qPochhammer (a * ↑(q ^ j)) q m = r j * qPochhammer (b * ↑(q ^ j)) q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPochhammer_succ, qPochhammer_succ, mul_assoc a, mul_assoc b, val_zpow_mul_pow,
      Nat.cast_succ, ← add_assoc]
    calc r (j + m + 1) * (qPochhammer (a * ↑(q ^ j)) q m * (1 - a * ↑(q ^ (j + m))))
        = qPochhammer (a * ↑(q ^ j)) q m * (r (j + m + 1) * (1 - a * ↑(q ^ (j + m)))) := by ring
      _ = r (j + m) * qPochhammer (a * ↑(q ^ j)) q m * (1 - b * ↑(q ^ (j + m))) := by
        rw [h]
        ring
      _ = r j * (qPochhammer (b * ↑(q ^ j)) q m * (1 - b * ↑(q ^ (j + m)))) := by
        rw [ih]
        ring

/-- **Concatenation of integer-indexed q-Pochhammer products**:
`(a; q)_{i + j} = (a; q)_i (a q ^ i; q)_j` for all integers `i` and `j` such that the three
products are defined. -/
theorem qPochhammerInt_add {i j : ℤ} (hi : i ∈ qPochhammerIntDomain a q)
    (hj : j ∈ qPochhammerIntDomain (a * ↑(q ^ i)) q) (hij : i + j ∈ qPochhammerIntDomain a q) :
    qPochhammerInt a q (i + j) hij =
      qPochhammerInt a q i hi * qPochhammerInt (a * ↑(q ^ i)) q j hj := by
  rcases le_or_gt 0 j with hj₀ | hj₀
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hj₀
    rw [qPochhammerInt_natCast, qPochhammerInt_add_natCast N hi hij]
  · -- Both sides are left inverses of the unit `(a q ^ (i + j); q)_{-j}`.
    refine (mem_qPochhammerIntDomain_iff_isUnit.mp hj).mul_left_inj.mp ?_
    have hi' : i + j + ((-j).toNat : ℤ) ∈ qPochhammerIntDomain a q := by
      rwa [show i + j + ((-j).toNat : ℤ) = i by omega]
    have hshift : a * ↑(q ^ i) * ↑(q ^ j) = a * ↑(q ^ (i + j)) := by
      rw [mul_assoc, ← Units.val_mul, ← zpow_add]
    rw [mul_assoc (qPochhammerInt a q i hi), qPochhammerInt_mul_qPochhammer_of_nonpos hj₀.le,
      mul_one, hshift, ← qPochhammerInt_add_natCast _ hij hi']
    congr 1
    omega

/-- A ring homomorphism `f` maps the domain of `(a; q)_j` into that of `(f a; f q)_j`. -/
theorem map_mem_qPochhammerIntDomain {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    {j : ℤ} (h : j ∈ qPochhammerIntDomain a q) :
    j ∈ qPochhammerIntDomain (f a) (Units.map (f : R →* S) q) := fun i hi hi₀ ↦ by
  simpa [← map_zpow] using (h i hi hi₀).map f

/-- The integer-indexed q-Pochhammer product commutes with ring homomorphisms, which carry the
unit `q` to the unit `f q`. -/
@[simp]
theorem map_qPochhammerInt {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) {j : ℤ}
    (h : j ∈ qPochhammerIntDomain a q) :
    f (qPochhammerInt a q j h) =
      qPochhammerInt (f a) (Units.map (f : R →* S) q) j (map_mem_qPochhammerIntDomain f h) := by
  rcases le_or_gt 0 j with hj₀ | hj₀
  · simp [qPochhammerInt_of_nonneg hj₀]
  · -- Both sides are left inverses of the unit `(f a (f q) ^ j; f q)_{-j}`.
    have h' := map_mem_qPochhammerIntDomain f h
    refine (mem_qPochhammerIntDomain_iff_isUnit.mp h').mul_left_inj.mp ?_
    rw [qPochhammerInt_mul_qPochhammer_of_nonpos hj₀.le]
    simpa [← map_zpow] using congr_arg f (qPochhammerInt_mul_qPochhammer_of_nonpos hj₀.le h)

/-- Each factor of `(a⁻¹; q⁻¹)_j` is a unit multiple of the corresponding factor of `(a; q)_j`:
`1 - a⁻¹ q⁻ⁱ = -(a⁻¹ q⁻ⁱ) (1 - a qⁱ)`. -/
private theorem one_sub_inv_mul_inv_zpow (a q : Rˣ) (i : ℤ) :
    1 - (↑a⁻¹ : R) * ↑(q⁻¹ ^ i) = ↑(-(a⁻¹ * q⁻¹ ^ i)) * (1 - a * ↑(q ^ i)) := by
  have h : (↑a⁻¹ : R) * ↑(q⁻¹ ^ i) * (a * ↑(q ^ i)) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, Units.val_eq_one, mul_mul_mul_comm,
      inv_mul_cancel, inv_zpow', zpow_neg, inv_mul_cancel, one_mul]
  rw [Units.val_neg, Units.val_mul]
  linear_combination -h

/-- `(a⁻¹; q⁻¹)_j` is defined exactly when `(a; q)_j` is: inverting the parameter and the base
multiplies every factor `1 - a q ^ i` by a unit. -/
@[simp]
theorem mem_qPochhammerIntDomain_inv_iff {a q : Rˣ} {j : ℤ} :
    j ∈ qPochhammerIntDomain (↑a⁻¹ : R) q⁻¹ ↔ j ∈ qPochhammerIntDomain (a : R) q := by
  simp only [mem_qPochhammerIntDomain, one_sub_inv_mul_inv_zpow, Units.isUnit_units_mul]

/-- The exponent `j (j - 1) / 2` at `j = -n`, in terms of the exponent `n (n - 1) / 2` of the
finite inversion formula: `-n (-n - 1) / 2 = n * n - n (n - 1) / 2`. -/
private theorem neg_mul_neg_sub_one_div_two (n : ℕ) :
    -(n : ℤ) * (-(n : ℤ) - 1) / 2 = n * n - ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  -- The left side is the adjacent halved product `n (n + 1) / 2`.
  rw [show -(n : ℤ) * (-(n : ℤ) - 1) = n * (n + 1) by ring, ← Nat.choose_two_right,
    Int.natCast_choose_two, ← sq, ← Int.mul_add_one_ediv_two_add_mul_sub_one_ediv_two,
    add_sub_cancel_right]

/-- The finite inversion formula `TauCeti.qPochhammer_inv` with its factor written as a unit:
`(x⁻¹; q⁻¹)_n = (-x⁻¹) ^ n q⁻¹ ^ (n (n - 1) / 2) (x; q)_n`. -/
private theorem qPochhammer_inv_eq_val_mul (x q : Rˣ) (n : ℕ) :
    qPochhammer (↑x⁻¹ : R) ↑q⁻¹ n =
      ↑((-x⁻¹) ^ n * q⁻¹ ^ (n * (n - 1) / 2)) * qPochhammer (x : R) q n := by
  rw [qPochhammer_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_neg, neg_pow (↑x⁻¹ : R) n]

/-- The inverse-base identity for the finite denominator: for units `a`, `q` and an index `j ≤ 0`,
the finite product `(a q ^ j; q)_{-j}`, whose inverse is `(a; q)_j`, satisfies
`(a⁻¹ q⁻¹ ^ j; q⁻¹)_{-j} (-a⁻¹) ^ j q⁻¹ ^ (j (j - 1) / 2) = (a q ^ j; q)_{-j}`. -/
theorem qPochhammer_inv_mul_inv_zpow_mul (a q : Rˣ) {j : ℤ} (hj : j ≤ 0) :
    qPochhammer ((↑a⁻¹ : R) * ↑(q⁻¹ ^ j)) ↑q⁻¹ (-j).toNat *
        ↑((-a⁻¹) ^ j * q⁻¹ ^ (j * (j - 1) / 2)) =
      qPochhammer ((a : R) * ↑(q ^ j)) q (-j).toNat := by
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hj
  rw [neg_neg, Int.toNat_natCast]
  -- The shifted parameter `a⁻¹ q⁻¹ ^ (-n)` is the inverse of `a q ^ (-n)`.
  have hx : (↑a⁻¹ : R) * ↑(q⁻¹ ^ (-(n : ℤ))) = ↑(a * q ^ (-(n : ℤ)))⁻¹ := by
    rw [← Units.val_mul, mul_inv, inv_zpow', zpow_neg]
  have hx' : (a : R) * ↑(q ^ (-(n : ℤ))) = ↑(a * q ^ (-(n : ℤ))) := (Units.val_mul _ _).symm
  rw [hx, hx', qPochhammer_inv_eq_val_mul, mul_assoc, mul_comm, mul_assoc, ← Units.val_mul]
  -- The two unit factors cancel.
  convert mul_one _ using 2
  have hb : -(a * q ^ (-(n : ℤ)))⁻¹ = -a⁻¹ * q ^ (n : ℤ) := by
    rw [mul_inv, zpow_neg, inv_inv, neg_mul]
  rw [Units.val_eq_one, neg_mul_neg_sub_one_div_two, hb]
  -- In exponent form, the second unit factor is the inverse of the first.
  simp only [← zpow_natCast, mul_zpow, ← zpow_mul, zpow_sub, zpow_neg, inv_zpow', inv_inv]
  rw [mul_eq_one_iff_eq_inv]
  simp only [mul_inv, inv_inv]
  ac_rfl

/-- **Inverse-base identity for integer indices.** For units `a`, `q` and every integer `j` in the
domain, `(a⁻¹; q⁻¹)_j = (-a⁻¹) ^ j q⁻¹ ^ (j (j - 1) / 2) (a; q)_j`; equivalently
`(a; q)_j = (-a) ^ j q ^ (j (j - 1) / 2) (a⁻¹; q⁻¹)_j`. For `j = n ≥ 0` this is
`TauCeti.qPochhammer_inv`. -/
theorem qPochhammerInt_inv (a q : Rˣ) {j : ℤ} (hj : j ∈ qPochhammerIntDomain (a : R) q) :
    qPochhammerInt (↑a⁻¹ : R) q⁻¹ j (mem_qPochhammerIntDomain_inv_iff.mpr hj) =
      ↑((-a⁻¹) ^ j * q⁻¹ ^ (j * (j - 1) / 2)) * qPochhammerInt (a : R) q j hj := by
  rcases le_or_gt 0 j with hj₀ | hj₀
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj₀
    rw [qPochhammerInt_natCast, qPochhammerInt_natCast, qPochhammer_inv_eq_val_mul,
      ← Int.natCast_choose_two, ← Nat.choose_two_right, zpow_natCast, zpow_natCast]
  · -- Both sides are left inverses of the unit `(a⁻¹ q⁻¹ ^ j; q⁻¹)_{-j}`.
    have hj' := mem_qPochhammerIntDomain_inv_iff.mpr hj
    refine (mem_qPochhammerIntDomain_iff_isUnit.mp hj').mul_left_inj.mp ?_
    linear_combination qPochhammerInt_mul_qPochhammer_of_nonpos hj₀.le hj' -
      qPochhammerInt (a : R) q j hj * qPochhammer_inv_mul_inv_zpow_mul a q hj₀.le -
      qPochhammerInt_mul_qPochhammer_of_nonpos hj₀.le hj

end Int

/-! ### Polynomial coefficients

With coefficient ring `R[X]` these give the coefficient-change and evaluation behaviour of the
polynomial products such as `(X; X)_n`. -/

section Polynomial

open Polynomial

/-- Coefficient change commutes with the q-factorial. -/
@[simp]
theorem _root_.Polynomial.map_qFactorial {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (q : R[X]) (n : ℕ) : (qFactorial q n).map f = qFactorial (q.map f) n :=
  TauCeti.map_qFactorial (mapRingHom f) q n

/-- Evaluation commutes with the q-factorial. -/
@[simp]
theorem _root_.Polynomial.eval_qFactorial {R : Type*} [CommSemiring R] (a : R) (q : R[X])
    (n : ℕ) : (qFactorial q n).eval a = qFactorial (q.eval a) n :=
  TauCeti.map_qFactorial (evalRingHom a) q n

/-- Over a nontrivial commutative semiring the q-factorial `[n]_X!` of the variable is a nonzero
polynomial: its value at `0` is `1`. -/
theorem qFactorial_X_ne_zero {R : Type*} [CommSemiring R] [Nontrivial R] (n : ℕ) :
    qFactorial (X : R[X]) n ≠ 0 := fun h ↦ by
  simpa using congrArg (eval 0) h

/-- Coefficient change commutes with the finite q-Pochhammer product. -/
@[simp]
theorem _root_.Polynomial.map_qPochhammer {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x q : R[X]) (n : ℕ) : (qPochhammer x q n).map f = qPochhammer (x.map f) (q.map f) n :=
  TauCeti.map_qPochhammer (mapRingHom f) x q n

/-- Evaluation commutes with the finite q-Pochhammer product. -/
@[simp]
theorem _root_.Polynomial.eval_qPochhammer {R : Type*} [CommRing R] (a : R) (x q : R[X])
    (n : ℕ) : (qPochhammer x q n).eval a = qPochhammer (x.eval a) (q.eval a) n :=
  TauCeti.map_qPochhammer (evalRingHom a) x q n

/-- The value of the polynomial `(X; q⁻¹)_n` at `x q ^ n` is `(x q; q)_n`, for a unit `q`. -/
theorem _root_.Polynomial.eval_mul_pow_qPochhammer_X_C_inv {R : Type*} [CommRing R] (x : R)
    (q : Rˣ) (n : ℕ) :
    (qPochhammer Polynomial.X (Polynomial.C (↑q⁻¹ : R)) n).eval (x * (q : R) ^ n) =
      qPochhammer (x * q) q n := by
  rw [Polynomial.eval_qPochhammer, Polynomial.eval_X, Polynomial.eval_C, qPochhammer_mul_pow_inv]

end Polynomial

/-! ### Reference values -/

/-- `[3]_q! = (1 + q) (1 + q + q²)`. -/
example {R : Type*} [CommSemiring R] (q : R) : qFactorial q 3 = (1 + q) * (1 + q + q ^ 2) := by
  simp only [qFactorial_def, prod_range_succ, sum_range_succ, prod_range_zero, sum_range_zero]
  ring

/-- `[3]_1! = 6`. -/
example : qFactorial (1 : ℤ) 3 = 6 := by
  simp [Nat.factorial]

/-- `(q; q)_2 = (1 - q) (1 - q²)`. -/
example {R : Type*} [CommRing R] (q : R) : qPochhammer q q 2 = (1 - q) * (1 - q ^ 2) := by
  simp [qPochhammer_self, prod_range_succ]

/-- `(x; 1)_3 = (1 - x) ^ 3`, with no division at `q = 1`. -/
example {R : Type*} [CommRing R] (x : R) : qPochhammer x 1 3 = (1 - x) ^ 3 :=
  qPochhammer_base_one x 3

/-- `(2; 3)_3 = (1 - 2) (1 - 6) (1 - 18) = -85`. -/
example : qPochhammer (2 : ℤ) 3 3 = -85 := by
  simp [qPochhammer_def, prod_range_succ]

/-- `x = 1` makes every positive product vanish: `(1; q)_n = 0` for `n > 0`. -/
example {R : Type*} [CommRing R] (q : R) {n : ℕ} (hn : 0 < n) : qPochhammer 1 q n = 0 :=
  qPochhammer_eq_zero_of_mul_pow_eq_one hn (by simp)

/-- `(3; 2)_{-1} = 1 / (1 - 3 / 2) = -2` over `ℚ`. -/
example (h : (-1 : ℤ) ∈ qPochhammerIntDomain (3 : ℚ) (Units.mk0 2 two_ne_zero)) :
    qPochhammerInt (3 : ℚ) (Units.mk0 2 two_ne_zero) (-1) h = -2 := by
  have := qPochhammerInt_neg_natCast 1 (by simpa using h)
  norm_num at this
  exact this

/-- The index `-1` does lie in the domain of `(3; 2)_j` over `ℚ`. -/
example : (-1 : ℤ) ∈ qPochhammerIntDomain (3 : ℚ) (Units.mk0 2 two_ne_zero) := by
  intro i hi hi₀
  obtain rfl : i = -1 := by omega
  norm_num

/-- `(a; q)_0 = 1` even for `a = 1`, although `(1; q)_n = 0` for every `n > 0`. -/
example {R : Type*} [CommRing R] (q : Rˣ) :
    qPochhammerInt (1 : R) q 0 (natCast_mem_qPochhammerIntDomain 1 q 0) = 1 :=
  qPochhammerInt_zero _

/-- Over `ℚ` the index `-1` is outside the domain of `(2; 2)_j`, since the factor `1 - 2 / 2`
vanishes: no value is assigned to the inverse of zero. -/
example : (-1 : ℤ) ∉ qPochhammerIntDomain (2 : ℚ) (Units.mk0 2 two_ne_zero) := fun h ↦ by
  have := h (-1) le_rfl (by norm_num)
  norm_num at this

end TauCeti
