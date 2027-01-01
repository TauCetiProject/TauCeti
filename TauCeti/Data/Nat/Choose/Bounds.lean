/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# Bounds on binomial coefficients, multichoose, and binomial-weighted power sums

The sum `∑_{j = k}^{d} choose j k · A ^ (j - k)` is the value at `A` of the `k`-th Hasse
derivative of `1 + X + ⋯ + X^d`. So if a polynomial of degree at most `d` has coefficients of
absolute value at most `H`, then at a point of absolute value at most `A` its `k`-th Hasse
derivative has absolute value at most `H` times this sum. Bounding each binomial coefficient by
`2 ^ d` and each power by `max 1 A ^ d` gives the coarse bound `(d + 1) 2 ^ d max(1, A) ^ d` for
the sum.

The multichoose number `n.multichoose k`, counting multisets of size `k` from `n` elements (and
hence degree-`k` monomials in `n` variables), is bounded by `n ^ k`, and also by
`(k + 1) ^ (n - 1)`, which is polynomial in the degree for a fixed number of variables.

The sum `∑ₖ m (m - 1) ⋯ (m - k + 1) · A ^ (m - k)` collects the coefficients of the iterated
derivatives `(d/dX)ᵏ X^m = m (m - 1) ⋯ (m - k + 1) X^(m - k)` evaluated at `A`. Since
`m (m - 1) ⋯ (m - k + 1) ≤ choose m k · m ^ k`, the binomial theorem bounds it by `(m + A) ^ m`.
In the same way `k! ≤ choose m k · m ^ k` for `k ≤ m` bounds the factorial-weighted power sum
`∑_{k ≤ m} k! · A ^ k`, which collects the factors `k!` relating the iterated derivatives of a
polynomial of degree `m` to its Hasse derivatives, by `(1 + m A) ^ m`.

Each term of the binomial expansion satisfies `(m+n choose m) uᵐ vⁿ ≤ (u+v)^(m+n)`
for nonnegative `u` and `v`.

An eventual partial-sum recurrence for a nonnegative real sequence yields a binomial majorant
`a n ≤ B * C(n + m, m)` (`TauCeti.le_mul_choose_of_natCast_mul_le_sum_range`). The same constant
`B` bounds the finite seed and additive forcing term, and the natural exponent `m` dominates
the recurrence coefficient `D`.

## Main results

* `TauCeti.choose_mul_pow_mul_pow_le_add_pow`: the single-term binomial bound
  `(m+n choose m) uᵐ vⁿ ≤ (u+v)^(m+n)` for `u, v ≥ 0`.
* `Nat.add_two_le_add_choose`: `n + 2 ≤ C(n + d, d)` for `d ≥ 2` and `n ≥ 1`, so there are at
  least `n + 2` monomials of degree `d` in `n + 1` variables.
* `Nat.le_add_choose_succ`: `n ≤ k + C(n, k + 1)`, so a set of `n` elements has at least `n - k`
  subsets of `k + 1` elements.
* `Nat.abs_choose_succ_sub_pow_div_factorial_le`: `C(n, k + 1)` differs from its leading term
  `n ^ (k + 1) / (k + 1)!` by at most `C(k + 1, 2) n ^ k / (k + 1)!`.
* `Nat.mul_succ_div_two_add_one_le_two_pow`: `n (n + 1) / 2 + 1 ≤ 2 ^ n`.
* `Nat.sum_Icc_choose_mul_pow_le`: `∑_{j = k}^{d} choose j k · A ^ (j - k) ≤
  (d + 1) 2 ^ d max(1, A) ^ d` for `0 ≤ A` in a linearly ordered semiring.
* `Nat.sum_range_choose_mul_pow_le`: `∑_{k < N} C(N + k - 1, k) yᵏ ≤ (4y)^{N-1}` for `y ≥ 1/2` in
  a linearly ordered semifield, with strict inequality for `y > 1/2` and `N ≥ 2`
  (`Nat.sum_range_choose_mul_pow_lt`).
* `Nat.multichoose_le_pow`: `n.multichoose k ≤ n ^ k`.
* `Nat.multichoose_le_add_one_pow`: `n.multichoose k ≤ (k + 1) ^ (n - 1)`.
* `Nat.sum_range_descFactorial_mul_pow_le`: `∑_{k < N} m.descFactorial k · A ^ (m - k) ≤
  (m + A) ^ m` for `0 ≤ A` in an ordered commutative semiring.
* `Nat.sum_range_factorial_mul_pow_le`: `∑_{k ≤ m} k! · A ^ k ≤ (1 + m A) ^ m` for `0 ≤ A` in an
  ordered commutative semiring.
* `Nat.sum_range_choose_mul_descFactorial_mul_pow_mul_pow_le`: the Leibniz coefficient sum
  `∑_{k ≤ m} C(m, k) n.descFactorial k · A ^ (n - k) · B ^ (m - k) ≤ (1 + B) ^ m (m + A) ^ n` for
  `0 ≤ A` and `0 ≤ B`. For `|z| ≤ A` and `|w| ≤ B` it bounds the `m`-th derivative of
  `z ^ n e ^ (w z)` in `z`, divided by `e ^ (w z)`.
* `Nat.pow_mul_sum_range_choose_mul_mul`: weighting the terms of a binomial sum
  `∑_{i ≤ n} C(n, i) aᵢ bₙ₋ᵢ` by the powers of `h` matching their indices, as in the Leibniz rule
  in scaled units.
* `Nat.sum_range_choose_mul_mul_le_two_pow_mul_sum`: such a binomial sum with `0 ≤ aᵢ ≤ B` and
  `0 ≤ bᵢ` is at most `2ᵏ B ∑_{j ≤ k} bⱼ` for `n ≤ k`.
* `Nat.choose_succ_le_succ_mul`: `(m + 1).choose n ≤ (n + 1) * m.choose n` whenever `n ≤ m`.
* `Nat.lt_add_nthRoot_factorial_mul_choose`: `m < C(n + D, n)` for `n ≠ 0` and `D` the integer
  part of the `n`-th root of `n! * m`.
-/

public section

open Finset

/-- For `d ≥ 2` and `n ≥ 1`, `n + 2 ≤ C(n + d, d)`: there are at least `n + 2` monomials of degree
`d` in `n + 1` variables. -/
theorem Nat.add_two_le_add_choose {n d : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    n + 2 ≤ (n + d).choose d := by
  have h2 : n + 2 ≤ (n + 2).choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
    exact Nat.mul_le_mul_left _ (by omega)
  calc n + 2 ≤ (n + 2).choose 2 := h2
    _ = (n + 2).choose n := Nat.choose_symm_add.symm
    _ ≤ (n + d).choose n := Nat.choose_le_choose n (by omega)
    _ = (n + d).choose d := Nat.choose_symm_add

/-- `n ≤ k + C(n, k + 1)`: a set of `n` elements has at least `n - k` subsets of `k + 1`
elements. -/
theorem Nat.le_add_choose_succ (n k : ℕ) : n ≤ k + n.choose (k + 1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    -- By Pascal's rule the right side grows by `C(n, k)`, which is positive for `k ≤ n`.
    rw [Nat.choose_succ_succ']
    rcases Nat.lt_or_ge n k with h | h
    · omega
    · have := Nat.choose_pos h
      omega

/-- The binomial coefficient `C(n, k + 1)` differs from its leading term `n ^ (k + 1) / (k + 1)!` by
at most `C(k + 1, 2) n ^ k / (k + 1)!`, which is of lower order in `n`. -/
theorem Nat.abs_choose_succ_sub_pow_div_factorial_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] (n k : ℕ) :
    |(n.choose (k + 1) : α) - (n : α) ^ (k + 1) / (k + 1).factorial| ≤
      (k + 1).choose 2 * (n : α) ^ k / (k + 1).factorial := by
  have hk : (0 : α) < (k + 1).factorial := mod_cast (k + 1).factorial_pos
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.choose_le_pow_div (k + 1) n)),
    le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne', mul_comm (n.choose (k + 1) : α),
    ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.cast_pow_succ_sub_descFactorial_succ_le n k

/-- `n (n + 1) / 2 + 1 ≤ 2 ^ n`: the triangular number `n (n + 1) / 2 = C(n + 1, 2)` plus one is
at most `2 ^ n`. -/
theorem Nat.mul_succ_div_two_add_one_le_two_pow (n : ℕ) : n * (n + 1) / 2 + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- The left side grows by `n + 1 ≤ 2 ^ n`, the right side by `2 ^ n`.
    have hn : n < 2 ^ n := Nat.lt_two_pow_self
    have hsucc : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hsucc, pow_succ]
    omega

namespace TauCeti

/-- A single term of the binomial expansion: `(m+n choose m) uᵐ vⁿ ≤ (u + v)^(m+n)` for
`u, v ≥ 0`. -/
theorem choose_mul_pow_mul_pow_le_add_pow {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) (m n : ℕ) :
    ((m + n).choose m : R) * u ^ m * v ^ n ≤ (u + v) ^ (m + n) := by
  rw [add_pow]
  refine le_of_eq_of_le ?_ (Finset.single_le_sum
    (f := fun k => u ^ k * v ^ (m + n - k) * ((m + n).choose k : R))
    (fun k _ => by positivity) (Finset.mem_range.2 (by omega : m < m + n + 1)))
  rw [Nat.add_sub_cancel_left]
  ring

end TauCeti

/-- The binomial-weighted power sum `∑_{j = k}^{d} choose j k · A ^ (j - k)` is at most
`(d + 1) 2 ^ d max(1, A) ^ d` when `0 ≤ A`. -/
theorem Nat.sum_Icc_choose_mul_pow_le {α : Type*} [Semiring α] [LinearOrder α]
    [IsStrictOrderedRing α] (k d : ℕ) {A : α} (hA : 0 ≤ A) :
    ∑ j ∈ Icc k d, (j.choose k : α) * A ^ (j - k) ≤ (d + 1) * 2 ^ d * max 1 A ^ d := by
  have h1 : (1 : α) ≤ max 1 A := le_max_left 1 A
  calc
    ∑ j ∈ Icc k d, (j.choose k : α) * A ^ (j - k) ≤ ∑ _j ∈ Icc k d, 2 ^ d * max 1 A ^ d := by
      refine sum_le_sum fun j hj ↦ mul_le_mul ?_ ?_ (pow_nonneg hA _) (by positivity)
      · exact_mod_cast (j.choose_le_two_pow k).trans
          (Nat.pow_le_pow_right two_pos (mem_Icc.1 hj).2)
      · exact (pow_le_pow_left₀ hA (le_max_right 1 A) _).trans
          (pow_le_pow_right₀ h1 ((Nat.sub_le j k).trans (mem_Icc.1 hj).2))
    _ ≤ (d + 1) * 2 ^ d * max 1 A ^ d := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.sub_le (d + 1) k

/-- The polynomial `∑_{k < N} C(N + k - 1, k) yᵏ` is at most `(4y)^{N-1}` for `y ≥ 1/2`. There is
equality at `y = 1/2` for `N ≥ 1`. -/
theorem Nat.sum_range_choose_mul_pow_le {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] (N : ℕ) {y : K} (hy : 1 / 2 ≤ y) :
    ∑ k ∈ range N, ((N + k - 1).choose k : K) * y ^ k ≤ (4 * y) ^ (N - 1) := by
  obtain _ | n := N
  · simp
  have : 0 ≤ y := one_half_pos.le.trans hy
  simp only [Nat.add_right_comm n 1, Nat.add_sub_cancel]
  rw [← Nat.sum_range_add_choose_mul_pow_mul_two_mul_pow]
  exact sum_le_sum fun k _ ↦ le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ ((div_le_iff₀' two_pos).1 hy))

/-- The polynomial `∑_{k < N} C(N + k - 1, k) yᵏ`, `N ≥ 2`, is less than `(4y)^{N-1}` for
`y > 1/2`. -/
theorem Nat.sum_range_choose_mul_pow_lt {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {N : ℕ} (hN : 2 ≤ N) {y : K} (hy : 1 / 2 < y) :
    ∑ k ∈ range N, ((N + k - 1).choose k : K) * y ^ k < (4 * y) ^ (N - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have : 0 < y := one_half_pos.trans hy
  have hy2 : 1 < 2 * y := (div_lt_iff₀' two_pos).1 hy
  rw [show n + 2 = n + 1 + 1 from rfl]
  simp only [Nat.add_right_comm (n + 1) 1, Nat.add_sub_cancel]
  rw [← Nat.sum_range_add_choose_mul_pow_mul_two_mul_pow]
  exact sum_lt_sum
    (fun k _ ↦ le_mul_of_one_le_right (by positivity) (one_le_pow₀ hy2.le))
    ⟨0, by simp, by simpa using one_lt_pow₀ hy2 n.succ_ne_zero⟩

/-- There are at most `n ^ k` multisets of size `k` drawn from `n` elements:
`n.multichoose k ≤ n ^ k`. -/
theorem Nat.multichoose_le_pow : ∀ n k : ℕ, n.multichoose k ≤ n ^ k
  | 0, 0 => by simp
  | 0, k + 1 => by simp
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    rw [Nat.multichoose_succ_succ]
    calc n.multichoose (k + 1) + (n + 1).multichoose k
        ≤ n ^ (k + 1) + (n + 1) ^ k :=
          Nat.add_le_add (multichoose_le_pow n (k + 1)) (multichoose_le_pow (n + 1) k)
      _ ≤ n * (n + 1) ^ k + (n + 1) ^ k := by
          rw [pow_succ']
          exact Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.pow_le_pow_left n.le_succ k)) _
      _ = (n + 1) ^ (k + 1) := by rw [← Nat.succ_mul, pow_succ']

/-- There are at most `(k + 1) ^ (n - 1)` multisets of size `k` drawn from `n` elements:
`n.multichoose k ≤ (k + 1) ^ (n - 1)`. -/
theorem Nat.multichoose_le_add_one_pow (n k : ℕ) : n.multichoose k ≤ (k + 1) ^ (n - 1) := by
  cases n with
  | zero => cases k <;> simp
  | succ j =>
    rw [Nat.multichoose_eq, Nat.succ_add_sub_one, Nat.add_comm j k, Nat.choose_symm_add]
    exact Nat.choose_add_le_add_one_pow k j

/-- The comparison behind both factorial-type power-sum bounds: if `c k ≤ choose m k · m ^ k` for
`k ≤ m`, then `∑_{k ≤ m} c k · X ^ k · Y ^ (m - k) ≤ (m X + Y) ^ m` for `0 ≤ X, Y`, by the
binomial theorem. -/
private theorem Nat.sum_range_mul_pow_mul_pow_le {α : Type*} [CommSemiring α] [PartialOrder α]
    [IsOrderedRing α] (m : ℕ) {c : ℕ → ℕ} (hc : ∀ k ≤ m, c k ≤ m.choose k * m ^ k) {X Y : α}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ∑ k ∈ range (m + 1), (c k : α) * X ^ k * Y ^ (m - k) ≤ (m * X + Y) ^ m := by
  refine (sum_le_sum fun k hk ↦ ?_).trans (add_pow ((m : α) * X) Y m).ge
  have h : (c k : α) ≤ ((m.choose k * m ^ k : ℕ) : α) :=
    Nat.mono_cast (hc k (Nat.lt_succ_iff.1 (mem_range.1 hk)))
  calc (c k : α) * X ^ k * Y ^ (m - k) ≤ ((m.choose k * m ^ k : ℕ) : α) * X ^ k * Y ^ (m - k) := by
        gcongr
    _ = _ := by push_cast; ring

/-- The descending-factorial-weighted power sum `∑_{k < N} m (m - 1) ⋯ (m - k + 1) · A ^ (m - k)`
is at most `(m + A) ^ m` when `0 ≤ A`, whatever the number `N` of terms: the terms with `k > m`
vanish, and `m (m - 1) ⋯ (m - k + 1) ≤ choose m k · m ^ k`. -/
theorem Nat.sum_range_descFactorial_mul_pow_le {α : Type*} [CommSemiring α] [PartialOrder α]
    [IsOrderedRing α] (m N : ℕ) {A : α} (hA : 0 ≤ A) :
    ∑ k ∈ range N, (m.descFactorial k : α) * A ^ (m - k) ≤ (m + A) ^ m := by
  have hle : ∑ k ∈ range N, (m.descFactorial k : α) * A ^ (m - k) ≤
      ∑ k ∈ range (m + 1), (m.descFactorial k : α) * A ^ (m - k) := by
    rcases le_total N (m + 1) with h | h
    · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ ↦ by positivity
    · refine (sum_subset (range_subset_range.2 h) fun k _ hk ↦ ?_).ge
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (by simpa using hk), Nat.cast_zero, zero_mul]
  refine hle.trans ?_
  simpa only [one_pow, mul_one] using Nat.sum_range_mul_pow_mul_pow_le m
    (fun k hk ↦ (m.descFactorial_le_pow k).trans (Nat.le_mul_of_pos_left _ (Nat.choose_pos hk)))
    zero_le_one hA

/-- The factorial-weighted power sum `∑_{k ≤ m} k! · A ^ k` is at most `(1 + m A) ^ m` when
`0 ≤ A`, since `k! ≤ choose m k · m ^ k` for `k ≤ m`. -/
theorem Nat.sum_range_factorial_mul_pow_le {α : Type*} [CommSemiring α] [PartialOrder α]
    [IsOrderedRing α] (m : ℕ) {A : α} (hA : 0 ≤ A) :
    ∑ k ∈ range (m + 1), (k.factorial : α) * A ^ k ≤ (1 + m * A) ^ m := by
  rw [add_comm (1 : α)]
  simpa only [one_pow, mul_one] using Nat.sum_range_mul_pow_mul_pow_le m
    (fun k hk ↦ (Nat.factorial_le_pow k).trans ((Nat.pow_le_pow_left hk k).trans
      (Nat.le_mul_of_pos_left _ (Nat.choose_pos hk)))) hA zero_le_one

/-- The coefficient sum of the Leibniz rule for the `m`-th derivative of `z ^ n e ^ (w z)`:
`∑_{k ≤ m} C(m, k) n (n - 1) ⋯ (n - k + 1) · A ^ (n - k) · B ^ (m - k) ≤ (1 + B) ^ m (m + A) ^ n`
for `0 ≤ A` and `0 ≤ B`. Here `C(m, k) n (n - 1) ⋯ (n - k + 1) = C(n, k) m (m - 1) ⋯ (m - k + 1)
≤ C(n, k) m ^ k`, the terms with `k > n` vanish, and the binomial theorem sums the rest. -/
theorem Nat.sum_range_choose_mul_descFactorial_mul_pow_mul_pow_le {α : Type*} [CommSemiring α]
    [PartialOrder α] [IsOrderedRing α] (m n : ℕ) {A B : α} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∑ k ∈ range (m + 1), (m.choose k * n.descFactorial k : α) * A ^ (n - k) * B ^ (m - k) ≤
      (1 + B) ^ m * (m + A) ^ n := by
  have hB1 : 1 ≤ 1 + B := le_add_of_nonneg_right hB
  -- Bound the terms with `k ≤ m` by `(1 + B) ^ m` times the binomial terms of `(m + A) ^ n`.
  have hterm (k : ℕ) :
      (m.choose k * n.descFactorial k : α) * A ^ (n - k) * B ^ (m - k) ≤
        (1 + B) ^ m * ((m : α) ^ k * A ^ (n - k) * n.choose k) := by
    have hc : m.choose k * n.descFactorial k ≤ n.choose k * m ^ k :=
      calc m.choose k * n.descFactorial k = n.choose k * m.descFactorial k := by
            rw [Nat.descFactorial_eq_factorial_mul_choose,
              Nat.descFactorial_eq_factorial_mul_choose]
            ring
        _ ≤ n.choose k * m ^ k := Nat.mul_le_mul_left _ (m.descFactorial_le_pow k)
    have hc' : (m.choose k * n.descFactorial k : α) ≤ (n.choose k * m ^ k : ℕ) := by
      simpa only [Nat.cast_mul] using Nat.mono_cast (α := α) hc
    have hBm : B ^ (m - k) ≤ (1 + B) ^ m :=
      (pow_le_pow_left₀ hB (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ hB1 (Nat.sub_le m k))
    calc (m.choose k * n.descFactorial k : α) * A ^ (n - k) * B ^ (m - k)
        ≤ (n.choose k * m ^ k : ℕ) * A ^ (n - k) * (1 + B) ^ m := by gcongr
      _ = _ := by push_cast; ring
  -- The binomial terms of `(m + A) ^ n` with `k > n` vanish.
  have hsum : ∑ k ∈ range (m + 1), (m : α) ^ k * A ^ (n - k) * n.choose k ≤ (m + A) ^ n := by
    rw [add_pow]
    rcases le_total (m + 1) (n + 1) with h | h
    · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ ↦ by positivity
    · refine (sum_subset (range_subset_range.2 h) fun k _ hk ↦ ?_).ge
      rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]
  calc _ ≤ ∑ k ∈ range (m + 1), (1 + B) ^ m * ((m : α) ^ k * A ^ (n - k) * n.choose k) :=
        sum_le_sum fun k _ ↦ hterm k
    _ = (1 + B) ^ m * ∑ k ∈ range (m + 1), (m : α) ^ k * A ^ (n - k) * n.choose k := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (pow_nonneg (zero_le_one.trans hB1) _)

/-- Weighting the terms of a binomial sum by the powers of `h` matching their indices:
`hⁿ ∑_{i ≤ n} C(n, i) aᵢ bₙ₋ᵢ = ∑_{i ≤ n} C(n, i) (hⁱ aᵢ) (hⁿ⁻ⁱ bₙ₋ᵢ)`. -/
theorem Nat.pow_mul_sum_range_choose_mul_mul {α : Type*} [CommSemiring α] (h : α) (n : ℕ)
    (a b : ℕ → α) :
    h ^ n * ∑ i ∈ range (n + 1), (n.choose i : α) * a i * b (n - i) =
      ∑ i ∈ range (n + 1), (n.choose i : α) * (h ^ i * a i) * (h ^ (n - i) * b (n - i)) := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hi)), pow_add,
    Nat.add_sub_cancel_left]
  ring

/-- A binomial sum `∑_{i ≤ n} C(n, i) aᵢ bₙ₋ᵢ` with `0 ≤ aᵢ ≤ B` and `0 ≤ bᵢ` for `i ≤ k` is at
most `2ᵏ B ∑_{j ≤ k} bⱼ`, for `n ≤ k`. -/
theorem Nat.sum_range_choose_mul_mul_le_two_pow_mul_sum {α : Type*} [CommSemiring α]
    [PartialOrder α] [IsOrderedRing α] {k n : ℕ} (hn : n ≤ k) {B : α} {a b : ℕ → α}
    (ha0 : ∀ i ≤ k, 0 ≤ a i) (ha : ∀ i ≤ k, a i ≤ B) (hb0 : ∀ j ≤ k, 0 ≤ b j) :
    ∑ i ∈ range (n + 1), (n.choose i : α) * a i * b (n - i) ≤
      2 ^ k * B * ∑ j ∈ range (k + 1), b j := by
  have hB0 : 0 ≤ B := (ha0 0 (Nat.zero_le k)).trans (ha 0 (Nat.zero_le k))
  calc ∑ i ∈ range (n + 1), (n.choose i : α) * a i * b (n - i)
      ≤ ∑ i ∈ range (n + 1), 2 ^ k * B * b (n - i) := by
        refine sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := (Nat.lt_succ_iff.1 (mem_range.1 hi)).trans hn
        have hc : (n.choose i : α) ≤ ((2 ^ k : ℕ) : α) :=
          Nat.mono_cast ((Nat.choose_le_two_pow n i).trans (Nat.pow_le_pow_right two_pos hn))
        rw [Nat.cast_pow, Nat.cast_ofNat] at hc
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hc (ha i hik) (ha0 i hik) (pow_nonneg zero_le_two k))
          (hb0 _ ((Nat.sub_le n i).trans hn))
    _ = 2 ^ k * B * ∑ j ∈ range (n + 1), b j := by
        -- Reflect the index, `i ↦ n - i`; here `n + 1 - 1 - i` reduces to `n - i`.
        rw [mul_sum]
        exact sum_range_reflect (fun j ↦ 2 ^ k * B * b j) (n + 1)
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 (by omega))
        fun j hj _ ↦ hb0 j (Nat.lt_succ_iff.1 (mem_range.1 hj)))
        (mul_nonneg (pow_nonneg zero_le_two k) hB0)

/-- Raising the upper index of `C(m, n)` by one multiplies it by at most `n + 1`, provided
`n ≤ m`. -/
theorem Nat.choose_succ_le_succ_mul {m n : ℕ} (h : n ≤ m) :
    (m + 1).choose n ≤ (n + 1) * m.choose n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.choose_succ_succ', Nat.succ_mul]
    refine Nat.add_le_add ?_ le_rfl
    calc
      m.choose k ≤ m.choose k * (m - k) := Nat.le_mul_of_pos_right _ (by omega)
      _ = m.choose (k + 1) * (k + 1) := (Nat.choose_succ_right_eq m k).symm
      _ = (k + 1) * m.choose (k + 1) := mul_comm _ _

/-- For `n ≠ 0`, the integer part `D` of the `n`-th root of `n! * m` satisfies
`m < (n + D choose n)`: there are more than `m` monomials of degree at most `D` in `n`
variables. -/
theorem Nat.lt_add_nthRoot_factorial_mul_choose {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    m < (n + Nat.nthRoot n (n.factorial * m)).choose n := by
  refine Nat.lt_of_mul_lt_mul_left (a := n.factorial) ?_
  calc n.factorial * m < (Nat.nthRoot n (n.factorial * m) + 1) ^ n :=
        Nat.lt_pow_nthRoot_add_one hn _
    _ ≤ (Nat.nthRoot n (n.factorial * m) + 1).ascFactorial n := Nat.pow_succ_le_ascFactorial _ _
    _ = n.factorial * (n + Nat.nthRoot n (n.factorial * m)).choose n := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.add_comm]

namespace TauCeti

/-- Let `a` be a nonnegative real sequence with `a n ≤ B` for `n < N`, where `N ≥ 1`,
and `n * a n ≤ D * ∑ k < n, a k + B` for `n ≥ N`. If `D ≤ m`, then
`a n ≤ B * C(n + m, m)` for every `n`. Here `B` bounds both the initial terms and the forcing
term. This gives a majorant for coefficients defined by linear recurrences. -/
theorem le_mul_choose_of_natCast_mul_le_sum_range
    {a : ℕ → ℝ} {D B : ℝ} {m N : ℕ}
    (ha : ∀ n, 0 ≤ a n) (hN : 1 ≤ N) (hD : D ≤ m)
    (hB : ∀ n < N, a n ≤ B)
    (hrec : ∀ n, N ≤ n → (n : ℝ) * a n ≤ D * ∑ k ∈ range n, a k + B)
    (n : ℕ) : a n ≤ B * ((n + m).choose m : ℝ) := by
  have hB0 : 0 ≤ B := (ha 0).trans (hB 0 (by omega))
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n N with hn | hn
    · exact (hB n hn).trans
        (le_mul_of_one_le_right hB0 (by exact_mod_cast Nat.choose_pos (by omega)))
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hs : ∑ k ∈ range (n + 1), a k ≤
        B * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun k hk ↦ ih k (mem_range.mp hk)
    have hc : (1 : ℝ) + m * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ) ≤
        (n + 1) * ((n + 1 + m).choose m : ℝ) := by
      exact_mod_cast Nat.one_add_mul_sum_range_add_choose_le n m
    have hkey : (n + 1 : ℝ) * a (n + 1) ≤
        (n + 1) * (B * ((n + 1 + m).choose m : ℝ)) := by
      calc
        (n + 1 : ℝ) * a (n + 1) ≤ D * ∑ k ∈ range (n + 1), a k + B := by
          simpa only [Nat.cast_add, Nat.cast_one] using hrec (n + 1) hn
        _ ≤ m * ∑ k ∈ range (n + 1), a k + B := by
          gcongr
          exact sum_nonneg fun k _ ↦ ha k
        _ ≤ m * (B * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ)) + B := by gcongr
        _ = B * (1 + m * ∑ k ∈ range (n + 1), ((k + m).choose m : ℝ)) := by ring
        _ ≤ B * ((n + 1) * ((n + 1 + m).choose m : ℝ)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left hkey (by positivity)

end TauCeti
