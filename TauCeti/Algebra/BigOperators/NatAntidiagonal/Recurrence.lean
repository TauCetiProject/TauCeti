/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Recurrences for convolutions of binomial-series coefficients

Let `cₘ = (a)ₘ 2ᵐ / m!` be the coefficients of the binomial series `(1 − 2t)^{−a}` and
`v(m, r) = (−1)ʳ (b + m)ᵣ / r!` those of `(1 + t)^{−(b + m)}`, where `(x)ₙ` is the rising
factorial. They are characterized by `c₀`, `v(m, 0) = 1` and the first-order recursions
`(m + 1) cₘ₊₁ = 2 (a + m) cₘ` and `(r + 1) v(m, r + 1) = −(b + m + r) v(m, r)`. The antidiagonal
sums `uₙ = ∑_{m+r=n} cₘ v(m, r)` then satisfy the three-term recurrence
`(n + 2) uₙ₊₂ = (b + n) uₙ + (2a − b) uₙ₊₁`, for any sequences `c` and `v` with these recursions
in an integral domain of characteristic zero.

The recurrence is obtained by splitting the weight `n + 1 = m + r` of `uₙ₊₁` between the two
factors (`Finset.Nat.natCast_add_one_smul_sum_antidiagonal_succ`): this gives
`(n + 1) uₙ₊₁ = ∑_{m+r=n} (2a − b + m) cₘ v(m + 1, r)` whenever
`(r + 1) v(m, r + 1) = −(b + m) v(m + 1, r)`, a relation that follows from the recursion of `v`.

## Main results

* `Finset.Nat.natCast_add_one_mul_sum_antidiagonal_succ_of_recurrence`: the first-order step
  `(n + 1) uₙ₊₁ = ∑_{m+r=n} (2a − b + m) cₘ v(m + 1, r)`.
* `Finset.Nat.natCast_add_two_mul_sum_antidiagonal_add_two_of_recurrence`: the three-term
  recurrence `(n + 2) uₙ₊₂ = (b + n) uₙ + (2a − b) uₙ₊₁`.
-/

public section

open Finset

namespace Finset.Nat

/-- If `(m + 1) cₘ₊₁ = 2 (a + m) cₘ` and `(r + 1) v(m, r + 1) = −(b + m) v(m + 1, r)`, then the sums
`uₙ = ∑_{m+r=n} cₘ v(m, r)` satisfy
`(n + 1) uₙ₊₁ = ∑_{m+r=n} (2a − b + m) cₘ v(m + 1, r)`. -/
theorem natCast_add_one_mul_sum_antidiagonal_succ_of_recurrence {K : Type*} [CommRing K]
    {a b : K} {c : ℕ → K} {v : ℕ → ℕ → K}
    (hc : ∀ m : ℕ, (m + 1) * c (m + 1) = 2 * (a + m) * c m)
    (hv : ∀ m r : ℕ, (r + 1) * v m (r + 1) = -(b + m) * v (m + 1) r) (n : ℕ) :
    (n + 1) * ∑ p ∈ antidiagonal (n + 1), c p.1 * v p.1 p.2 =
      ∑ p ∈ antidiagonal n, (2 * a - b + p.1) * c p.1 * v (p.1 + 1) p.2 := by
  have h := natCast_add_one_smul_sum_antidiagonal_succ (R := K) (fun p ↦ c p.1 * v p.1 p.2) n
  simp only [smul_eq_mul, ← sum_add_distrib] at h
  rw [h]
  refine sum_congr rfl fun p _ ↦ ?_
  linear_combination v (p.1 + 1) p.2 * hc p.1 + c p.1 * hv p.1 p.2

/-- If `(m + 1) cₘ₊₁ = 2 (a + m) cₘ`, `v(m, 0) = 1` and
`(r + 1) v(m, r + 1) = −(b + m + r) v(m, r)`, as for `cₘ = (a)ₘ 2ᵐ / m!` and
`v(m, r) = (−1)ʳ (b + m)ᵣ / r!`, then the sums `uₙ = ∑_{m+r=n} cₘ v(m, r)` satisfy
`(n + 2) uₙ₊₂ = (b + n) uₙ + (2a − b) uₙ₊₁`. -/
theorem natCast_add_two_mul_sum_antidiagonal_add_two_of_recurrence {K : Type*} [CommRing K]
    [IsDomain K] [CharZero K] {a b : K} {c : ℕ → K} {v : ℕ → ℕ → K}
    (hc : ∀ m : ℕ, (m + 1) * c (m + 1) = 2 * (a + m) * c m) (hv₀ : ∀ m, v m 0 = 1)
    (hv₁ : ∀ m r : ℕ, (r + 1) * v m (r + 1) = -(b + m + r) * v m r) (n : ℕ) :
    (n + 2) * ∑ p ∈ antidiagonal (n + 2), c p.1 * v p.1 p.2 =
      (b + n) * ∑ p ∈ antidiagonal n, c p.1 * v p.1 p.2 +
        (2 * a - b) * ∑ p ∈ antidiagonal (n + 1), c p.1 * v p.1 p.2 := by
  have hv (m r : ℕ) : (r + 1) * v m (r + 1) = -(b + m) * v (m + 1) r := by
    induction r with
    | zero => simpa [hv₀] using hv₁ m 0
    | succ r ih =>
      have h := hv₁ (m + 1) r
      have h' := hv₁ m (r + 1)
      push_cast at h h' ⊢
      refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := K) r) ?_
      linear_combination (r + 1) * h' - (b + m + r + 1) * ih + (b + m) * h
  have hpascal (m r : ℕ) : v (m + 1) (r + 1) + v (m + 1) r = v m (r + 1) := by
    have h := hv₁ (m + 1) r
    push_cast at h
    refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := K) r) ?_
    linear_combination h - hv m r
  have h₁ : ∑ p ∈ antidiagonal (n + 1), (2 * a - b + p.1) * c p.1 * v (p.1 + 1) p.2 +
      ∑ p ∈ antidiagonal n, (2 * a - b + p.1) * c p.1 * v (p.1 + 1) p.2 =
      ∑ p ∈ antidiagonal (n + 1), (2 * a - b + p.1) * c p.1 * v p.1 p.2 := by
    simp only [sum_antidiagonal_succ', add_assoc, ← sum_add_distrib, ← mul_add, hpascal, hv₀]
  have h₂ : ∑ p ∈ antidiagonal (n + 1), p.1 * c p.1 * v p.1 p.2 =
      ∑ p ∈ antidiagonal n, 2 * (a + p.1) * c p.1 * v (p.1 + 1) p.2 := by
    simp [sum_antidiagonal_succ, hc]
  have h₃ : ∑ p ∈ antidiagonal n, 2 * (a + p.1) * c p.1 * v (p.1 + 1) p.2 =
      ∑ p ∈ antidiagonal n, (2 * a - b + p.1) * c p.1 * v (p.1 + 1) p.2 +
        (b + n) * ∑ p ∈ antidiagonal n, c p.1 * v p.1 p.2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← mem_antidiagonal.1 hp, Nat.cast_add]
    linear_combination c p.1 * (hv p.1 p.2 - hv₁ p.1 p.2)
  have h₄ : ∑ p ∈ antidiagonal (n + 1), (2 * a - b + p.1) * c p.1 * v p.1 p.2 =
      (2 * a - b) * ∑ p ∈ antidiagonal (n + 1), c p.1 * v p.1 p.2 +
        ∑ p ∈ antidiagonal (n + 1), p.1 * c p.1 * v p.1 p.2 := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ by ring
  have h := natCast_add_one_mul_sum_antidiagonal_succ_of_recurrence hc hv (n + 1)
  push_cast at h
  linear_combination h + h₁ + h₂ + h₃ + h₄

end Finset.Nat
