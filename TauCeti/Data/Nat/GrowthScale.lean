/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Tower
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring

/-!
# Growth scales

A growth scale tracks a dimension bound and a size bound through successive counting
arguments. Moving up one level pays for raising the current size to the current dimension.
In particular, `GrowthScale.mul_tower_le` absorbs an exponential factor into a tower
without increasing its height. The explicit scale `GrowthScale.polynomial` keeps the
size polynomial in its parameter at each fixed level.

The definitions and statements follow Luke Sernau's `abc-lean` at commit
`6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, files `src/Lib/Growth/Scale.lean`
(`GrowthScale`, `slowest.polySameDim` and their bounds) and `src/Lib/Growth/Ackermann.lean`
(`GrowthScale.mul_tower_le`). The proofs here are independent.
-/

public section

namespace TauCeti

/-- A pair of bounds in which dimension at least doubles and size grows at least
by exponentiation by the dimension at each step. -/
@[ext]
structure GrowthScale where
  /-- Dimension bound at each level. -/
  dimension : ℕ → ℕ
  /-- Size bound at each level. -/
  size : ℕ → ℕ
  two_le_dimension (s : ℕ) : 2 ≤ dimension s
  dimension_le_size (s : ℕ) : dimension s ≤ size s
  two_mul_dimension_le (s : ℕ) : 2 * dimension s ≤ dimension (s + 1)
  size_pow_dimension_le (s : ℕ) : size s ^ dimension s ≤ size (s + 1)

namespace GrowthScale

variable (σ : GrowthScale)

/-- The size starts and stays at least two. -/
theorem two_le_size (s : ℕ) : 2 ≤ σ.size s :=
  (σ.two_le_dimension s).trans (σ.dimension_le_size s)

/-- One level absorbs a square. -/
theorem size_sq_le (s : ℕ) : σ.size s ^ 2 ≤ σ.size (s + 1) :=
  (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le Nat.two_pos (σ.two_le_size s))
    (σ.two_le_dimension s)).trans (σ.size_pow_dimension_le s)

/-- The size at least doubles at every step. -/
theorem two_mul_size_le (s : ℕ) : 2 * σ.size s ≤ σ.size (s + 1) := by
  refine le_trans ?_ (σ.size_sq_le s)
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_right _ (σ.two_le_size s)

/-- Sizes strictly increase with the level. -/
theorem strictMono_size : StrictMono σ.size := by
  apply strictMono_nat_of_lt_succ
  intro s
  have := σ.two_le_size s
  have := σ.two_mul_size_le s
  omega

/-- The dimension at level `s` is at least `2 ^ (s + 1)`.
The polynomial scales attain this bound. -/
theorem two_pow_le_dimension (s : ℕ) : 2 ^ (s + 1) ≤ σ.dimension s := by
  induction s with
  | zero => simpa using σ.two_le_dimension 0
  | succ s ih =>
    rw [Nat.pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans (σ.two_mul_dimension_le s)

/-- Iterating the square bound absorbs a power with exponent `2 ^ k`.
Import `TauCeti.Data.Nat.Pow` and use
`Nat.add_le_pow_two_pow (σ.two_le_size s) k` for the lower bound on this power. -/
theorem size_pow_two_pow_le (s k : ℕ) : σ.size s ^ (2 ^ k) ≤ σ.size (s + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_mul]
    exact (Nat.pow_le_pow_left ih 2).trans (σ.size_sq_le (s + k))

/-- One step absorbs a factor up to `2 ^ σ.size s` into any nonempty tower. -/
theorem mul_tower_le (s k : ℕ) {x : ℕ} (hx : x ≤ 2 ^ σ.size s) :
    x * Nat.tower (k + 1) (σ.size s) ≤ Nat.tower (k + 1) (σ.size (s + 1)) := by
  refine (Nat.mul_le_mul_right _ hx).trans ((Nat.two_pow_mul_tower_le k _ _).trans ?_)
  apply Nat.monotone_tower
  rw [← Nat.two_mul]
  exact σ.two_mul_size_le s

/-- The scale with dimension `2 ^ (s + 1)` and size `(X + 2) ^ (2 ^ (s * (s + 1)))`
at level `s`. -/
def polynomial (X : ℕ) : GrowthScale where
  dimension s := 2 ^ (s + 1)
  size s := (X + 2) ^ (2 ^ (s * (s + 1)))
  two_le_dimension s := Nat.le_self_pow (Nat.succ_ne_zero s) 2
  dimension_le_size s := by
    refine (Nat.pow_le_pow_right Nat.two_pos ?_).trans
      (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _)
    exact le_trans s.lt_two_pow_self (Nat.pow_le_pow_right Nat.two_pos
      (Nat.le_mul_of_pos_right s (Nat.succ_pos s)))
  two_mul_dimension_le s := by rw [← Nat.pow_succ']
  size_pow_dimension_le s := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    apply Nat.pow_le_pow_right (by omega)
    apply Nat.pow_le_pow_right Nat.two_pos
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)

@[simp]
theorem polynomial_dimension (X s : ℕ) : (polynomial X).dimension s = 2 ^ (s + 1) :=
  (rfl)

/-- Closed formula for the size at an arbitrary level. -/
theorem polynomial_size (X s : ℕ) :
    (polynomial X).size s = (X + 2) ^ (2 ^ (s * (s + 1))) :=
  (rfl)

@[simp]
theorem polynomial_size_zero (X : ℕ) : (polynomial X).size 0 = X + 2 := by
  simp [polynomial_size]

/-- Exact growth from one level to the next. -/
theorem polynomial_size_succ (X s : ℕ) :
    (polynomial X).size (s + 1) = (polynomial X).size s ^ (2 ^ (2 * s + 2)) := by
  have hexp : (s + 1) * (s + 1 + 1) = s * (s + 1) + (2 * s + 2) := by ring
  simp only [polynomial_size, ← Nat.pow_mul, ← Nat.pow_add, hexp]

/-- For parameters at least two, the size is bounded by a power of the parameter itself. -/
theorem polynomial_size_le {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    (polynomial X).size s ≤ X ^ (2 ^ ((s + 1) ^ 2)) := by
  have h : X + 2 ≤ X ^ 2 := by
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_right X hX
    omega
  rw [polynomial_size]
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [← Nat.pow_mul, ← Nat.pow_succ']
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.pow_le_pow_right Nat.two_pos
  rw [Nat.pow_two, Nat.add_mul, Nat.one_mul]
  omega

end GrowthScale

end TauCeti
