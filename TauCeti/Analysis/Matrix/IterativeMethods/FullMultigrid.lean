/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full multigrid error recursion

Full multigrid computes approximations `ûₖ` on a sequence of nested grids with mesh sizes
`hₖ = 2 hₖ₊₁`: the coarsest problem is solved exactly, and on each finer level `ûₖ₊₁` is
obtained from the prolongation of `ûₖ` by `r` iterations of a level iteration contracting the
error by `ζ`. With `ρ = ζ ^ r` and `c hₖ₊₁` a bound on the distance between the discrete
solutions on consecutive levels, the errors `eₖ` satisfy `e₀ = 0` and
`eₖ₊₁ ≤ ρ (c hₖ₊₁ + eₖ)`. This file solves this scalar recursion: when `2 ρ < 1`, the error at
every level is of the order of the mesh size, `eₖ ≤ c ρ / (1 - 2 ρ) hₖ`, which is the scalar step
of the convergence theorem of full multigrid.

The geometric-sum forms hold over ordered commutative semirings, and with equality over every
commutative semiring; the final bound is stated over a linearly ordered field.

## Main declarations

* `TauCeti.fullMultigrid_dyadic_error_le_geom_sum`: for `ρ ≥ 0`, `e₀ ≤ 0`, halving mesh sizes and
  `eₖ₊₁ ≤ ρ (c hₖ₊₁ + eₖ)`, the error satisfies `eₖ ≤ c ρ (∑ i < k, (2 ρ) ^ i) hₖ`.
* `TauCeti.fullMultigrid_dyadic_error_eq_geom_sum`: when `e₀ = 0` and the recursion holds with
  equality, `eₖ = c ρ (∑ i < k, (2 ρ) ^ i) hₖ`, so the previous bound is attained.
* `TauCeti.fullMultigrid_dyadic_error_le`: if moreover `c ≥ 0`, `h₀ ≥ 0` and `2 ρ < 1`, then
  `eₖ ≤ c ρ / (1 - 2 ρ) hₖ` for every `k`.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Texts in Applied Mathematics 15, Springer, 2008, Theorem 6.7.1 and its proof, p. 170.
-/

public section

open Finset

namespace TauCeti

variable {α : Type*}

/-- The algebraic step of the full multigrid recursion: with `hₖ = 2 hₖ₊₁`, adding the level
discrepancy `c hₖ₊₁` to the bound `c ρ (∑ i < k, (2 ρ) ^ i) hₖ` and contracting by `ρ` gives the
bound at the next level. -/
private theorem fullMultigrid_dyadic_step [CommSemiring α] {h : ℕ → α} {c ρ : α} {k : ℕ}
    (hh : h k = 2 * h (k + 1)) :
    ρ * (c * h (k + 1) + c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k) =
      c * ρ * (∑ i ∈ range (k + 1), (2 * ρ) ^ i) * h (k + 1) := by
  rw [geom_sum_succ, hh]
  ring

/-- **The full multigrid recursion, geometric-sum form.** Let `ρ ≥ 0` and let the mesh sizes
halve, `hₖ = 2 hₖ₊₁`. If `e₀ ≤ 0` and `eₖ₊₁ ≤ ρ (c hₖ₊₁ + eₖ)` for every `k`, then
`eₖ ≤ c ρ (∑ i < k, (2 ρ) ^ i) hₖ` for every `k`. -/
theorem fullMultigrid_dyadic_error_le_geom_sum [CommSemiring α] [PartialOrder α]
    [IsOrderedRing α] {e h : ℕ → α} {c ρ : α} (hρ : 0 ≤ ρ) (hh : ∀ k, h k = 2 * h (k + 1))
    (he0 : e 0 ≤ 0) (he : ∀ k, e (k + 1) ≤ ρ * (c * h (k + 1) + e k)) (k : ℕ) :
    e k ≤ c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k := by
  induction k with
  | zero => simpa using he0
  | succ k ih =>
    calc e (k + 1) ≤ ρ * (c * h (k + 1) + e k) := he k
      _ ≤ ρ * (c * h (k + 1) + c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k) := by gcongr
      _ = _ := fullMultigrid_dyadic_step (hh k)

/-- **The full multigrid recursion with equality.** Let the mesh sizes halve, `hₖ = 2 hₖ₊₁`.
If `e₀ = 0` and `eₖ₊₁ = ρ (c hₖ₊₁ + eₖ)` for every `k`, then
`eₖ = c ρ (∑ i < k, (2 ρ) ^ i) hₖ` for every `k`. -/
theorem fullMultigrid_dyadic_error_eq_geom_sum [CommSemiring α] {e h : ℕ → α} {c ρ : α}
    (hh : ∀ k, h k = 2 * h (k + 1)) (he0 : e 0 = 0)
    (he : ∀ k, e (k + 1) = ρ * (c * h (k + 1) + e k)) (k : ℕ) :
    e k = c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k := by
  induction k with
  | zero => simpa using he0
  | succ k ih => rw [he k, ih, fullMultigrid_dyadic_step (hh k)]

/-- **The full multigrid error bound** (Brenner–Scott, proof of Theorem 6.7.1). Let `c ≥ 0`,
`ρ ≥ 0` with `2 ρ < 1`, and let the mesh sizes satisfy `h₀ ≥ 0` and `hₖ = 2 hₖ₊₁`. If `e₀ ≤ 0`
and `eₖ₊₁ ≤ ρ (c hₖ₊₁ + eₖ)` for every `k`, then `eₖ ≤ c ρ / (1 - 2 ρ) hₖ` for every `k`.
For full multigrid, `ρ = ζ ^ r` is the contraction of `r` steps of a level iteration with
contraction number `ζ`. -/
theorem fullMultigrid_dyadic_error_le [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {e h : ℕ → α} {c ρ : α} (hc : 0 ≤ c) (hρ : 0 ≤ ρ) (hρ2 : 2 * ρ < 1) (hh0 : 0 ≤ h 0)
    (hh : ∀ k, h k = 2 * h (k + 1)) (he0 : e 0 ≤ 0)
    (he : ∀ k, e (k + 1) ≤ ρ * (c * h (k + 1) + e k)) (k : ℕ) :
    e k ≤ c * ρ / (1 - 2 * ρ) * h k := by
  have hhk : 0 ≤ h k := by
    induction k with
    | zero => exact hh0
    | succ k ih => exact nonneg_of_mul_nonneg_right (hh k ▸ ih) two_pos
  have hsum : ∑ i ∈ range k, (2 * ρ) ^ i ≤ 1 / (1 - 2 * ρ) := by
    simpa only [range_eq_Ico, pow_zero] using geom_sum_Ico_le_of_lt_one (m := 0) (n := k)
      (by positivity) hρ2
  calc e k ≤ c * ρ * (∑ i ∈ range k, (2 * ρ) ^ i) * h k :=
        fullMultigrid_dyadic_error_le_geom_sum hρ hh he0 he k
    _ ≤ c * ρ * (1 / (1 - 2 * ρ)) * h k := by gcongr
    _ = c * ρ / (1 - 2 * ρ) * h k := by rw [mul_one_div]

end TauCeti
