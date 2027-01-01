/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.GeomSum
import TauCeti.Algebra.LinearRecurrence.GeometricGrowth
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full multigrid and its error and work recursions

`TauCeti.fullMultigrid` starts with a given vector on the coarsest level. At each finer level
it prolongs the previous approximation and applies `r` steps of the level solver. The level
types and prolongation maps are arbitrary.

With an exact coarse solve, full multigrid computes approximations `ûₖ` on nested grids
with mesh sizes `hₖ = 2 hₖ₊₁`. On each finer level `ûₖ₊₁` is
obtained from the prolongation of `ûₖ` by `r` iterations of a level iteration contracting the
error by `ζ`. With `ρ = ζ ^ r` and `c hₖ₊₁` a bound on the distance between the discrete
solutions on consecutive levels, the errors `eₖ` satisfy `e₀ = 0` and
`eₖ₊₁ ≤ ρ (c hₖ₊₁ + eₖ)`. This file solves this scalar recursion: when `2 ρ < 1`, the error at
every level is of the order of the mesh size, `eₖ ≤ c ρ / (1 - 2 ρ) hₖ`, which is the scalar step
of the convergence theorem of full multigrid.

If the nonnegative level sizes grow geometrically by a factor of four up to a uniform constant,
the work of one cycle and the accumulated work of full multigrid are bounded by multiples of
the current level size, provided the number of recursive coarse cycles is less than four,
the cycle work satisfies `W₀ ≤ C n₀` and `Wₖ₊₁ ≤ C nₖ₊₁ + p Wₖ` with `C, p ≥ 0`,
and the accumulated work satisfies `Wh₀ ≤ r W₀` and `Whₖ₊₁ ≤ Whₖ + r Wₖ₊₁` with `r ≥ 0`.

The geometric-sum forms hold over ordered commutative semirings, and with equality over every
commutative semiring; the final bound is stated over a linearly ordered field.

## Main declarations

* `TauCeti.fullMultigrid_dyadic_error_le_geom_sum`: for `ρ ≥ 0`, `e₀ ≤ 0`, halving mesh sizes and
  `eₖ₊₁ ≤ ρ (c hₖ₊₁ + eₖ)`, the error satisfies `eₖ ≤ c ρ (∑ i < k, (2 ρ) ^ i) hₖ`.
* `TauCeti.fullMultigrid_dyadic_error_eq_geom_sum`: when `e₀ = 0` and the recursion holds with
  equality, `eₖ = c ρ (∑ i < k, (2 ρ) ^ i) hₖ`, so the previous bound is attained.
* `TauCeti.fullMultigrid_dyadic_error_le`: if moreover `c ≥ 0`, `h₀ ≥ 0` and `2 ρ < 1`, then
  `eₖ ≤ c ρ / (1 - 2 ρ) hₖ` for every `k`.

* `TauCeti.fullMultigrid_work_le`: for geometric level growth and the work recursions
  above, bounds both the work of one cycle and the accumulated work of full multigrid by
  constants times the level size.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Texts in Applied Mathematics 15, Springer, 2008, Theorem 6.7.1 and its proof, p. 170,
  and the proof of Proposition 6.7.4 with (6.7.3), (6.7.5)–(6.7.6), p. 171.
* B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC), `NASC/Multilevel.lean`
  (commit 609a366), for a related full multigrid error recursion.
-/

public section

open Finset

namespace TauCeti

section

variable {V : ℕ → Type*} (P : ∀ k, V k → V (k + 1))
  (step : ∀ k, V (k + 1) → V (k + 1)) (r : ℕ) (x₀ : V 0)

/-- Full multigrid with initial vector `x₀` and prolongation maps `P k`. The map `step k`
performs one iteration on level `k + 1`, with the right-hand side built into the map. -/
def fullMultigrid : ∀ k, V k
  | 0 => x₀
  | k + 1 => (step k)^[r] (P k (fullMultigrid k))

/-- On level zero, full multigrid returns the initial vector `x₀`. -/
@[simp]
theorem fullMultigrid_zero : fullMultigrid P step r x₀ 0 = x₀ := by
  rw [fullMultigrid]

/-- Prolong the previous approximation and iterate `r` times on the new level. -/
theorem fullMultigrid_succ (k : ℕ) :
    fullMultigrid P step r x₀ (k + 1) = (step k)^[r] (P k (fullMultigrid P step r x₀ k)) := by
  rw [fullMultigrid]

end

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

/-- **The full multigrid work bound** (Brenner–Scott, proof of Proposition 6.7.4).
Let the level sizes `nₖ` be nonnegative with `4^k nⱼ ≤ d 4^j nₖ` for `j ≤ k`.
Let `C, r ≥ 0` and `0 ≤ p < 4`. If the cycle work satisfies `W₀ ≤ C n₀` and
`Wₖ₊₁ ≤ C nₖ₊₁ + p Wₖ`, and the full multigrid work satisfies `Wh₀ ≤ r W₀` and
`Whₖ₊₁ ≤ Whₖ + r Wₖ₊₁`, then both work sequences are bounded linearly in the level size, with
`Wₖ ≤ 4 C d / (4 - p) nₖ` and `Whₖ ≤ 16 r C d² / (3 (4 - p)) nₖ`. -/
theorem fullMultigrid_work_le [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {n W Wh : ℕ → α} {C d p r : α} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hp0 : 0 ≤ p) (hp : p < 4) (hn0 : ∀ k, 0 ≤ n k)
    (hn : ∀ j k, j ≤ k → (4 : α) ^ k * n j ≤ d * 4 ^ j * n k)
    (hW0 : W 0 ≤ C * n 0) (hW : ∀ k, W (k + 1) ≤ C * n (k + 1) + p * W k)
    (hWh0 : Wh 0 ≤ r * W 0) (hWh : ∀ k, Wh (k + 1) ≤ Wh k + r * W (k + 1))
    (k : ℕ) : W k ≤ 4 * C * d / (4 - p) * n k ∧
      Wh k ≤ 16 * r * C * d ^ 2 / (3 * (4 - p)) * n k := by
  have hgap : 0 < 4 - p := sub_pos.mpr hp
  have hcycle := le_mul_of_affine_recursion_of_geometric_growth hC hp0 hp hn0 hn hW0 hW
  refine ⟨hcycle k, ?_⟩
  by_cases hd : d < 0
  · -- A negative growth factor is possible only when all level sizes vanish.
    have hnz (j : ℕ) : n j = 0 := by
      refine le_antisymm (le_of_mul_le_mul_left ?_ (by positivity : (0 : α) < 4 ^ j)) (hn0 j)
      rw [mul_zero]
      exact (hn j j le_rfl).trans
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd.le (by positivity))
          (hn0 j))
    have hlevel (j : ℕ) : r * W j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hr (by simpa [hnz j] using hcycle j)
    have hzero : Wh k ≤ 0 := by
      simpa using le_mul_of_affine_recursion_of_geometric_growth (C := 0) (p := 1)
        (q := 4) (d := d) (n := n) le_rfl zero_le_one (by norm_num) hn0 hn
        (by simpa using hWh0.trans (hlevel 0)) (fun j ↦ by
          simpa using (hWh j).trans (add_le_of_nonpos_right (hlevel (j + 1)))) k
    simpa [hnz k] using hzero
  have hd' : 0 ≤ d := le_of_not_gt hd
  let D := r * (4 * C * d / (4 - p))
  have hD : 0 ≤ D := mul_nonneg hr (div_nonneg (by positivity) hgap.le)
  have hlevel (j : ℕ) : r * W j ≤ D * n j := calc
    r * W j ≤ r * (4 * C * d / (4 - p) * n j) := mul_le_mul_of_nonneg_left (hcycle j) hr
    _ = D * n j := by simp only [D, mul_assoc]
  calc Wh k ≤ 4 * D * d / (4 - 1) * n k :=
        le_mul_of_affine_recursion_of_geometric_growth hD zero_le_one (by norm_num)
          hn0 hn (hWh0.trans (hlevel 0))
          (fun j ↦ by
            simpa only [one_mul, add_comm] using
              (hWh j).trans (add_le_add_right (hlevel (j + 1)) (Wh j))) k
    _ = 16 * r * C * d ^ 2 / (3 * (4 - p)) * n k := by
      simp only [D, div_eq_mul_inv, mul_inv_rev]
      ring

end TauCeti
