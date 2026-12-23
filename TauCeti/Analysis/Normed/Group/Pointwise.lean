/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Pointwise sums with closed balls in seminormed groups

A point lies outside `s + closedBall 0 r` whenever the closed ball of radius `r` around it misses
`s`. This locates the support of a convolution with a kernel supported in `closedBall 0 r`.

Subtracting a point of `closedBall 0 r` from a point of `s` gives a point of the closed
`r`-thickening of `s`.

Adding a closed ball of radius `R₁` about `0` to an annulus `closedBall 0 R₂ \ ball 0 r` gives a
subset of the annulus `closedBall 0 (R₁ + R₂) \ ball 0 (r - R₁)`: the outer radius grows and the
inner radius shrinks by `R₁`. This locates the frequencies of a product of a function with
frequencies in a ball and a function with frequencies in an annulus.

## Main declarations

* `TauCeti.notMem_add_closedBall_zero_of_disjoint`: a point whose closed `r`-ball misses `s` is
  not in `s + closedBall 0 r`.
* `TauCeti.closedBall_zero_add_diff_ball_subset`: the sum of a closed ball about `0` and an
  annulus lies in an annulus.
* `TauCeti.sub_mem_cthickening`: `x - t ∈ cthickening r s` for `x ∈ s` and `‖t‖ ≤ r`.
* `Set.norm_comp_inv_mul_sub_le_of_mem_pow`, `Set.norm_comp_neg_add_sub_le_of_mem_nsmul`: iterated
  pointwise almost-period bounds along powers (or multiples) of a set.
-/

public section

open Metric Set
open scoped Pointwise

namespace TauCeti

/-- A point whose closed ball of radius `r` misses `s` is not in `s + closedBall 0 r`. -/
theorem notMem_add_closedBall_zero_of_disjoint {E : Type*} [SeminormedAddCommGroup E]
    {s : Set E} {y : E} {r : ℝ} (hy : Disjoint (closedBall y r) s) :
    y ∉ s + closedBall (0 : E) r := by
  rintro ⟨b, hb, a, ha, rfl⟩
  refine hy.notMem_of_mem_left ?_ hb
  rw [mem_closedBall, dist_eq_norm]
  simpa [norm_neg] using ha

/-- The sum of the closed ball of radius `R₁` about `0` and the annulus
`closedBall 0 R₂ \ ball 0 r` lies in the annulus `closedBall 0 (R₁ + R₂) \ ball 0 (r - R₁)`. -/
theorem closedBall_zero_add_diff_ball_subset {E : Type*} [SeminormedAddCommGroup E]
    (R₁ R₂ r : ℝ) :
    closedBall (0 : E) R₁ + (closedBall 0 R₂ \ ball 0 r) ⊆
      closedBall 0 (R₁ + R₂) \ ball 0 (r - R₁) := by
  rintro _ ⟨x, hx, y, ⟨hy, hy'⟩, rfl⟩
  simp only [mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_sdiff] at hx hy hy' ⊢
  have := norm_sub_le (x + y) x
  rw [add_sub_cancel_left] at this
  exact ⟨(norm_add_le x y).trans (add_le_add hx hy), by linarith⟩

/-- Subtracting a point of `closedBall 0 r` from a point of `s` moves it by at most `r`, so the
difference stays in the closed `r`-thickening of `s`. This locates the points read by a convolution
with a kernel supported in `closedBall 0 r`. -/
theorem sub_mem_cthickening {E : Type*} [SeminormedAddCommGroup E] {s : Set E} {x t : E} {r : ℝ}
    (hx : x ∈ s) (ht : t ∈ closedBall (0 : E) r) : x - t ∈ cthickening r s := by
  refine mem_cthickening_of_dist_le _ x _ _ hx ?_
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact mem_closedBall_zero_iff.1 ht

end TauCeti

namespace Set

/-- Iterated pointwise almost periods: if every `x ∈ A` translates `h : G → E` by at most `δ` at
every point, then every `x ∈ A ^ j` translates `h` by at most `j * δ` at every point. -/
@[to_additive
/-- Iterated pointwise almost periods (additive): if every `x ∈ A` satisfies
`‖h (-x + y) - h y‖ ≤ δ` for all `y`, then every `x ∈ j • A` satisfies
`‖h (-x + y) - h y‖ ≤ j * δ` for all `y`. -/]
theorem norm_comp_inv_mul_sub_le_of_mem_pow {G E : Type*} [Group G] [SeminormedAddCommGroup E]
    {h : G → E} {A : Set G} {δ : ℝ} (hA : ∀ x ∈ A, ∀ y, ‖h (x⁻¹ * y) - h y‖ ≤ δ) (j : ℕ)
    {x : G} (hx : x ∈ A ^ j) (y : G) :
    ‖h (x⁻¹ * y) - h y‖ ≤ j * δ := by
  induction j generalizing x y with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    simp [hx]
  | succ j ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    calc ‖h ((u * v)⁻¹ * y) - h y‖
        = ‖(h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)) + (h (u⁻¹ * y) - h y)‖ := by simp [mul_assoc]
      _ ≤ ‖h (v⁻¹ * (u⁻¹ * y)) - h (u⁻¹ * y)‖ + ‖h (u⁻¹ * y) - h y‖ := norm_add_le _ _
      _ ≤ δ + j * δ := add_le_add (hA v hv _) (ih hu y)
      _ = (j + 1 : ℕ) * δ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end Set
