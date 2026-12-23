/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Pointwise

/-!
# Pointwise sums and image diameters in seminormed groups

A point lies outside `s + closedBall 0 r` whenever the closed ball of radius `r` around it misses
`s`. This locates the support of a convolution with a kernel supported in `closedBall 0 r`.

Subtracting a point of `closedBall 0 r` from a point of `s` gives a point of the closed
`r`-thickening of `s`.

Adding a closed ball of radius `R₁` about `0` to an annulus `closedBall 0 R₂ \ ball 0 r` gives a
subset of the annulus `closedBall 0 (R₁ + R₂) \ ball 0 (r - R₁)`: the outer radius grows and the
inner radius shrinks by `R₁`. This locates the frequencies of a product of a function with
frequencies in a ball and a function with frequencies in an annulus.

## Main declarations

* `TauCeti.ediam_image_add_le` bounds the oscillation of a sum by the sum of the oscillations.
* `TauCeti.sum_ediam_image_add_le` sums this bound over a finite family of sets.
* `TauCeti.ediam_image_neg` shows that negation preserves oscillation.
* `TauCeti.notMem_add_closedBall_zero_of_disjoint`: a point whose closed `r`-ball misses `s` is
  not in `s + closedBall 0 r`.
* `TauCeti.closedBall_zero_add_diff_ball_subset`: the sum of a closed ball about `0` and an
  annulus lies in an annulus.
* `TauCeti.sub_mem_cthickening`: `x - t ∈ cthickening r s` for `x ∈ s` and `‖t‖ ≤ r`.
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

/-- The oscillation of a sum on a set is at most the sum of the two oscillations. -/
theorem ediam_image_add_le {α E : Type*} [SeminormedAddCommGroup E] (F G : α → E) (s : Set α) :
    ediam ((F + G) '' s) ≤ ediam (F '' s) + ediam (G '' s) := by
  refine le_trans (ediam_mono ?_) (ediam_add_le (F '' s) (G '' s))
  rintro _ ⟨x, hx, rfl⟩
  exact Set.add_mem_add (mem_image_of_mem F hx) (mem_image_of_mem G hx)

/-- The sum of oscillations over a finite family of sets is subadditive in the function. -/
theorem sum_ediam_image_add_le {α ι E : Type*} [SeminormedAddCommGroup E]
    (F G : α → E) (s : Finset ι) (A : ι → Set α) :
    ∑ i ∈ s, ediam ((F + G) '' A i) ≤
      (∑ i ∈ s, ediam (F '' A i)) + ∑ i ∈ s, ediam (G '' A i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ ediam_image_add_le F G _

/-- Negating a function preserves its oscillation on any set. -/
@[simp↓] theorem ediam_image_neg {α E : Type*} [AddGroup E] [PseudoEMetricSpace E]
    [IsIsometricVAdd E E] [IsIsometricVAdd Eᵃᵒᵖ E] (F : α → E) (s : Set α) :
    ediam ((-F) '' s) = ediam (F '' s) := by
  rw [Pi.neg_def, ← image_image (fun x : E ↦ -x) F, isometry_neg.ediam_image]

end TauCeti
