/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Pointwise
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Algebra.Group.Pointwise.Set.Pow

/-!
# Pointwise sums and image diameters in seminormed groups

A point lies outside `s + closedBall 0 r` whenever the closed ball of radius `r` around it misses
`s`. This locates the support of a convolution with a kernel supported in `closedBall 0 r`.

Subtracting a point of `closedBall 0 r` from a point of `s` gives a point of the closed
`r`-thickening of `s`.

If `Q` is compact and the Hausdorff distance from `P` to `Q` is finite, adding the closed ball
of that radius about zero to `Q` gives a set containing `P`.

Adding a closed ball of radius `R₁` about `0` to an annulus `closedBall 0 R₂ \ ball 0 r` gives a
subset of the annulus `closedBall 0 (R₁ + R₂) \ ball 0 (r - R₁)`: the outer radius grows and the
inner radius shrinks by `R₁`. This locates the frequencies of a product of a function with
frequencies in a ball and a function with frequencies in an annulus.

## Main declarations

* `TauCeti.ediam_image_mul_le` and `TauCeti.ediam_image_add_le` bound the oscillation of a product
  or sum by the sum of the oscillations.
* `TauCeti.sum_ediam_image_mul_le` and `TauCeti.sum_ediam_image_add_le` sum these bounds over a
  finite family of sets.
* `TauCeti.notMem_add_closedBall_zero_of_disjoint`: a point whose closed `r`-ball misses `s` is
  not in `s + closedBall 0 r`.
* `TauCeti.closedBall_zero_add_diff_ball_subset`: the sum of a closed ball about `0` and an
  annulus lies in an annulus.
* `IsCompact.subset_add_closedBall_hausdorffDist`: a set lies in a compact set plus the
  closed ball whose radius is their Hausdorff distance, when that distance is finite.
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

/-- A set lies within its Hausdorff distance of a compact set `Q`, when that distance is
finite: `P ⊆ Q + closedBall 0 (hausdorffDist P Q)`. -/
theorem _root_.IsCompact.subset_add_closedBall_hausdorffDist {E : Type*}
    [SeminormedAddCommGroup E]
    {P Q : Set E} (hQ : IsCompact Q) (hPQ : hausdorffEDist P Q ≠ ⊤) :
    P ⊆ Q + closedBall 0 (hausdorffDist P Q) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ :=
    hQ.exists_infDist_eq_dist (nonempty_of_hausdorffEDist_ne_top ⟨x, hx⟩ hPQ) x
  refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
  rw [mem_closedBall_zero_iff, ← dist_eq_norm, ← hxy]
  exact infDist_le_hausdorffDist_of_mem hx hPQ

/-- Subtracting a point of `closedBall 0 r` from a point of `s` moves it by at most `r`, so the
difference stays in the closed `r`-thickening of `s`. This locates the points read by a convolution
with a kernel supported in `closedBall 0 r`. -/
theorem sub_mem_cthickening {E : Type*} [SeminormedAddCommGroup E] {s : Set E} {x t : E} {r : ℝ}
    (hx : x ∈ s) (ht : t ∈ closedBall (0 : E) r) : x - t ∈ cthickening r s := by
  refine mem_cthickening_of_dist_le _ x _ _ hx ?_
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact mem_closedBall_zero_iff.1 ht

/-- The oscillation of a product on a set is at most the sum of the two oscillations. -/
@[to_additive /-- The oscillation of a sum on a set is at most the sum of the two oscillations. -/]
theorem ediam_image_mul_le {α E : Type*} [SeminormedCommGroup E] (F G : α → E) (s : Set α) :
    ediam ((F * G) '' s) ≤ ediam (F '' s) + ediam (G '' s) := by
  refine le_trans (ediam_mono ?_) (ediam_mul_le (F '' s) (G '' s))
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mul_mem_mul (mem_image_of_mem F hx) (mem_image_of_mem G hx)

/-- Over a finite family of sets, the sum of oscillations of a product is bounded by the
sum of the oscillations of both factors. -/
@[to_additive /-- The sum of oscillations over a finite family of sets is subadditive in the
function. -/]
theorem sum_ediam_image_mul_le {α ι E : Type*} [SeminormedCommGroup E]
    (F G : α → E) (s : Finset ι) (A : ι → Set α) :
    ∑ i ∈ s, ediam ((F * G) '' A i) ≤
      (∑ i ∈ s, ediam (F '' A i)) + ∑ i ∈ s, ediam (G '' A i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ ediam_image_mul_le F G _

end TauCeti

namespace Set

/-- Iterated pointwise almost periods: if every `x ∈ A` translates `h : G → E` by at most `δ` at
every point, then every `x ∈ A ^ j` translates `h` by at most `j * δ` at every point. -/
@[to_additive
/-- Iterated pointwise almost periods (additive): if every `x ∈ A` satisfies
`‖h (-x + y) - h y‖ ≤ δ` for all `y`, then every `x ∈ j • A` satisfies
`‖h (-x + y) - h y‖ ≤ j * δ` for all `y`. -/]
theorem norm_comp_inv_mul_sub_le_of_mem_pow {G E : Type*} [Group G] [SeminormedAddGroup E]
    {h : G → E} {A : Set G} {δ : ℝ} (hA : ∀ x ∈ A, ∀ y, ‖h (x⁻¹ * y) - h y‖ ≤ δ) (j : ℕ)
    {x : G} (hx : x ∈ A ^ j) (y : G) :
    ‖h (x⁻¹ * y) - h y‖ ≤ j * δ := by
  rcases eq_or_ne j 0 with rfl | hj
  · rw [pow_zero, Set.mem_one] at hx
    simp [hx]
  have hA_nonempty : A.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty, empty_pow hj] at hx
  obtain ⟨a₀, ha₀⟩ := hA_nonempty
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hA a₀ ha₀ 1)
  have hbound : (⨆ z, ‖h (x⁻¹ * z) - h z‖ₑ) ≤ j • ENNReal.ofReal δ :=
    Set.comp_inv_mul_sub_le_of_mem_pow (ν := fun f : G → E ↦ ⨆ z, ‖f z‖ₑ) (by simp)
      (fun f g ↦ iSup_le fun z ↦ (eNorm_add_le (f z) (g z)).trans
        (add_le_add (le_iSup (fun z ↦ ‖f z‖ₑ) z) (le_iSup (fun z ↦ ‖g z‖ₑ) z)))
      (fun f g ↦ (Equiv.mulLeft g).iSup_comp (g := fun z ↦ ‖f z‖ₑ))
      (fun a ha ↦ iSup_le fun z ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hA a ha z))
      j hx
  have hy : ‖h (x⁻¹ * y) - h y‖ₑ ≤ ENNReal.ofReal ((j : ℝ) * δ) :=
    (le_iSup (fun z ↦ ‖h (x⁻¹ * z) - h z‖ₑ) y).trans
      (hbound.trans_eq (by rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]))
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg j) hδ₀)).1
    (by rwa [ofReal_norm])

end Set
