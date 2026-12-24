/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Margin

-- Proof-only: the convex hull of a difference of sets.
import Mathlib.Analysis.Convex.Combination

/-!
# The maximum affine margin is half the distance between the hulls

Let `x : ι → E` be a nonempty finite family of points of a real inner product space with real
labels `y : ι → ℝ`. The affine margin of a pair `(w, b)` is the least value of
`y i * (⟪w, x i⟫ + b)` (`TauCeti.affineMargin`): for labels `±1` it is positive exactly when every
affine score `⟪w, x i⟫ + b` is nonzero and has the sign of its label `y i`, and for `‖w‖ = 1` it is
then the least distance from a point to the decision boundary `{z | ⟪w, z⟫ + b = 0}`.

Write `P` and `N` for the convex hulls of the points labelled `1` and `-1`, and
`δ = Metric.infDist 0 (P - N)` for the distance between the two hulls. This file proves that, for
labels `±1` with both labels present, the largest affine margin of a pair `(w, b)` with `‖w‖ ≤ 1`
is `δ / 2` (`TauCeti.isGreatest_affineMargin`).

Both directions go through the finite family of differences `x i - x j`, `i` labelled `1` and `j`
labelled `-1`, whose convex hull is `P - N` (`convexHull_sub`). The upper bound
(`TauCeti.affineMargin_le_infDist_div_two`) holds for arbitrary real labels: twice the affine
margin of `(w, b)` is at most the homogeneous margin `TauCeti.margin` of `w` on the differences, so
`TauCeti.margin_le_inner_of_mem_convexHull` and `TauCeti.margin_le_infDist` bound it. The
attainment applies the maximum homogeneous margin `TauCeti.isGreatest_margin` to the differences:
a direction `w` of margin `δ` on the differences, with the offset `b` chosen so that `-b` is the
least score `⟪w, x i⟫` of a point labelled `1` minus `δ / 2`, has affine margin `δ / 2`. When
`δ > 0` this places the decision boundary halfway between the two classes.

Both labels are needed for the attainment and the bound: with the label `1` only, the pairs
`(0, b)` have affine margin `b`, which is unbounded. Labels `±1` are needed for the attainment: a
point labelled `0` makes every affine margin at most `0`, whatever the distance between the
hulls.

This is the maximum-margin problem of an affine classifier, as in Shalev-Shwartz and
Ben-David, *Understanding Machine Learning*, Lemma 15.2, and Mohri, Rostamizadeh and Talwalkar,
*Foundations of Machine Learning*, §5.2.1; its hard-margin form minimizes `‖w‖` over the pairs of
affine margin at least `1`.

## Main definitions

* `TauCeti.affineMargin x y w b`: the least value of `y i * (⟪w, x i⟫ + b)` over a nonempty finite
  family of labelled points.

## Main results

* `TauCeti.le_affineMargin_iff`, `TauCeti.lt_affineMargin_iff`, `TauCeti.affineMargin_le_iff`,
  `TauCeti.affineMargin_lt_iff`, `TauCeti.affineMargin_le`, `TauCeti.exists_affineMargin_eq`: the
  affine margin is the least of the values `y i * (⟪w, x i⟫ + b)`.
* `TauCeti.affineMargin_zero_zero`, `TauCeti.affineMargin_smul_of_nonneg`: the pair `(0, 0)` has
  affine margin `0`, and the affine margin is positively homogeneous in the pair.
* `TauCeti.sub_le_mul_inner_add_of_move`: moving a point `x` to `x'` lowers the value
  `y * (⟪w, x⟫ + b)` by at most `|y| * ‖x' - x‖ * ‖w‖`.
* `TauCeti.two_mul_affineMargin_le_inner_sub`: twice the affine margin of `(w, b)` is at most
  `⟪w, p - q⟫` for `p` in the hull of the points labelled `1` and `q` in the hull of those labelled
  `-1`.
* `TauCeti.affineMargin_le_infDist_div_two`: for `‖w‖ ≤ 1` and both labels present, the affine
  margin is at most half the distance between the hulls.
* `TauCeti.isGreatest_affineMargin`: for labels `±1` with both labels present, the maximum affine
  margin over `‖w‖ ≤ 1` is half the distance between the hulls.
-/

public section

open Finset Metric Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] [Nonempty ι]

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine margin of the pair `(w, b)` on the labelled points `x` with labels `y`: the least
value of `y i * (⟪w, x i⟫ + b)`. -/
noncomputable def affineMargin (x : ι → E) (y : ι → ℝ) (w : E) (b : ℝ) : ℝ :=
  univ.inf' univ_nonempty fun i => y i * (⟪w, x i⟫ + b)

/-- The affine margin of `(w, b)` is the infimum over `Finset.univ` of the values
`y i * (⟪w, x i⟫ + b)`. -/
theorem affineMargin_def (x : ι → E) (y : ι → ℝ) (w : E) (b : ℝ) :
    affineMargin x y w b = univ.inf' univ_nonempty fun i => y i * (⟪w, x i⟫ + b) :=
  (rfl)

/-- A real number is at most the affine margin of `(w, b)` if and only if it is at most each value
`y i * (⟪w, x i⟫ + b)`. -/
@[simp]
theorem le_affineMargin_iff {x : ι → E} {y : ι → ℝ} {w : E} {b r : ℝ} :
    r ≤ affineMargin x y w b ↔ ∀ i, r ≤ y i * (⟪w, x i⟫ + b) := by
  simp [affineMargin_def]

/-- A real number is less than the affine margin of `(w, b)` if and only if it is less than each
value `y i * (⟪w, x i⟫ + b)`. -/
@[simp]
theorem lt_affineMargin_iff {x : ι → E} {y : ι → ℝ} {w : E} {b r : ℝ} :
    r < affineMargin x y w b ↔ ∀ i, r < y i * (⟪w, x i⟫ + b) := by
  simp [affineMargin_def]

/-- The affine margin of `(w, b)` is at most a real number `r` if and only if some value
`y i * (⟪w, x i⟫ + b)` is at most `r`. -/
@[simp]
theorem affineMargin_le_iff {x : ι → E} {y : ι → ℝ} {w : E} {b r : ℝ} :
    affineMargin x y w b ≤ r ↔ ∃ i, y i * (⟪w, x i⟫ + b) ≤ r := by
  simp [affineMargin_def]

/-- The affine margin of `(w, b)` is less than a real number `r` if and only if some value
`y i * (⟪w, x i⟫ + b)` is less than `r`. -/
@[simp]
theorem affineMargin_lt_iff {x : ι → E} {y : ι → ℝ} {w : E} {b r : ℝ} :
    affineMargin x y w b < r ↔ ∃ i, y i * (⟪w, x i⟫ + b) < r := by
  simp [affineMargin_def]

/-- The affine margin of `(w, b)` is at most each value `y i * (⟪w, x i⟫ + b)`. -/
theorem affineMargin_le (x : ι → E) (y : ι → ℝ) (w : E) (b : ℝ) (i : ι) :
    affineMargin x y w b ≤ y i * (⟪w, x i⟫ + b) :=
  le_affineMargin_iff.1 le_rfl i

/-- The affine margin of `(w, b)` is attained: it is the value `y i * (⟪w, x i⟫ + b)` for some
`i`. -/
theorem exists_affineMargin_eq (x : ι → E) (y : ι → ℝ) (w : E) (b : ℝ) :
    ∃ i, affineMargin x y w b = y i * (⟪w, x i⟫ + b) :=
  let ⟨i, _, h⟩ := exists_mem_eq_inf' univ_nonempty fun i => y i * (⟪w, x i⟫ + b)
  ⟨i, h⟩

/-- The pair `(0, 0)` has affine margin `0` on every labelled family. -/
@[simp]
theorem affineMargin_zero_zero (x : ι → E) (y : ι → ℝ) : affineMargin x y 0 0 = 0 := by
  simp [affineMargin_def]

/-- Scaling the pair `(w, b)` by a nonnegative real number scales the affine margin by that
number. -/
theorem affineMargin_smul_of_nonneg (x : ι → E) (y : ι → ℝ) (w : E) (b : ℝ) {c : ℝ}
    (hc : 0 ≤ c) : affineMargin x y (c • w) (c * b) = c * affineMargin x y w b := by
  have h : ∀ i, y i * (⟪c • w, x i⟫ + c * b) = c * (y i * (⟪w, x i⟫ + b)) := fun i => by
    rw [real_inner_smul_left]
    ring
  simp only [affineMargin_def, h]
  exact (apply_inf'_eq_inf'_comp univ_nonempty (fun t => c * t) fun _ _ =>
    (monotone_mul_left_of_nonneg hc).map_min).symm

/-- **Moving a point.** Moving the point `x` to `x'` lowers the value `y * (⟪w, x⟫ + b)` of the
pair `(w, b)` by at most `|y| * ‖x' - x‖ * ‖w‖`. -/
theorem sub_le_mul_inner_add_of_move (w : E) (b y : ℝ) (x x' : E) :
    y * (⟪w, x⟫ + b) - |y| * ‖x' - x‖ * ‖w‖ ≤ y * (⟪w, x'⟫ + b) := by
  have h : y * (⟪w, x'⟫ + b) = y * (⟪w, x⟫ + b) + y * ⟪w, x' - x⟫ := by
    rw [inner_sub_right]
    ring
  have h2 : |y * ⟪w, x' - x⟫| ≤ |y| * ‖x' - x‖ * ‖w‖ := by
    rw [abs_mul, mul_assoc, mul_comm ‖x' - x‖]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
  linarith [neg_abs_le (y * ⟪w, x' - x⟫)]

omit [Fintype ι] [Nonempty ι] in
/-- The convex hull of the differences `x i - x j`, `i` labelled `1` and `j` labelled `-1`, is the
difference of the convex hulls of the points labelled `1` and `-1`. -/
private theorem convexHull_range_sub_eq (x : ι → E) (y : ι → ℝ) :
    convexHull ℝ (range fun k : {i // y i = 1} × {j // y j = -1} => x k.1 - x k.2) =
      convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1}) := by
  rw [← convexHull_sub, ← image2_sub, image2_image_left, image2_image_right, image2_eq_range]
  -- The two sides differ only in the index type: `image2_eq_range` indexes by
  -- `↥{i | y i = 1} × ↥{j | y j = -1}`, which is `{i // y i = 1} × {j // y j = -1}` by
  -- definition (`Set.coe_ofPred`). `rw` cannot change it, since the family depends on it.
  rfl

/-- Twice the affine margin of `(w, b)` is at most the margin of `w` on the differences
`x i - x j`, `i` labelled `1` and `j` labelled `-1`. -/
private theorem two_mul_affineMargin_le_margin_sub (x : ι → E) (y : ι → ℝ) (w : E) (b : ℝ)
    [Nonempty ({i // y i = 1} × {j // y j = -1})] :
    2 * affineMargin x y w b ≤
      margin (fun k : {i // y i = 1} × {j // y j = -1} => x k.1 - x k.2) w := by
  refine le_margin_iff.2 fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ?_
  have h₁ := affineMargin_le x y w b i
  have h₂ := affineMargin_le x y w b j
  rw [hi, one_mul] at h₁
  rw [hj, neg_one_mul] at h₂
  rw [inner_sub_right]
  linarith

/-- Twice the affine margin of `(w, b)` is at most `⟪w, p - q⟫` for every point `p` of the convex
hull of the points labelled `1` and every point `q` of the convex hull of the points labelled
`-1`. The labels are arbitrary real numbers. -/
theorem two_mul_affineMargin_le_inner_sub (x : ι → E) (y : ι → ℝ) (w : E) (b : ℝ) {p q : E}
    (hp : p ∈ convexHull ℝ (x '' {i | y i = 1}))
    (hq : q ∈ convexHull ℝ (x '' {i | y i = -1})) :
    2 * affineMargin x y w b ≤ ⟪w, p - q⟫ := by
  obtain ⟨-, i, hi, -⟩ := convexHull_nonempty_iff.1 ⟨p, hp⟩
  obtain ⟨-, j, hj, -⟩ := convexHull_nonempty_iff.1 ⟨q, hq⟩
  have : Nonempty ({i // y i = 1} × {j // y j = -1}) := ⟨(⟨i, hi⟩, ⟨j, hj⟩)⟩
  exact (two_mul_affineMargin_le_margin_sub x y w b).trans <|
    margin_le_inner_of_mem_convexHull _ w <|
      (convexHull_range_sub_eq x y).symm ▸ Set.sub_mem_sub hp hq

/-- **Upper bound on the affine margin.** If both labels `1` and `-1` occur, a pair `(w, b)` with
`‖w‖ ≤ 1` has affine margin at most half the distance between the convex hulls of the points
labelled `1` and `-1`. The other labels are arbitrary real numbers. -/
theorem affineMargin_le_infDist_div_two (x : ι → E) (y : ι → ℝ) (hpos : ∃ i, y i = 1)
    (hneg : ∃ i, y i = -1) {w : E} (hw : ‖w‖ ≤ 1) (b : ℝ) :
    affineMargin x y w b ≤
      infDist 0 (convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1})) / 2 := by
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨j, hj⟩ := hneg
  have : Nonempty ({i // y i = 1} × {j // y j = -1}) := ⟨(⟨i, hi⟩, ⟨j, hj⟩)⟩
  rw [le_div_iff₀ two_pos, mul_comm, ← convexHull_range_sub_eq x y]
  exact (two_mul_affineMargin_le_margin_sub x y w b).trans (margin_le_infDist _ hw)

/-- For labels `±1`, if `r ≤ ⟪w, x i - x j⟫` whenever `i` is labelled `1` and `j` is labelled
`-1`, and some point is labelled `1`, then some offset `b` gives `(w, b)` affine margin at least
`r / 2`. -/
private theorem exists_div_two_le_affineMargin (x : ι → E) (y : ι → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (hpos : ∃ i, y i = 1) {w : E} {r : ℝ}
    (hr : ∀ i j, y i = 1 → y j = -1 → r ≤ ⟪w, x i - x j⟫) :
    ∃ b, r / 2 ≤ affineMargin x y w b := by
  obtain ⟨i, hi⟩ := hpos
  -- The offset makes `-b` the least score `⟪w, x i⟫` of a point labelled `1`, minus `r / 2`.
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image ({i | y i = 1} : Finset ι) (fun i => ⟪w, x i⟫)
    ⟨i, by simpa using hi⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmin
  refine ⟨r / 2 - ⟪w, x i₀⟫, le_affineMargin_iff.2 fun k => ?_⟩
  rcases hy k with hk | hk
  · have := hmin k hk
    rw [hk]
    linarith
  · have := hr i₀ k hi₀ hk
    rw [inner_sub_right] at this
    rw [hk]
    linarith

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The maximum affine margin is half the distance between the hulls.** For labels `±1` with
both labels present, the affine margins of the pairs `(w, b)` with `‖w‖ ≤ 1` have greatest element
`δ / 2`, where `δ` is the distance from the origin to `P - N`, `P` and `N` the convex hulls of the
points labelled `1` and `-1`: `δ` is the distance between the two hulls. -/
theorem isGreatest_affineMargin (x : ι → E) (y : ι → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hpos : ∃ i, y i = 1) (hneg : ∃ i, y i = -1) :
    IsGreatest {m | ∃ w b, ‖w‖ ≤ 1 ∧ affineMargin x y w b = m}
      (infDist 0 (convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1})) / 2) := by
  refine ⟨?_, ?_⟩
  · -- Attainment: a maximizing direction for the differences `x i - x j`, whose convex hull is
    -- `P - N`, with a suitable offset.
    obtain ⟨i, hi⟩ := hpos
    obtain ⟨j, hj⟩ := hneg
    have : Nonempty ({i // y i = 1} × {j // y j = -1}) := ⟨(⟨i, hi⟩, ⟨j, hj⟩)⟩
    set d : {i // y i = 1} × {j // y j = -1} → E := fun k => x k.1 - x k.2
    have hhull := convexHull_range_sub_eq x y
    obtain ⟨w, hw, hmargin⟩ := (isGreatest_margin d).1.1
    rw [hhull] at hmargin
    have hw : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    have hr : ∀ i j, y i = 1 → y j = -1 →
        infDist 0 (convexHull ℝ (x '' {i | y i = 1}) - convexHull ℝ (x '' {i | y i = -1})) ≤
          ⟪w, x i - x j⟫ := fun i j hi hj => by
      rw [← hmargin]
      exact margin_le_inner d w (⟨i, hi⟩, ⟨j, hj⟩)
    obtain ⟨b, hb⟩ := exists_div_two_le_affineMargin x y hy ⟨i, hi⟩ hr
    exact ⟨w, b, hw, le_antisymm (affineMargin_le_infDist_div_two x y ⟨i, hi⟩ ⟨j, hj⟩ hw b) hb⟩
  · rintro _ ⟨w, b, hw, rfl⟩
    exact affineMargin_le_infDist_div_two x y hpos hneg hw b

end Normed

end TauCeti
