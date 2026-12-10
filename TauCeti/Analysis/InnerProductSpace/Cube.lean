/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Oriented cubes in a real inner product space

For an orthonormal basis `b` of a finite-dimensional real inner product space `E`, a point `c`
and `r : ℝ`, the open cube of half-side `r` centred at `c` with edges parallel to `b` is

`b.cube c r = {z | 0 < r ∧ ∀ i, |⟪b i, z - c⟫| < r}`

(`OrthonormalBasis.cube`). Every orientation of a cube is obtained by choosing `b`; for the
standard basis of `EuclideanSpace ℝ ι` these are the usual axis-parallel cubes. The condition
`0 < r` only matters in dimension zero, where it makes a cube of nonpositive half-side empty, as
in every other dimension; a cube of positive half-side is then the whole space
(`OrthonormalBasis.cube_eq_univ`).

A cube of half-side `r` contains the open ball of radius `r` about its centre
(`OrthonormalBasis.ball_subset_cube`) and lies in the concentric closed ball of radius `√d r`,
where `d` is the dimension (`OrthonormalBasis.cube_subset_closedBall`). In positive dimension it
even lies in the open ball of radius `√d r` (`OrthonormalBasis.cube_subset_ball`). So a cube is
bounded, of diameter at most `2 √d r` (`OrthonormalBasis.diam_cube_le`), and, being convex
(`OrthonormalBasis.convex_cube`), it is star-shaped with respect to every point of its inscribed
ball. A cube containing `x` lies in the cube with the same orientation and twice the half-side
centred at `x` (`OrthonormalBasis.cube_subset_cube_two_mul`).

## Main declarations

* `OrthonormalBasis.cube`: the open cube with edges parallel to `b`, with `mem_cube`.
* `OrthonormalBasis.ball_subset_cube`, `OrthonormalBasis.cube_subset_closedBall`,
  `OrthonormalBasis.cube_subset_ball`: the inscribed and circumscribed balls.
* `OrthonormalBasis.convex_cube`, `OrthonormalBasis.isBounded_cube`,
  `OrthonormalBasis.diam_cube_le`: convexity, boundedness and the diameter bound.
* `OrthonormalBasis.cube_subset_cube_two_mul`: recentring a cube at one of its points.
* `OrthonormalBasis.cube_zero_eq_smul`: a cube centred at the origin is a dilation of the cube of
  half-side one.
-/

public section

open Metric Module Set
open scoped Pointwise RealInnerProductSpace

namespace OrthonormalBasis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) {c x z : E} {r : ℝ}

/-- The **open cube** of half-side `r` centred at `c` with edges parallel to the orthonormal basis
`b`: the points `z` whose coordinates `⟪b i, z - c⟫` relative to `c` all have absolute value less
than `r`. It is empty when `r ≤ 0`, also in dimension zero. -/
def cube (c : E) (r : ℝ) : Set E :=
  {z | 0 < r ∧ ∀ i, |⟪b i, z - c⟫| < r}

@[simp]
theorem mem_cube : z ∈ b.cube c r ↔ 0 < r ∧ ∀ i, |⟪b i, z - c⟫| < r :=
  Iff.rfl

theorem pos_of_mem_cube (h : z ∈ b.cube c r) : 0 < r :=
  h.1

theorem center_mem_cube (hr : 0 < r) : c ∈ b.cube c r :=
  ⟨hr, fun i => by simpa using hr⟩

@[simp]
theorem nonempty_cube : (b.cube c r).Nonempty ↔ 0 < r :=
  ⟨fun ⟨_, h⟩ => h.1, fun hr => ⟨c, b.center_mem_cube hr⟩⟩

@[simp]
theorem cube_eq_empty : b.cube c r = ∅ ↔ r ≤ 0 := by
  rw [← not_nonempty_iff_eq_empty, nonempty_cube, not_lt]

/-- In dimension zero a cube of positive half-side is the whole space. -/
theorem cube_eq_univ [Subsingleton E] (c : E) (hr : 0 < r) : b.cube c r = univ :=
  Subsingleton.eq_univ_of_nonempty ⟨c, b.center_mem_cube hr⟩

theorem isOpen_cube (c : E) (r : ℝ) : IsOpen (b.cube c r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr]
  have : b.cube c r = ⋂ i, {z | |⟪b i, z - c⟫| < r} := by
    ext z
    simp [mem_cube, hr]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

/-- The ball of radius `r` about `c` lies in every cube of half-side `r` centred at `c`. -/
theorem ball_subset_cube (c : E) (r : ℝ) : ball c r ⊆ b.cube c r := fun z hz => by
  refine ⟨pos_of_mem_ball hz, fun i => ?_⟩
  calc |⟪b i, z - c⟫| ≤ ‖b i‖ * ‖z - c‖ := abs_real_inner_le_norm _ _
    _ = dist z c := by rw [b.norm_eq_one, one_mul, dist_eq_norm]
    _ < r := hz

/-- A cube of half-side `r` centred at `c` lies in the closed ball of radius `√d r` about `c`,
where `d` is the dimension. -/
theorem cube_subset_closedBall (c : E) (r : ℝ) :
    b.cube c r ⊆ closedBall c (√(finrank ℝ E) * r) := fun z hz => by
  rw [mem_closedBall, dist_eq_norm, finrank_eq_card_basis b.toBasis]
  calc ‖z - c‖ ≤ √(Fintype.card ι) * ⨆ i, ‖⟪b i, z - c⟫‖ := b.norm_le_card_mul_iSup_norm_inner _
    _ ≤ √(Fintype.card ι) * r := by
      gcongr
      exact Real.iSup_le (fun i => ((Real.norm_eq_abs _).trans_lt (hz.2 i)).le) hz.1.le

/-- In positive dimension a cube of half-side `r` centred at `c` lies in the open ball of radius
`√d r` about `c`, where `d` is the dimension. -/
theorem cube_subset_ball [Nontrivial E] (c : E) (r : ℝ) :
    b.cube c r ⊆ ball c (√(finrank ℝ E) * r) := fun z hz => by
  have := b.toBasis.index_nonempty
  rw [mem_ball, dist_eq_norm, finrank_eq_card_basis b.toBasis]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖⟪b i, z - c⟫‖)
  have hd : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  calc ‖z - c‖ ≤ √(Fintype.card ι) * ⨆ i, ‖⟪b i, z - c⟫‖ := b.norm_le_card_mul_iSup_norm_inner _
    _ < √(Fintype.card ι) * r := by
      rw [← hi]
      exact mul_lt_mul_of_pos_left ((Real.norm_eq_abs _).trans_lt (hz.2 i)) hd

/-- A cube is bounded. -/
theorem isBounded_cube (c : E) (r : ℝ) : Bornology.IsBounded (b.cube c r) :=
  isBounded_closedBall.subset (b.cube_subset_closedBall c r)

/-- A cube of half-side `r ≥ 0` has diameter at most `2 √d r`, where `d` is the dimension. -/
theorem diam_cube_le (c : E) (hr : 0 ≤ r) : diam (b.cube c r) ≤ 2 * √(finrank ℝ E) * r :=
  (diam_mono (b.cube_subset_closedBall c r) isBounded_closedBall).trans <|
    (diam_closedBall (by positivity)).trans_eq (by ring)

/-- A cube is convex. -/
theorem convex_cube (c : E) (r : ℝ) : Convex ℝ (b.cube c r) := by
  intro x hx y hy s t hs ht hst
  refine ⟨hx.1, fun i => ?_⟩
  have hxy : s • x + t • y - c = s • (x - c) + t • (y - c) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul]
  rw [hxy, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hx' := hx.2 i
  have hy' := hy.2 i
  calc |s * ⟪b i, x - c⟫ + t * ⟪b i, y - c⟫|
        ≤ s * |⟪b i, x - c⟫| + t * |⟪b i, y - c⟫| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ < r := by
      rcases hs.eq_or_lt with rfl | hs'
      · rw [zero_add] at hst
        rw [hst]
        linarith
      · have hr : s * r + t * r = r := by rw [← add_mul, hst, one_mul]
        linarith [mul_lt_mul_of_pos_left hx' hs', mul_le_mul_of_nonneg_left hy'.le ht]

/-- A cube containing `x` lies in the cube with the same orientation and twice the half-side
centred at `x`. -/
theorem cube_subset_cube_two_mul (hx : x ∈ b.cube c r) : b.cube c r ⊆ b.cube x (2 * r) :=
  fun z hz => by
  refine ⟨by linarith [hz.1], fun i => ?_⟩
  calc |⟪b i, z - x⟫| = |⟪b i, z - c⟫ - ⟪b i, x - c⟫| := by
        rw [← inner_sub_right, sub_sub_sub_cancel_right]
    _ ≤ |⟪b i, z - c⟫| + |⟪b i, x - c⟫| := abs_sub _ _
    _ < r + r := add_lt_add (hz.2 i) (hx.2 i)
    _ = 2 * r := by ring

/-- Translating a cube to the origin. -/
theorem preimage_add_cube (c : E) (r : ℝ) : (c + ·) ⁻¹' b.cube c r = b.cube 0 r := by
  ext z
  simp [mem_cube]

/-- A cube of positive half-side `r` centred at the origin is the dilation by `r` of the cube of
half-side one. -/
theorem cube_zero_eq_smul (hr : 0 < r) : b.cube 0 r = r • b.cube 0 1 := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_cube, mem_cube]
  simp only [sub_zero, real_inner_smul_right, abs_mul, abs_inv, abs_of_pos hr, zero_lt_one,
    true_and, hr]
  refine forall_congr' fun i => ?_
  rw [inv_mul_lt_iff₀ hr, mul_one]

end OrthonormalBasis
