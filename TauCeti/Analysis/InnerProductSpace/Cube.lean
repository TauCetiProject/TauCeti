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
(`OrthonormalBasis.cube_eq_univ`). In the coordinates `z ↦ (⟪b i, z⟫)ᵢ` of `b`, that is under
`b.toBasis.equivFunL`, the cube `b.cube c r` is the ball of radius `r` about the coordinates of `c`
for the sup norm on `ι → ℝ` (`OrthonormalBasis.cube_eq_preimage_ball`).

A cube of half-side `r` contains the open ball of radius `r` about its centre
(`OrthonormalBasis.ball_subset_cube`) and lies in the concentric closed ball of radius `√d r`,
where `d` is the dimension (`OrthonormalBasis.cube_subset_closedBall`). In positive dimension it
even lies in the open ball of radius `√d r` (`OrthonormalBasis.cube_subset_ball`). So a cube is
bounded, of diameter at most `2 √d r` (`OrthonormalBasis.diam_cube_le`), and, being convex
(`OrthonormalBasis.convex_cube`), it is star-shaped with respect to every point of its inscribed
ball. A cube containing `x` lies in the cube with the same orientation and twice the half-side
centred at `x` (`OrthonormalBasis.cube_subset_cube_two_mul`).

The closed cube `{z | ∀ i, |⟪b i, z - c⟫| ≤ r}` also lies in the closed ball of radius `√d r`
about `c` (`OrthonormalBasis.setOf_forall_abs_inner_sub_le_subset_closedBall`), for every real
`r`. For `c = 0` and `r = 1 / √d` this is a closed cube inscribed in the closed unit ball.

## Main declarations

* `OrthonormalBasis.cube`: the open cube with edges parallel to `b`, with `mem_cube` and
  `cube_eq_iInter`.
* `OrthonormalBasis.cube_eq_preimage_ball`: in the coordinates of `b`, a cube is a ball for the
  sup norm on `ι → ℝ`.
* `OrthonormalBasis.ball_subset_cube`, `OrthonormalBasis.cube_subset_closedBall`,
  `OrthonormalBasis.cube_subset_ball`: the inscribed and circumscribed balls.
* `OrthonormalBasis.setOf_forall_abs_inner_sub_le_subset_closedBall`: the circumscribed closed
  ball of a closed cube.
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

/-- A cube of positive half-side is the intersection of the slabs
`{z | ⟪b i, z - c⟫ ∈ Ioo (-r) r}`. -/
theorem cube_eq_iInter (c : E) (hr : 0 < r) :
    b.cube c r = ⋂ i, (fun z => ⟪b i, z - c⟫) ⁻¹' Ioo (-r) r := by
  ext z
  simp [hr, abs_lt]

/-- **In the coordinates of `b`, a cube is a ball for the sup norm.** The cube `b.cube c r` is
the preimage, under the coordinate map `b.toBasis.equivFunL : E ≃L[ℝ] (ι → ℝ)`, of the ball of
radius `r` about the coordinates of `c` for the sup norm on `ι → ℝ`. -/
theorem cube_eq_preimage_ball (c : E) (r : ℝ) :
    b.cube c r = b.toBasis.equivFunL ⁻¹' ball (b.toBasis.equivFunL c) r := by
  ext z
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr, ball_eq_empty.2 hr]
  · simp [hr, dist_pi_lt_iff hr, Real.dist_eq, inner_sub_right, OrthonormalBasis.repr_apply_apply]

theorem isOpen_cube (c : E) (r : ℝ) : IsOpen (b.cube c r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr]
  rw [b.cube_eq_iInter c hr]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

/-- The ball of radius `r` about `c` lies in every cube of half-side `r` centred at `c`. -/
theorem ball_subset_cube (c : E) (r : ℝ) : ball c r ⊆ b.cube c r := fun z hz => by
  refine ⟨pos_of_mem_ball hz, fun i => ?_⟩
  calc |⟪b i, z - c⟫| ≤ ‖b i‖ * ‖z - c‖ := abs_real_inner_le_norm _ _
    _ = dist z c := by rw [b.norm_eq_one, one_mul, dist_eq_norm]
    _ < r := hz

/-- The closed cube of half-side `r` centred at `c` with edges parallel to `b`, the points `z` with
`|⟪b i, z - c⟫| ≤ r` for every `i`, lies in the closed ball of radius `√d r` about `c`, where `d`
is the dimension. For `r = 1 / √d` this is the closed cube inscribed in the closed unit ball. -/
theorem setOf_forall_abs_inner_sub_le_subset_closedBall (c : E) (r : ℝ) :
    {z | ∀ i, |⟪b i, z - c⟫| ≤ r} ⊆ closedBall c (√(finrank ℝ E) * r) := fun z hz => by
  rw [mem_closedBall, dist_eq_norm, finrank_eq_card_basis b.toBasis]
  refine (b.norm_le_card_mul_iSup_norm_inner _).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · gcongr
    exact ciSup_le fun i => (Real.norm_eq_abs _).trans_le (hz i)

/-- A cube of half-side `r` centred at `c` lies in the closed ball of radius `√d r` about `c`,
where `d` is the dimension. -/
theorem cube_subset_closedBall (c : E) (r : ℝ) :
    b.cube c r ⊆ closedBall c (√(finrank ℝ E) * r) :=
  fun _ hz => b.setOf_forall_abs_inner_sub_le_subset_closedBall c r fun i => (hz.2 i).le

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
  rcases le_or_gt r 0 with hr | hr
  · exact b.cube_eq_empty.2 hr ▸ convex_empty
  rw [b.cube_eq_iInter c hr]
  exact convex_iInter fun i => (convex_Ioo (-r) r).affine_preimage
    ((innerₛₗ ℝ (b i)).toAffineMap.comp (AffineEquiv.vaddConst ℝ c).symm.toAffineMap)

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
