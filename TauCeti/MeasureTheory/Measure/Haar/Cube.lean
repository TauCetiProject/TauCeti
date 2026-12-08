/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Oriented cubes and their Haar measure

For an orthonormal basis `b` of a finite-dimensional real inner product space `E`, a point `c`
and `r : ℝ`, the open cube of half-side `r` centred at `c` with edges parallel to `b` is

`b.cube c r = {z | 0 < r ∧ ∀ i, |⟪b i, z - c⟫| < r}`

(`OrthonormalBasis.cube`). Every orientation of a cube is obtained by choosing `b`; for the
standard basis of `EuclideanSpace ℝ ι` these are the usual axis-parallel cubes. The condition
`0 < r` only matters in dimension zero, where it makes a cube of nonpositive half-side empty, as
in every other dimension.

A cube of half-side `r` lies between the concentric balls of radii `r` and `√d r`, where `d` is the
dimension (`OrthonormalBasis.ball_subset_cube`, `OrthonormalBasis.cube_subset_closedBall`,
`OrthonormalBasis.cube_subset_ball`). A cube containing `x` lies in the cube with the same
orientation and twice the half-side centred at `x` (`OrthonormalBasis.cube_subset_cube_two_mul`).
An additive Haar measure scales cubes like balls, `μ (b.cube c r) = r ^ d μ (b.cube 0 1)` for
`r > 0` (`OrthonormalBasis.addHaar_cube`). Cubes of positive half-side have finite positive measure
(`OrthonormalBasis.measure_cube_lt_top`, `OrthonormalBasis.measure_cube_pos`). These facts compare
averages over cubes with averages over balls, for instance for the maximal functions over cubes.

## Main declarations

* `OrthonormalBasis.cube`: the open cube with edges parallel to `b`, with `mem_cube`.
* `OrthonormalBasis.ball_subset_cube`, `OrthonormalBasis.cube_subset_closedBall`,
  `OrthonormalBasis.cube_subset_ball`: the inscribed and circumscribed balls.
* `OrthonormalBasis.cube_subset_cube_two_mul`: recentring a cube at one of its points.
* `OrthonormalBasis.addHaar_cube`: the scaling of the measure of a cube.
* `OrthonormalBasis.addHaar_cube_le_mul_addHaar_ball`: `μ (b.cube c r) ≤ √d ^ d μ (ball c r)`.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace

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

theorem isOpen_cube (c : E) (r : ℝ) : IsOpen (b.cube c r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr]
  have : b.cube c r = ⋂ i, {z | |⟪b i, z - c⟫| < r} := by
    ext z
    simp [mem_cube, hr]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem measurableSet_cube [MeasurableSpace E] [OpensMeasurableSpace E] (c : E) (r : ℝ) :
    MeasurableSet (b.cube c r) :=
  (b.isOpen_cube c r).measurableSet

/-- The ball of radius `r` about `c` lies in every cube of half-side `r` centred at `c`. -/
theorem ball_subset_cube (c : E) (r : ℝ) : ball c r ⊆ b.cube c r := fun z hz => by
  refine ⟨pos_of_mem_ball hz, fun i => ?_⟩
  calc |⟪b i, z - c⟫| ≤ ‖b i‖ * ‖z - c‖ := abs_real_inner_le_norm _ _
    _ = dist z c := by rw [b.norm_eq_one, one_mul, dist_eq_norm]
    _ < r := hz

/-- A cube of half-side `r` centred at `c` lies in the closed ball of radius `√d r` about `c`,
where `d` is the number of basis vectors. -/
theorem cube_subset_closedBall (c : E) (r : ℝ) :
    b.cube c r ⊆ closedBall c (√(Fintype.card ι) * r) := fun z hz => by
  rw [mem_closedBall, dist_eq_norm]
  calc ‖z - c‖ ≤ √(Fintype.card ι) * ⨆ i, ‖⟪b i, z - c⟫‖ := b.norm_le_card_mul_iSup_norm_inner _
    _ ≤ √(Fintype.card ι) * r := by
      gcongr
      exact Real.iSup_le (fun i => ((Real.norm_eq_abs _).trans_lt (hz.2 i)).le) hz.1.le

/-- In positive dimension a cube of half-side `r` centred at `c` lies in the open ball of radius
`√d r` about `c`, where `d` is the number of basis vectors. -/
theorem cube_subset_ball [Nonempty ι] (c : E) (r : ℝ) :
    b.cube c r ⊆ ball c (√(Fintype.card ι) * r) := fun z hz => by
  rw [mem_ball, dist_eq_norm]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖⟪b i, z - c⟫‖)
  have hd : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  calc ‖z - c‖ ≤ √(Fintype.card ι) * ⨆ i, ‖⟪b i, z - c⟫‖ := b.norm_le_card_mul_iSup_norm_inner _
    _ < √(Fintype.card ι) * r := by
      rw [← hi]
      exact mul_lt_mul_of_pos_left ((Real.norm_eq_abs _).trans_lt (hz.2 i)) hd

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

/-- A cube has finite measure for every measure that is finite on compact sets. -/
theorem measure_cube_lt_top [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (c : E) (r : ℝ) : μ (b.cube c r) < ∞ :=
  have := Module.Finite.of_basis b.toBasis
  (measure_mono (b.cube_subset_closedBall c r)).trans_lt measure_closedBall_lt_top

/-- A cube of positive half-side has positive measure for every measure that is positive on
nonempty open sets. -/
theorem measure_cube_pos [MeasurableSpace E] (μ : Measure E) [μ.IsOpenPosMeasure] (c : E)
    (hr : 0 < r) : 0 < μ (b.cube c r) :=
  (measure_ball_pos μ c hr).trans_le (measure_mono (b.ball_subset_cube c r))

section Haar

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- An additive Haar measure scales cubes like balls: a cube of half-side `r > 0` has `r ^ d`
times the measure of the cube of half-side one with the same orientation. -/
theorem addHaar_cube (c : E) (hr : 0 < r) :
    μ (b.cube c r) = ENNReal.ofReal (r ^ finrank ℝ E) * μ (b.cube 0 1) := by
  have := Module.Finite.of_basis b.toBasis
  rw [← measure_preimage_add μ c, preimage_add_cube, b.cube_zero_eq_smul hr, Measure.addHaar_smul,
    abs_of_pos (pow_pos hr _)]

/-- The measure of a cube of half-side `r` is at most `√d ^ d` times the measure of its inscribed
ball of radius `r`, where `d` is the dimension. -/
theorem addHaar_cube_le_mul_addHaar_ball (c : E) (hr : 0 < r) :
    μ (b.cube c r) ≤ ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * μ (ball c r) := by
  have := Module.Finite.of_basis b.toBasis
  have hcard : Fintype.card ι = finrank ℝ E := (finrank_eq_card_basis b.toBasis).symm
  calc μ (b.cube c r) ≤ μ (closedBall c (√(finrank ℝ E) * r)) := by
        rw [← hcard]; exact measure_mono (b.cube_subset_closedBall c r)
    _ = ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * μ (ball c r) := by
        rw [Measure.addHaar_closedBall μ c (by positivity), Measure.addHaar_ball_of_pos μ c hr,
          mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          mul_assoc]

end Haar

end OrthonormalBasis
