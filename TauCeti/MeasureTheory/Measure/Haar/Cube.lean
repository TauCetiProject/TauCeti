/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Cube
-- `TauCeti.MeasureTheory.Integral.Average` and `TauCeti.MeasureTheory.Measure.Haar.Average` are
-- imported privately: they supply `TauCeti.setLAverage_le_div_mul_setLAverage_of_subset` and
-- `TauCeti.addHaar_closedBall_mul_eq_mul_addHaar_ball`, used only in proofs.
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.Average
-- `TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables` is imported privately: it supplies
-- `TauCeti.setLAverage_comp_preimage_of_map_eq_smul`, used only in a proof.
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables

/-!
# The Haar measure of oriented cubes

For an orthonormal basis `b` of a finite-dimensional real inner product space `E` of dimension
`d`, the open cubes `b.cube c r` (`OrthonormalBasis.cube`) are measurable, and cubes of positive
half-side have finite positive measure (`OrthonormalBasis.measure_cube_lt_top`,
`OrthonormalBasis.measure_cube_pos`). An additive Haar measure scales cubes like balls,
`μ (b.cube c r) = r ^ d μ (b.cube 0 1)` for `r > 0` (`OrthonormalBasis.addHaar_cube`).

Since a cube of half-side `r` contains the open ball of radius `r` about its centre and lies in the
concentric closed ball of radius `√d r`, whose measure is `√d ^ d` times that of the open ball of
radius `r`, the measure of the cube is at most `√d ^ d` times that of its inscribed ball. The
averages over a cube and over a concentric ball therefore bound each other, up to the factor
`√d ^ d`. In positive dimension the cube lies in the open ball of radius `√d r`, which is the ball
used for the average bounding the average over the cube.

In the coordinates `e = b.toBasis.equivFunL : E ≃L[ℝ] (ι → ℝ)` of `b` a cube is a ball for the sup
norm, so for every measure `μ` the average over `b.cube c r` equals the average over the ball of
radius `r` about `e c` with respect to `μ.map e`.

The closed cube `{z | ∀ i, |⟪b i, z - c⟫| ≤ r}` of half-side `r ≥ 0` has volume `(2 r) ^ d`, since
`b` identifies volume on `E` with Lebesgue measure on coordinates; in dimension zero it is the
whole space, of volume one, even for `r = 0`. The closed cube of half-side `r / √d` lies in the
concentric closed ball of radius `r`, so that ball has volume at least `(2 r / √d) ^ d`. This
elementary lower bound for the volume of a ball, with no Gamma function, is the one used in
counting lattice points by volume (Couveignes, *Enumerating number fields*, Ann. of Math. 192
(2020), §3). In the other direction the closed ball of radius `r` lies in the concentric
closed cube of half-side `r`, so its volume, and that of the open ball, is at most `(2 r) ^ d`.

## Main declarations

* `OrthonormalBasis.addHaar_cube`: the scaling of the measure of a cube.
* `OrthonormalBasis.addHaar_cube_le_mul_addHaar_ball`: `μ (b.cube c r) ≤ √d ^ d μ (ball c r)`.
* `OrthonormalBasis.volume_setOf_forall_abs_inner_sub_le`: the volume `(2 r) ^ d` of a closed cube.
* `TauCeti.ofReal_two_mul_div_sqrt_finrank_pow_le_volume_closedBall`: the lower bound
  `(2 r / √d) ^ d ≤ vol (closedBall x r)`.
* `TauCeti.volume_closedBall_le_ofReal_two_mul_pow`,
  `TauCeti.volume_ball_le_ofReal_two_mul_pow`: the upper bounds `vol (closedBall x r) ≤ (2 r) ^ d`
  and `vol (ball x r) ≤ (2 r) ^ d`.
* `EuclideanSpace.two_mul_div_sqrt_card_pow_le_volume_real_ball`: its form for the real volume
  of an open ball in `ℝⁿ`, `n > 0`.
* `TauCeti.setLAverage_cube_eq_setLAverage_ball_map`: in the coordinates of `b`, an average over
  a cube is an average over a ball for the sup norm on `ι → ℝ`, for every measure.
* `TauCeti.setLAverage_cube_le_mul_setLAverage_ball`,
  `TauCeti.setLAverage_ball_le_mul_setLAverage_cube`: an average over a cube and an average over a
  concentric ball bound each other, up to the factor `√d ^ d`.
-/

public section

open MeasureTheory Metric Module Set
open scoped RealInnerProductSpace
open scoped ENNReal

namespace OrthonormalBasis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) {r : ℝ}

theorem measurableSet_cube [MeasurableSpace E] [OpensMeasurableSpace E] (c : E) (r : ℝ) :
    MeasurableSet (b.cube c r) :=
  (b.isOpen_cube c r).measurableSet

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
theorem addHaar_cube_le_mul_addHaar_ball (c : E) (r : ℝ) :
    μ (b.cube c r) ≤ ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * μ (ball c r) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr]
  have := Module.Finite.of_basis b.toBasis
  calc μ (b.cube c r) ≤ μ (closedBall c (√(finrank ℝ E) * r)) :=
        measure_mono (b.cube_subset_closedBall c r)
    _ = _ := TauCeti.addHaar_closedBall_mul_eq_mul_addHaar_ball c (Real.sqrt_nonneg _) hr

end Haar

/-- The closed cube of half-side `r ≥ 0` centred at `c` with edges parallel to `b`, the points `z`
with `|⟪b i, z - c⟫| ≤ r` for every `i`, has volume `(2 r) ^ d`, where `d` is the dimension. In
dimension zero it is the whole space, of volume one, also for `r = 0`. -/
theorem volume_setOf_forall_abs_inner_sub_le [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (c : E) (hr : 0 ≤ r) :
    volume {z | ∀ i, |⟪b i, z - c⟫| ≤ r} = ENNReal.ofReal ((2 * r) ^ finrank ℝ E) := by
  have hpre : {z | ∀ i, |⟪b i, z - c⟫| ≤ r} =
      (fun z => WithLp.ofLp (b.repr (z - c))) ⁻¹' closedBall 0 r := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs, OrthonormalBasis.repr_apply_apply]
  have hmp : MeasurePreserving (fun z => WithLp.ofLp (b.repr (z - c))) volume volume :=
    ((PiLp.volume_preserving_ofLp ι).comp b.measurePreserving_repr).comp
      (measurePreserving_sub_right volume c)
  rw [hpre, hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Real.volume_pi_closedBall _ hr, finrank_eq_card_basis b.toBasis]

end OrthonormalBasis

namespace TauCeti

/-- A closed ball of radius `r ≥ 0` in a real inner product space of dimension `d` has volume at
least `(2 r / √d) ^ d`: it contains every closed cube of half-side `r / √d` with the same centre.
In dimension zero both sides are one. For the unit ball the bound is
`(2 / √d) ^ d = 2 ^ d d ^ (-d/2)`, which is `2` in dimension one and `1` in dimension four. -/
theorem ofReal_two_mul_div_sqrt_finrank_pow_le_volume_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x : E) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal ((2 * r / √(finrank ℝ E)) ^ finrank ℝ E) ≤ volume (closedBall x r) := by
  let b := stdOrthonormalBasis ℝ E
  have hs : 0 ≤ r / √(finrank ℝ E) := by positivity
  rw [mul_div_assoc, ← b.volume_setOf_forall_abs_inner_sub_le x hs]
  refine measure_mono ((b.setOf_forall_abs_inner_sub_le_subset_closedBall x _).trans
    (closedBall_subset_closedBall ?_))
  rcases eq_or_ne (√(finrank ℝ E)) 0 with h | h
  · simp [h, hr]
  · rw [mul_div_cancel₀ _ h]

/-- A closed ball of radius `r` in a real inner product space of dimension `d` has volume at most
`(2 r) ^ d`: it lies in every closed cube of half-side `r` with the same centre. In dimension one
and for `r ≥ 0` this is an equality. For `r < 0` the ball is empty. -/
theorem volume_closedBall_le_ofReal_two_mul_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E)
    (r : ℝ) :
    volume (closedBall x r) ≤ ENNReal.ofReal (2 * r) ^ finrank ℝ E := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.2 hr, measure_empty]
    exact zero_le
  let b := stdOrthonormalBasis ℝ E
  rw [← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr),
    ← b.volume_setOf_forall_abs_inner_sub_le x hr]
  refine measure_mono fun z hz i ↦ (abs_real_inner_le_norm _ _).trans ?_
  rwa [b.norm_eq_one, one_mul, ← dist_eq_norm]

/-- An open ball of radius `r` in a real inner product space of dimension `d` has volume at most
`(2 r) ^ d`, as the closed ball does. For `r ≤ 0` the ball is empty. -/
theorem volume_ball_le_ofReal_two_mul_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E)
    (r : ℝ) :
    volume (ball x r) ≤ ENNReal.ofReal (2 * r) ^ finrank ℝ E :=
  (measure_mono ball_subset_closedBall).trans (volume_closedBall_le_ofReal_two_mul_pow x r)

end TauCeti

/-- In a nonempty finite-dimensional `EuclideanSpace ℝ ι`, the Euclidean ball of radius `r ≥ 0`
has real volume at least `(2 * r / √(#ι)) ^ #ι`: this is
`TauCeti.ofReal_two_mul_div_sqrt_finrank_pow_le_volume_closedBall`, since in positive dimension
the open and closed balls have the same volume. -/
theorem EuclideanSpace.two_mul_div_sqrt_card_pow_le_volume_real_ball {ι : Type*} [Fintype ι]
    [Nonempty ι] (x : EuclideanSpace ℝ ι) {r : ℝ} (hr : 0 ≤ r) :
    (2 * r / √(Fintype.card ι : ℝ)) ^ Fintype.card ι ≤ volume.real (ball x r) := by
  have h := TauCeti.ofReal_two_mul_div_sqrt_finrank_pow_le_volume_closedBall x hr
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, finrank_euclideanSpace] at h
  exact (ENNReal.ofReal_le_iff_le_toReal measure_ball_lt_top.ne).1 h

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **An average over a cube is an average over a ball for the sup norm in coordinates.** For
every measure `μ`, the average of `g` over `b.cube c r` is the average of `g ∘ e.symm` over the
ball of radius `r` about `e c` for the sup norm on `ι → ℝ`, with respect to the push-forward
`μ.map e`, where `e = b.toBasis.equivFunL` is the coordinate map of `b`. -/
theorem setLAverage_cube_eq_setLAverage_ball_map (μ : Measure E) (b : OrthonormalBasis ι ℝ E)
    (g : E → ℝ≥0∞) (c : E) (r : ℝ) :
    ⨍⁻ z in b.cube c r, g z ∂μ =
      ⨍⁻ y in ball (b.toBasis.equivFunL c) r, g (b.toBasis.equivFunL.symm y)
        ∂μ.map b.toBasis.equivFunL := by
  let φ : E ≃ᵐ (ι → ℝ) := b.toBasis.equivFunL.toHomeomorph.toMeasurableEquiv
  have h := setLAverage_comp_preimage_of_map_eq_smul (e := φ) (one_smul ℝ≥0∞ (μ.map φ)).symm
    one_ne_zero ENNReal.one_ne_top (fun y => g (φ.symm y)) (ball (φ c) r)
  simpa [φ, b.cube_eq_preimage_ball] using h

/-- **An average over a cube is at most `√d ^ d` times the average over the concentric ball of
radius `√d` times its half-side**, for an additive Haar measure on a space of positive dimension
`d`. -/
theorem setLAverage_cube_le_mul_setLAverage_ball [Nontrivial E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) (g : E → ℝ≥0∞) (c : E) (r : ℝ) :
    ⨍⁻ z in b.cube c r, g z ∂μ ≤ ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E *
      ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ := by
  have := Module.Finite.of_basis b.toBasis
  rcases le_or_gt r 0 with hr | hr
  · simp [b.cube_eq_empty.2 hr]
  calc ⨍⁻ z in b.cube c r, g z ∂μ
      ≤ μ (ball c (√(finrank ℝ E) * r)) / μ (b.cube c r) *
          ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (b.cube_subset_ball c r)
          measure_ball_lt_top.ne
    _ ≤ μ (closedBall c (√(finrank ℝ E) * r)) / μ (ball c r) *
          ⨍⁻ z in ball c (√(finrank ℝ E) * r), g z ∂μ := by
        gcongr
        · exact ball_subset_closedBall
        · exact b.ball_subset_cube c r
    _ = _ := by
        rw [addHaar_closedBall_mul_eq_mul_addHaar_ball c (Real.sqrt_nonneg _) hr,
          ENNReal.mul_div_cancel_right (measure_ball_pos μ c hr).ne' measure_ball_lt_top.ne]

/-- **An average over a ball is at most `√d ^ d` times the average over a concentric cube of
half-side equal to its radius**, in any orientation, for an additive Haar measure on a space of
dimension `d`. -/
theorem setLAverage_ball_le_mul_setLAverage_cube (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : OrthonormalBasis ι ℝ E) (g : E → ℝ≥0∞) (c : E) (r : ℝ) :
    ⨍⁻ z in ball c r, g z ∂μ ≤
      ENNReal.ofReal (√(finrank ℝ E)) ^ finrank ℝ E * ⨍⁻ z in b.cube c r, g z ∂μ := by
  calc ⨍⁻ z in ball c r, g z ∂μ ≤ μ (b.cube c r) / μ (ball c r) * ⨍⁻ z in b.cube c r, g z ∂μ :=
        setLAverage_le_div_mul_setLAverage_of_subset (b.ball_subset_cube c r)
          (b.measure_cube_lt_top (μ := μ) c r).ne
    _ ≤ _ := by
        gcongr
        exact ENNReal.div_le_of_le_mul (b.addHaar_cube_le_mul_addHaar_ball μ c r)

end TauCeti
