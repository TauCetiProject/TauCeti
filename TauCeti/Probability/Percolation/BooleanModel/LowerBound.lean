/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BooleanModel.Basic
import Mathlib.Topology.Separation.CountableSeparatingOn
import TauCeti.MeasureTheory.Measure.Typeclasses.LocallyFinite
import TauCeti.Probability.PointProcess.Poisson.Chain

/-!
# The branching bound for the percolation threshold of the Boolean model

The percolation threshold of the Poisson Boolean model in `ℝ^d` with balls of radius `r` is at
least `1 / |B(0, 2r)|`, the inverse volume of the closed ball of radius `2r`; for `r = 1/2` this is
`z_d ≥ 1 / |B(0, 1)|`. In particular the threshold is positive in every dimension.

For a Poisson point process on a separable metric space, suppose the intensity gives mass at
most `a < 1` to the closed ball of radius `2r` around almost every point. From almost every
starting point the expected mass of chains of `n` steps through distinct atoms is at most
`a ^ n`. This bound decays geometrically. In Euclidean space with intensity `z` times volume,
we can take `a = z |B(0, 2r)|` when this product is less than one.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.ae_not_percolates_of_measure_closedBall_le`: almost
  surely no percolation when almost every closed ball of radius `2r` has intensity at most `a < 1`.
* `TauCeti.inv_volume_closedBall_le_criticalIntensityAt`,
  `TauCeti.inv_volume_ball_le_criticalIntensity`: the lower bounds for the thresholds.
* `TauCeti.criticalIntensityAt_pos`, `TauCeti.criticalIntensity_pos`: the thresholds are positive.

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  Proposition 5.13, p. 206, for the positivity of the threshold.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal NNReal

namespace TauCeti

namespace Probability

variable {Ω S : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MetricSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {N : Ω → PointMeasure S} {Λ : Measure S} {r : ℝ} {a : ℝ≥0∞}

/-- **No percolation at small intensity.** If the intensity `Λ` of a Poisson point process gives
mass at most `a < 1` to the closed ball of radius `2r` about `Λ`-almost every point, then almost
surely its Boolean model with radius `r` does not percolate. -/
theorem IsPoissonPointProcess.ae_not_percolates_of_measure_closedBall_le
    (h : IsPoissonPointProcess P N Λ) (ha : a < 1) (hΛ : ∀ᵐ x ∂Λ, Λ (closedBall x (2 * r)) ≤ a) :
    ∀ᵐ ω ∂P, ¬ Percolates r (N ω) := by
  rcases le_or_gt r 0 with hr | hr
  · exact ae_of_all _ fun _ ↦ not_percolates_of_nonpos hr
  have : SigmaFinite Λ := .of_ae_finiteAtFilter_nhds <| hΛ.mono fun x hx ↦
    ⟨_, closedBall_mem_nhds x (by positivity), hx.trans_lt (ha.trans ENNReal.one_lt_top)⟩
  simp only [percolates_iff]
  refine IsPoissonRandomMeasure.ae_not_exists_injective_chain h (T := {p | dist p.1 p.2 ≤ 2 * r})
    (measurableSet_le measurable_dist measurable_const) ha (hΛ.mono fun x hx ↦ ?_)
  simpa only [closedBall, dist_comm _ x, preimage_ofPred_eq] using hx

end Probability

open Probability (IsPoissonPointProcess)

/-- **The branching bound**: the percolation threshold of the Poisson Boolean model in `ℝ^d` with
balls of radius `r` is at least the inverse volume of the closed ball of radius `2r`. Where this
ball has volume `0`, for `r < 0` or for `r = 0` and `d ≥ 1`, the bound and the threshold are `∞`. -/
theorem inv_volume_closedBall_le_criticalIntensityAt (d : ℕ) (r : ℝ) :
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r)))⁻¹ ≤ criticalIntensityAt d r := by
  refine le_criticalIntensityAt fun z Q hQ hpos ↦ le_of_not_gt fun hz ↦ hpos.ne' ?_
  have ha : z * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * r)) < 1 := by
    exact ENNReal.mul_lt_of_lt_div (by rwa [one_div])
  have hae := hQ.ae_not_percolates_of_measure_closedBall_le (r := r) ha <| ae_of_all _ fun x ↦ by
    rw [smul_apply, smul_eq_mul, Measure.addHaar_closedBall_center]
  simpa only [ae_iff, not_not, id_eq] using hae

/-- **The branching bound** `z_d ≥ 1 / |B(0, 1)|` for the percolation threshold of the Poisson
Boolean model in `ℝ^d` with balls of radius `1/2`. -/
theorem inv_volume_ball_le_criticalIntensity {d : ℕ} :
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ ≤ criticalIntensity d := by
  simpa [criticalIntensity_def] using inv_volume_closedBall_le_criticalIntensityAt d (1 / 2)

/-- The percolation threshold of the Poisson Boolean model in `ℝ^d` is positive for every
radius. -/
theorem criticalIntensityAt_pos (d : ℕ) (r : ℝ) : 0 < criticalIntensityAt d r :=
  (ENNReal.inv_pos.2 measure_closedBall_lt_top.ne).trans_le
    (inv_volume_closedBall_le_criticalIntensityAt d r)

/-- The percolation threshold `z_d` of the Poisson Boolean model in `ℝ^d` with balls of radius
`1/2` is positive in every dimension. -/
theorem criticalIntensity_pos (d : ℕ) : 0 < criticalIntensity d := by
  rw [criticalIntensity_def]
  exact criticalIntensityAt_pos d _

end TauCeti
