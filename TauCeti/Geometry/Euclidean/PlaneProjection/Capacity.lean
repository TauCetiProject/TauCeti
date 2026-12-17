/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import TauCeti.Geometry.Euclidean.PlaneProjection.Energy

/-!
# Kaufman's projection theorem for capacities

For `α < 1`, a set `A` in the Euclidean plane of nonzero Riesz `α`-capacity projects, in almost
every direction `θ`, onto a set `planeLineProj θ '' A ⊆ ℝ` of nonzero `α`-capacity
(`TauCeti.ae_capacity_image_planeLineProj_ne_zero`). Together with the description of the
Hausdorff dimension of a compact set as the critical exponent of capacity, this gives Marstrand's
projection theorem: a compact set `K` projects, in almost every direction, onto a set of dimension
`min (dimH K) 1`.

The proof uses the theorem for measures, `TauCeti.ae_energy_map_planeLineProj_lt_top` (in
`TauCeti.Geometry.Euclidean.PlaneProjection.Energy`): an s-finite measure of finite `α`-energy,
`α < 1`, has projections of finite `α`-energy in almost every direction. For a set, inner
regularity of capacity reduces to a compact subset `K ⊆ A` carrying a probability measure of
finite energy; its projections are probability measures carried by the compact sets
`planeLineProj θ '' K`.

The bound `α < 1` cannot be dropped: the closed unit disk has positive `1`-capacity, while each of
its projections is an interval, of finite `1`-dimensional Hausdorff measure and hence of
`1`-capacity `0`.

## Main results

* `TauCeti.ae_capacity_image_planeLineProj_ne_zero`: Kaufman's theorem for capacities.

## References

* R. Kaufman, *On Hausdorff dimension of projections*, Mathematika 15 (1968), 153–155.
* C. J. Bishop and Y. Peres, *Fractals in Probability and Analysis*, draft of 1 December 2015,
  Theorem 3.5.1.
-/

public section

open MeasureTheory Set
open scoped ENNReal Real

namespace TauCeti

variable {α : ℝ}

/-- **Kaufman's projection theorem for capacities.** If `α < 1` and a set `A` in the plane has
nonzero `α`-capacity, then for almost every direction `θ` its projection `planeLineProj θ '' A`
has nonzero `α`-capacity. -/
theorem ae_capacity_image_planeLineProj_ne_zero {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hα : α < 1) (hA : capacity α A ≠ 0) : ∀ᵐ θ, capacity α (planeLineProj θ '' A) ≠ 0 := by
  obtain ⟨K, hKA, hK, hKcap⟩ := exists_isCompact_subset_capacity_ne_zero hA
  obtain ⟨μ, hμ, hμK, hμE⟩ := capacity_ne_zero_iff.1 hKcap
  filter_upwards [ae_energy_map_planeLineProj_lt_top μ hα hμE.ne] with θ hθ
  -- the projection of `μ` is a probability measure carried by the compact set
  -- `planeLineProj θ '' K`
  have hcarried : μ.map (planeLineProj θ) (planeLineProj θ '' K)ᶜ = 0 := by
    rw [Measure.map_apply (planeLineProj θ).measurable
      (hK.image (planeLineProj θ).continuous).isClosed.measurableSet.compl, preimage_compl]
    exact measure_mono_null (compl_subset_compl.2 (subset_preimage_image _ _)) hμK
  have hKθ : capacity α (planeLineProj θ '' K) ≠ 0 :=
    capacity_ne_zero_iff.2 ⟨_, inferInstance, hcarried, hθ⟩
  exact ((pos_iff_ne_zero.2 hKθ).trans_le (capacity_mono (image_mono hKA))).ne'

end TauCeti
