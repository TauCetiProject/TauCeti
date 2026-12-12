/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Euclidean.PlaneProjection.Basic
public import TauCeti.MeasureTheory.Measure.RieszCapacity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Geometry.Euclidean.PlaneProjection.Energy
import TauCeti.MeasureTheory.Integral.Lebesgue.Periodic

/-!
# Kaufman's projection theorem for capacities

For `α < 1`, a set `A` in the Euclidean plane of nonzero Riesz `α`-capacity projects, in almost
every direction `θ`, onto a set `planeLineProj θ '' A ⊆ ℝ` of nonzero `α`-capacity
(`TauCeti.ae_capacity_image_planeLineProj_ne_zero`). Together with the description of the
Hausdorff dimension of a compact set as the critical exponent of capacity, this gives Marstrand's
projection theorem: a compact set `K` projects, in almost every direction, onto a set of dimension
`min (dimH K) 1`.

The theorem for measures is `TauCeti.ae_energy_map_planeLineProj_lt_top`: an s-finite measure of
finite `α`-energy, `α < 1`, has projections of finite `α`-energy in almost every direction. By the
averaging identity `TauCeti.setLIntegral_energy_map_planeLineProj`, the energies of the projections
have finite integral over `[0, π)`, the constant `∫⁻ θ in Ico 0 π, |cos θ| ^ (-α)` being finite
for `α < 1`; they are finite almost everywhere on `[0, π)`, and, since the projection in the
direction `θ + π` is the reflection of the projection in the direction `θ`, almost everywhere on
`ℝ`. For a set, inner regularity of capacity reduces to a compact subset `K ⊆ A` carrying a
probability measure of finite energy; its projections are probability measures carried by the
compact sets `planeLineProj θ '' K`.

The bound `α < 1` cannot be dropped: the closed unit disk has positive `1`-capacity, while each of
its projections is an interval, of finite `1`-dimensional Hausdorff measure and hence of
`1`-capacity `0`.

## Main results

* `TauCeti.energy_map_planeLineProj`: the energy of a projected measure, as an integral against
  the measure.
* `TauCeti.energy_map_planeLineProj_add_pi`: the projections in the directions `θ` and `θ + π`
  have the same energy.
* `TauCeti.ae_energy_map_planeLineProj_lt_top`: Kaufman's theorem for energies.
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

/-- The `α`-energy of the projection of an s-finite measure `μ` in the direction `θ`, as an
integral against `μ`. -/
theorem energy_map_planeLineProj (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ] (θ α : ℝ) :
    energy α (μ.map (planeLineProj θ)) =
      ∫⁻ x, ∫⁻ y, edist (planeLineProj θ x) (planeLineProj θ y) ^ (-α) ∂μ ∂μ := by
  have hk : Measurable fun p : ℝ × ℝ => edist p.1 p.2 ^ (-α) :=
    continuous_edist.measurable.pow_const _
  have hm : Measurable (planeLineProj θ) := (planeLineProj θ).continuous.measurable
  rw [energy_def, lintegral_map (hk.lintegral_prod_right') hm]
  congr 1 with x
  exact lintegral_map (hk.comp measurable_prodMk_left) hm

/-- For an s-finite measure `μ`, the energy of the projection of `μ` depends measurably on the
direction. -/
theorem measurable_energy_map_planeLineProj (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    (α : ℝ) : Measurable fun θ => energy α (μ.map (planeLineProj θ)) := by
  have hk : Measurable fun p : ℝ × ℝ => edist p.1 p.2 ^ (-α) :=
    continuous_edist.measurable.pow_const _
  have hF : Measurable fun q : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) =>
      edist (planeLineProj q.1.1 q.1.2) (planeLineProj q.1.1 q.2) ^ (-α) :=
    hk.comp (f := fun q : (ℝ × EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2) =>
      (planeLineProj q.1.1 q.1.2, planeLineProj q.1.1 q.2)) (by fun_prop)
  simp_rw [energy_map_planeLineProj]
  exact hF.lintegral_prod_right'.lintegral_prod_right'

/-- The projections of a measure in the directions `θ` and `θ + π`, reflections of each other,
have the same energy. -/
theorem energy_map_planeLineProj_add_pi (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    (θ α : ℝ) :
    energy α (μ.map (planeLineProj (θ + π))) = energy α (μ.map (planeLineProj θ)) := by
  rw [energy_map_planeLineProj, energy_map_planeLineProj, planeLineProj_add_pi]
  simp only [neg_apply, edist_neg_neg]

/-- **Kaufman's projection theorem for energies.** If `α < 1` and an s-finite measure `μ` on the
plane has finite `α`-energy, then for almost every direction `θ` the projection
`μ.map (planeLineProj θ)` has finite `α`-energy. -/
theorem ae_energy_map_planeLineProj_lt_top (μ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ]
    (hα : α < 1) (hμ : energy α μ ≠ ∞) : ∀ᵐ θ, energy α (μ.map (planeLineProj θ)) < ∞ := by
  refine Function.Periodic.ae_lt_top (fun θ => energy_map_planeLineProj_add_pi μ θ α) Real.pi_pos
    (measurable_energy_map_planeLineProj μ α).aemeasurable (t := 0) ?_
  rw [zero_add, ← setLIntegral_congr Ico_ae_eq_Ioc]
  simp_rw [energy_def]
  rw [setLIntegral_energy_map_planeLineProj, ← energy_def]
  exact ENNReal.mul_ne_top ((setLIntegral_abs_cos_rpow_lt_top_iff α).2 hα).ne hμ

/-- **Kaufman's projection theorem for capacities.** If `α < 1` and a set `A` in the plane has
nonzero `α`-capacity, then for almost every direction `θ` its projection `planeLineProj θ '' A`
has nonzero `α`-capacity. -/
theorem ae_capacity_image_planeLineProj_ne_zero {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hα : α < 1) (hA : capacity α A ≠ 0) : ∀ᵐ θ, capacity α (planeLineProj θ '' A) ≠ 0 := by
  obtain ⟨K, hKA, hK, hKcap⟩ := exists_isCompact_subset_capacity_ne_zero hA
  obtain ⟨μ, hμ, hμK, hμE⟩ := capacity_ne_zero_iff.1 hKcap
  filter_upwards [ae_energy_map_planeLineProj_lt_top μ hα hμE.ne] with θ hθ
  have hm : Measurable (planeLineProj θ) := (planeLineProj θ).continuous.measurable
  -- the projection of `μ` is a probability measure carried by the compact set
  -- `planeLineProj θ '' K`
  have hcarried : μ.map (planeLineProj θ) (planeLineProj θ '' K)ᶜ = 0 := by
    rw [Measure.map_apply hm (hK.image (planeLineProj θ).continuous).isClosed.measurableSet.compl,
      preimage_compl]
    exact measure_mono_null (compl_subset_compl.2 (subset_preimage_image _ _)) hμK
  have hKθ : capacity α (planeLineProj θ '' K) ≠ 0 :=
    capacity_ne_zero_iff.2 ⟨_, inferInstance, hcarried, hθ⟩
  exact ((pos_iff_ne_zero.2 hKθ).trans_le (capacity_mono (image_mono hKA))).ne'

end TauCeti
