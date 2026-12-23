/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.RCLike.SphereCover
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Unit laws charge every arc

A unit probability law on `𝕜 = ℝ` or `ℂ` is invariant under every rotation, so all closed balls
of a common radius around scalars of norm one carry the same mass. Covering the unit sphere by
`K` such balls of radius `π / K` therefore gives each of them mass at least `1 / K`
(`MeasureTheory.Measure.IsUnitLaw.inv_natCast_le_measure_closedBall`). Over `ℂ` the centres are
the `K`-th roots of unity; over `ℝ` the two signs suffice. For `N` independent coefficients the box
of such balls around any tuple of unit scalars has probability at least `K ^ (-N)`
(`MeasureTheory.Measure.IsUnitLaw.inv_natCast_pow_le_measure_pi_closedBall`).

For the uniform phase law this is the elementary fact that an arc of angle `2π / K` has
probability `1 / K`, stated with the chord distance. It localizes a random sum near a prescribed
tuple of unit coefficients with explicit probability.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 103–106.
-/

public section

open MeasureTheory Real
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜}

/-- A unit law gives the same mass to closed balls of a common radius around scalars of norm
one. -/
theorem IsUnitLaw.measure_closedBall_eq (hν : IsUnitLaw ν) {c : 𝕜} (hc : ‖c‖ = 1) (r : ℝ) :
    ν (Metric.closedBall c r) = ν (Metric.closedBall 1 r) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (hc ▸ one_ne_zero)
  have hpre : Metric.closedBall c r = (c⁻¹ * ·) ⁻¹' Metric.closedBall 1 r := by
    change Metric.closedBall c r = (fun z ↦ c⁻¹ • z) ⁻¹' Metric.closedBall 1 r
    rw [Set.preimage_smul_inv₀ hc0, smul_closedBall' hc0, hc, one_mul, smul_eq_mul, mul_one]
  rw [hpre, ← Measure.map_apply (measurable_const_mul _) Metric.isClosed_closedBall.measurableSet,
    hν.map_const_mul (by rw [norm_inv, hc, inv_one])]

/-- A unit probability law gives mass at least `1 / K` to every closed ball of radius `π / K`
around a scalar of norm one. -/
theorem IsUnitLaw.inv_natCast_le_measure_closedBall [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {θ : 𝕜} (hθ : ‖θ‖ = 1) {K : ℕ} (hK : K ≠ 0) :
    (K : ℝ≥0∞)⁻¹ ≤ ν (Metric.closedBall θ (π / K)) := by
  obtain ⟨c, hc, hcover⟩ := RCLike.exists_sphere_subset_iUnion_closedBall (𝕜 := 𝕜) hK
  have hsub : (Set.univ : Set 𝕜) ≤ᵐ[ν] ⋃ j, Metric.closedBall (c j) (π / K) := by
    filter_upwards [hν.ae_norm_eq_one] with z hz _
    exact hcover (mem_sphere_zero_iff_norm.2 hz)
  have h1 : (1 : ℝ≥0∞) ≤ K * ν (Metric.closedBall θ (π / K)) := by
    calc (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
      _ ≤ ν (⋃ j, Metric.closedBall (c j) (π / K)) := measure_mono_ae hsub
      _ ≤ ∑ j, ν (Metric.closedBall (c j) (π / K)) := measure_iUnion_fintype_le _ _
      _ = K * ν (Metric.closedBall θ (π / K)) := by
        simp [hν.measure_closedBall_eq (mem_sphere_zero_iff_norm.1 (hc _)),
          hν.measure_closedBall_eq hθ]
  exact (ENNReal.inv_le_iff_le_mul (fun h ↦ by simp_all) (fun h ↦ by simp_all)).2 h1

/-- Independent coefficients of a unit probability law fall within distance `π / K` of a
prescribed tuple of scalars of norm one with probability at least `K ^ (-N)`, where `N` is the
number of coefficients. -/
theorem IsUnitLaw.inv_natCast_pow_le_measure_pi_closedBall [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {ι : Type*} [Fintype ι] {θ : ι → 𝕜} (hθ : ∀ i, ‖θ i‖ = 1) {K : ℕ}
    (hK : K ≠ 0) :
    (K : ℝ≥0∞)⁻¹ ^ Fintype.card ι ≤
      Measure.pi (fun _ : ι ↦ ν) (Set.univ.pi fun i ↦ Metric.closedBall (θ i) (π / K)) := by
  rw [Measure.pi_pi, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod fun i _ ↦ hν.inv_natCast_le_measure_closedBall (hθ i) hK

end MeasureTheory.Measure
