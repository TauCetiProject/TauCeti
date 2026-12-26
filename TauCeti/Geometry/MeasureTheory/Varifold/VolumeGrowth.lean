/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.BlowUp
public import TauCeti.Geometry.MeasureTheory.Varifold.Density
public import TauCeti.Geometry.MeasureTheory.VolumeGrowth
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Euclidean volume growth of varifolds

A `k`-varifold `V` on a finite-dimensional real inner product space `E` has Euclidean volume growth
when its weight `‖V‖` has (`MeasureTheory.Measure.HasEuclideanVolumeGrowth`): the masses
`‖V‖(B_R(x₀))` grow at most like `Rᵏ` as `R → ∞`. This file records how the notion interacts with
dilations of varifolds, and proves that for a varifold stationary in all of `E` the density at
infinity exists and bounds the masses of all balls.

## Main results

* `Euclidean.hasEuclideanVolumeGrowth_weight_blowUp_iff`: the dilations `V_{x,r}` of a varifold
  have Euclidean volume growth exactly when `V` has, since `‖V_{x,r}‖ = ‖V‖_{x,r}`.
* `Euclidean.IsStationary.monotone_densityRatio`: if `V` is stationary in `E`, the mass ratio
  `R ↦ ‖V‖(B_R(x₀)) / (ω_k Rᵏ)` is non-decreasing on all of `ℝ`, by the monotonicity formula with
  arbitrarily large balls.
* `Euclidean.IsStationary.hasDensityAtTop`: hence the density at infinity `Θ^k(‖V‖, ∞)` exists in
  `[0, ∞]` (and is the same about every point,
  `MeasureTheory.Measure.hasDensityAtTop_iff_hasDensityAtTop`).
* `Euclidean.IsStationary.upperDensity_le_upperDensityAtTop`: `Θ^k(‖V‖, x₀) ≤ Θ^k(‖V‖, ∞)`.
* `Euclidean.IsStationary.weight_ball_le`: `‖V‖(B_R(x₀)) ≤ Θ^k(‖V‖, ∞) ω_k Rᵏ` for every `R`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §17 and §40 (the monotonicity formula).
* L. Simon, *A Liouville-type theorem for stable minimal hypersurfaces*, Ars Inveniendi Analytica
  (2021), Paper No. 5, 1.9 (finite density at infinity).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric
open scoped Topology ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ} [MeasurableSpace E] [BorelSpace E]

/-- The dilations `V_{x,r}` of a varifold have Euclidean volume growth exactly when `V` has. -/
theorem hasEuclideanVolumeGrowth_weight_blowUp_iff {W : Opens E}
    (V : Measure (W × grassmannian ℝ E k)) (x : E) {r : ℝ} (hr : 0 < r) :
    (weight (blowUp V x r)).HasEuclideanVolumeGrowth k ↔ (weight V).HasEuclideanVolumeGrowth k := by
  rw [weight_blowUp, Measure.hasEuclideanVolumeGrowth_blowUp_iff hr]

variable {V : Measure ((⊤ : Opens E) × grassmannian ℝ E k)} [IsFiniteMeasureOnCompacts V]

/-- **Monotonicity of the mass ratio in the large.** If `V` is stationary in all of `E`, the mass
ratio `R ↦ ‖V‖(B_R(x)) / (ω_k Rᵏ)` is non-decreasing (it vanishes for `R ≤ 0`). -/
theorem IsStationary.monotone_densityRatio (hV : IsStationary V) (x : E) :
    Monotone ((weight V).densityRatio k x) := by
  intro a b hab
  rcases le_or_gt a 0 with ha | ha
  · rw [Measure.densityRatio_of_nonpos _ k x ha]
    exact zero_le
  exact hV.monotoneOn_densityRatio (ρ₀ := b + 1) (fun _ _ ↦ trivial)
    ⟨ha, by linarith⟩ ⟨ha.trans_le hab, by linarith⟩ hab

/-- If `V` is stationary in all of `E`, its upper density at infinity about `x` is the supremum of
its mass ratios about `x`. -/
theorem IsStationary.upperDensityAtTop_eq_iSup (hV : IsStationary V) (x : E) :
    (weight V).upperDensityAtTop k x = ⨆ R, (weight V).densityRatio k x R :=
  (Measure.hasDensityAtTop_iff.2
    (tendsto_atTop_iSup (hV.monotone_densityRatio x))).upperDensityAtTop_eq

/-- **The density at infinity of a stationary varifold exists**, in `[0, ∞]`: if `V` is stationary
in all of `E`, the mass ratios `‖V‖(B_R(x)) / (ω_k Rᵏ)` converge as `R → ∞`. -/
theorem IsStationary.hasDensityAtTop (hV : IsStationary V) (x : E) :
    (weight V).HasDensityAtTop k x ((weight V).upperDensityAtTop k x) := by
  rw [hV.upperDensityAtTop_eq_iSup x, Measure.hasDensityAtTop_iff]
  exact tendsto_atTop_iSup (hV.monotone_densityRatio x)

/-- If `V` is stationary in all of `E`, every mass ratio about `x` is at most the density at
infinity. -/
theorem IsStationary.densityRatio_le_upperDensityAtTop (hV : IsStationary V) (x : E) (R : ℝ) :
    (weight V).densityRatio k x R ≤ (weight V).upperDensityAtTop k x :=
  (hV.upperDensityAtTop_eq_iSup x).symm ▸ le_iSup ((weight V).densityRatio k x) R

/-- **The density at a point is at most the density at infinity**: if `V` is stationary in all of
`E`, then `Θ^k(‖V‖, x) ≤ Θ^k(‖V‖, ∞)`. -/
theorem IsStationary.upperDensity_le_upperDensityAtTop (hV : IsStationary V) (x : E) :
    (weight V).upperDensity k x ≤ (weight V).upperDensityAtTop k x :=
  (hV.upperDensity_le_densityRatio (ρ₀ := 2) (fun _ _ ↦ trivial) ⟨one_pos, one_lt_two⟩).trans
    (hV.densityRatio_le_upperDensityAtTop x 1)

/-- **The density at infinity bounds the masses of all balls**: if `V` is stationary in all of `E`,
then `‖V‖(B_R(x)) ≤ Θ^k(‖V‖, ∞) ω_k Rᵏ` for every radius `R`. -/
theorem IsStationary.weight_ball_le (hV : IsStationary V) (x : E) (R : ℝ) :
    weight V (ball x R) ≤
      (weight V).upperDensityAtTop k x * (TauCeti.unitBallVolume k * ENNReal.ofReal R ^ k) := by
  rw [← Measure.densityRatio_mul_unitBallVolume_mul_pow]
  gcongr
  exact hV.densityRatio_le_upperDensityAtTop x R

end Euclidean
