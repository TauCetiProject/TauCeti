/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.MeasureTheory.Measure.Vague

/-!
# Ball masses under vague convergence to an affine subspace

Let `U` be a subspace of a finite-dimensional real inner product space. If locally finite measures
on an open set `Ω` converge vaguely to the Euclidean Hausdorff measure of an affine subspace with
direction `U`, then the masses of a ball of radius `r > 0` centered at a point of the affine
subspace, with closed ball inside `Ω`, converge to `ω_d r ^ d`, where `d` is the dimension of `U`
and `ω_d` the volume of the unit ball
(`MeasureTheory.Measure.tendsto_real_preimage_ball_div_of_tendsto_integral_compactlySupported`).
The boundary sphere has measure zero for the limit, so this is the portmanteau theorem for vague
convergence.
-/

public section

open Filter Metric Module Set TauCeti TopologicalSpace
open scoped CompactlySupported Topology

namespace MeasureTheory.Measure

/-- If locally finite measures on an open set `Ω` converge vaguely to the Euclidean Hausdorff
measure of an affine subspace, then the ratios of the mass of a ball centered at a point of the
affine subspace, with closed ball inside `Ω`, to the volume of the ball of the same radius and of
the dimension of the subspace converge to one. -/
theorem tendsto_real_preimage_ball_div_of_tendsto_integral_compactlySupported
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {l : Filter ι} {Ω : Opens E} {μs : ι → Measure Ω}
    [∀ i, IsLocallyFiniteMeasure (μs i)] {U : Submodule ℝ E} {a x : E}
    (hx : x ∈ AffineSubspace.mk' a U) {r : ℝ} (hr : 0 < r) (hrΩ : closedBall x r ⊆ Ω)
    (h : ∀ f : C_c(Ω, ℝ), Tendsto (fun i ↦ ∫ y, f y ∂μs i) l
      (𝓝 (∫ y, f y ∂(μHE[finrank ℝ U].restrict (AffineSubspace.mk' a U : Set E)).comap
        ((↑) : Ω → E)))) :
    Tendsto (fun i ↦ (μs i).real ((↑) ⁻¹' ball x r) /
      ((unitBallVolume (finrank ℝ U)).toReal * r ^ finrank ℝ U)) l (𝓝 1) := by
  let ν := μHE[finrank ℝ U].restrict (AffineSubspace.mk' a U : Set E)
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have hemb : MeasurableEmbedding ((↑) : Ω → E) := .subtypeVal Ω.isOpen.measurableSet
  have hν {s : Set E} (hs : s ⊆ closedBall x r) :
      ν.comap ((↑) : Ω → E) ((↑) ⁻¹' s) = ν s := by
    rw [hemb.comap_preimage, Subtype.range_val_subtype, SetLike.setOfPred_mem_eq,
      inter_eq_left.mpr (hs.trans hrΩ)]
  have hc : IsCompact (((↑) : Ω → E) ⁻¹' closedBall x r) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x r)
      (by simpa using hrΩ)
  -- The boundary of the ball has limit measure zero.
  have hfrontier : ν.comap ((↑) : Ω → E) (frontier ((↑) ⁻¹' ball x r)) = 0 := by
    refine measure_mono_null ((continuous_subtypeVal.frontier_preimage_subset (ball x r)).trans
      (preimage_mono frontier_ball_subset_sphere)) ?_
    rw [hν sphere_subset_closedBall,
      Submodule.euclideanHausdorffMeasure_restrict_mk'_apply_sphere hx hr.ne']
  have hlim := tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported h
    (measurableSet_ball.preimage measurable_subtypeVal)
    (hc.of_isClosed_subset isClosed_closure (closure_minimal (preimage_mono ball_subset_closedBall)
      (isClosed_closedBall.preimage continuous_subtypeVal))) hfrontier
  -- The limit measure of the ball is the volume normalization.
  have hball : ν (ball x r) = unitBallVolume (finrank ℝ U) * ENNReal.ofReal r ^ finrank ℝ U := by
    rw [Submodule.euclideanHausdorffMeasure_restrict_mk'_apply_ball hx,
      volume_ball_eq_unitBallVolume_mul _ hr, finrank_euclideanSpace_fin]
  rw [hν ball_subset_closedBall, hball] at hlim
  have hreal := ((ENNReal.tendsto_toReal (unitBallVolume_mul_ofReal_pow_ne_top _ r)).comp
    hlim).div_const ((unitBallVolume (finrank ℝ U)).toReal * r ^ finrank ℝ U)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, div_self (mul_ne_zero
    (ENNReal.toReal_ne_zero.mpr ⟨unitBallVolume_ne_zero _, unitBallVolume_ne_top _⟩)
    (pow_ne_zero _ hr.ne'))] at hreal

end MeasureTheory.Measure
