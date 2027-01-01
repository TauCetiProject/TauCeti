/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.PointwiseLimit
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Smooth sections map continuously into the Sobolev spaces

Let `V` be a smooth real vector bundle over a compact manifold `M`. The smooth sections of `V` carry
the `C^∞` topology, of uniform convergence of all derivatives of the coefficients in local frames
(`ContMDiffSection.frameTopology`). This file proves that the map from smooth sections to the
Sobolev space `H^s(V)` of a square chart partition
(`TauCeti.SquareChartPartition.ofContMDiffSection`) is continuous for this topology, for every real
order `s` (`TauCeti.SquareChartPartition.continuous_ofContMDiffSection`).

For `s ≥ 0` this follows from the closed graph theorem: the smooth sections form a Fréchet space,
and a limit in `H^s(V)` of a sequence of smooth sections which converges in the `C^∞` topology is
determined by the pointwise limit (`TauCeti.SquareChartPartition.eq_ofContMDiffSection_of_tendsto`).
The other orders follow because `H^0(V)` maps continuously to `H^s(V)` for `s ≤ 0`.

The analogous statement for the Sobolev spaces of chart and frame data of a complex vector bundle is
`TauCeti.continuous_toSectionChartSobolevSpace`.
-/

public section

noncomputable section

open Bundle Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **Smooth sections map continuously into the Sobolev spaces.** Let `V` be a smooth vector bundle
over a compact manifold. For every real order `s`, the map from the smooth sections of `V` to
`H^s(V)` is continuous for the `C^∞` topology `ContMDiffSection.frameTopology` of any covering
family of smooth frames of `V`. -/
theorem continuous_ofContMDiffSection (hcover : ∀ x, ∃ i, x ∈ U i) (s : ℝ) :
    let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, E)) (n := ∞) e U hU
    Continuous (B.ofContMDiffSection s) := by
  let _ := ContMDiffSection.frameUniformSpace (I := 𝓘(ℝ, E)) (n := ∞) e U hU
  have := ContMDiffSection.isUniformAddGroup_frameUniformSpace (I := 𝓘(ℝ, E)) (n := ∞) e U hU
  have := ContMDiffSection.completeSpace_frameTopology (I := 𝓘(ℝ, E)) (n := ∞) e U hU hcover
  have := ContMDiffSection.metrizableSpace_frameTopology (I := 𝓘(ℝ, E)) (n := ∞) e U hU hcover
  have := ContMDiffSection.continuousSMul_frameTopology (I := 𝓘(ℝ, E)) (n := ∞) e U hU
  have hpos {r : ℝ} (hr : 0 ≤ r) : Continuous (B.ofContMDiffSection r) :=
    LinearMap.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits _ fun σ ζ u hσ hu ↦
      B.eq_ofContMDiffSection_of_tendsto hr hu fun x ↦
        ((ContMDiffSection.continuous_eval_const e U hU hcover x).tendsto ζ).comp hσ
  exact ((B.inclusion (le_max_left s 0)).continuous.comp (hpos (le_max_right s 0))).congr
    fun σ ↦ B.inclusion_ofContMDiffSection _ σ

end TauCeti.SquareChartPartition
