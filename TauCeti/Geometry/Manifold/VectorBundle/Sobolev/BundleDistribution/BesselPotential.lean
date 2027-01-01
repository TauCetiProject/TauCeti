/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Continuous
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# The embedding of `W^{k,p}(V)` in `H^{k,p}(V)`

Let `M` be a compact smooth Hausdorff manifold without boundary modelled on a finite-dimensional
real inner product space `E`, let `V → M` be a smooth real vector bundle with finite-dimensional
model fibre `F`, and let `1 < p < ∞`. A bundle `V` carries two Sobolev scales of integer order `k`:

* the space `W^{k,p}(V)` of `TauCeti.SobolevSection A volume p k`, the sections whose readings in
  the charts of a finite bundle atlas `A` have weak derivatives of order at most `k` in `Lᵖ`;
* the Bessel-potential space `H^{k,p}(V)` of a square chart partition `B` of the dual-density
  bundle `V →L |Λ|` (`TauCeti.SquareChartPartition.besselPotentialSpace`), the distributional
  sections whose localizations in the charts of `B` lie in the Euclidean `H^{k,p}`.

An element of `W^{k,p}(V)` is a distributional section of `V`
(`TauCeti.SobolevSection.toBundleDistribution`), and this distributional section is `H^{k,p}` with
respect to `B` (`TauCeti.SobolevSection.memBesselPotential_toBundleDistribution`). This file shows
that the resulting map

`W^{k,p}(V) → H^{k,p}(V)`

is a continuous linear injection (`TauCeti.SobolevSection.toBesselPotentialSpace`,
`TauCeti.SobolevSection.toBesselPotentialSpace_injective`), so that the `H^{k,p}` norm of a
`W^{k,p}` section is bounded by a constant multiple of its `W^{k,p}` norm
(`TauCeti.SobolevSection.exists_norm_ofMemBesselPotential_toBundleDistribution_le`). The map
represents the same distributional section
(`TauCeti.SobolevSection.besselPotentialToDistribution_toBesselPotentialSpace`), so it is
compatible with the identifications of the Bessel-potential spaces of two partitions
(`TauCeti.SobolevSection.besselPotentialSpaceCongr_toBesselPotentialSpace`).

Continuity comes from the closed graph theorem: both spaces are Banach spaces, and the value of the
represented distributional section at a fixed test is continuous on each of them
(`TauCeti.SobolevSection.continuous_toBundleDistribution_apply`,
`TauCeti.SquareChartPartition.continuous_besselPotentialToDistribution_apply`), so the graph of the
map is closed.

## Main declarations

* `TauCeti.SobolevSection.toBesselPotentialSpace`: the continuous linear map
  `W^{k,p}(V) → H^{k,p}(V)`, for `1 < p < ∞`.
* `TauCeti.SobolevSection.besselPotentialToDistribution_toBesselPotentialSpace`: it preserves the
  distributional section.
* `TauCeti.SobolevSection.toBesselPotentialSpace_injective`: it is injective.
* `TauCeti.SobolevSection.exists_norm_ofMemBesselPotential_toBundleDistribution_le`: the norm
  estimate `‖w‖_{H^{k,p}} ≤ C ‖w‖_{W^{k,p}}`.

## References

* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture II (the spaces `H^{s,p}`).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

namespace SobolevSection

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  {κ : Type*} [Fintype κ]
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

/-- The linear map underlying `TauCeti.SobolevSection.toBesselPotentialSpace`. -/
private def toBesselPotentialSpaceLinearMap :
    SobolevSection A volume p k →ₗ[ℝ] B.besselPotentialSpace k p :=
  (B.besselPotentialSpaceEquiv k p).symm.toLinearMap ∘ₗ
    (toBundleDistribution A volume p k).codRestrict (B.memBesselPotentialSubmodule k p)
      fun w ↦ (B.mem_memBesselPotentialSubmodule _ _).2
        (memBesselPotential_toBundleDistribution hp hp_top B w)

private theorem besselPotentialToDistribution_toBesselPotentialSpaceLinearMap
    (w : SobolevSection A volume p k) :
    B.besselPotentialToDistribution k p (toBesselPotentialSpaceLinearMap B hp hp_top w) =
      toBundleDistribution A volume p k w := by
  simp [toBesselPotentialSpaceLinearMap]

/-- **The embedding `W^{k,p}(V) → H^{k,p}(V)`.** Let `1 < p < ∞`. An element of `W^{k,p}(V)`, read
as a distributional section of `V`, is `H^{k,p}` with respect to the square chart partition `B` of
the dual-density bundle (`TauCeti.SobolevSection.memBesselPotential_toBundleDistribution`); this is
the continuous linear map sending it to the element of the Bessel-potential space of `B`
representing that distributional section
(`TauCeti.SobolevSection.besselPotentialToDistribution_toBesselPotentialSpace`). -/
def toBesselPotentialSpace : SobolevSection A volume p k →L[ℝ] B.besselPotentialSpace k p where
  toLinearMap := toBesselPotentialSpaceLinearMap B hp hp_top
  cont :=
    -- Stated separately: the search for it from the closed graph criterion times out.
    have : FirstCountableTopology (SobolevSection A volume p k) := inferInstance
    (toBesselPotentialSpaceLinearMap B hp hp_top).continuous_of_injective_comp_eq
    (continuous_pi fun φ ↦ continuous_toBundleDistribution_apply φ)
    (continuous_pi (B.continuous_besselPotentialToDistribution_apply k p))
    (DFunLike.coe_injective.comp B.besselPotentialToDistribution_injective) fun w ↦
      congrArg DFunLike.coe
        (besselPotentialToDistribution_toBesselPotentialSpaceLinearMap B hp hp_top w)

/-- The embedding `W^{k,p}(V) → H^{k,p}(V)` preserves the distributional section. -/
@[simp]
theorem besselPotentialToDistribution_toBesselPotentialSpace (w : SobolevSection A volume p k) :
    B.besselPotentialToDistribution k p (toBesselPotentialSpace B hp hp_top w) =
      toBundleDistribution A volume p k w :=
  besselPotentialToDistribution_toBesselPotentialSpaceLinearMap B hp hp_top w

/-- The image of `w ∈ W^{k,p}(V)` in `H^{k,p}(V)` is the tuple of localizations of its
distributional section. -/
theorem toBesselPotentialSpace_apply (w : SobolevSection A volume p k) :
    toBesselPotentialSpace B hp hp_top w =
      B.ofMemBesselPotential (memBesselPotential_toBundleDistribution hp hp_top B w) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The embedding `W^{k,p}(V) → H^{k,p}(V)` is injective. -/
theorem toBesselPotentialSpace_injective :
    Function.Injective (toBesselPotentialSpace B hp hp_top : SobolevSection A volume p k → _) :=
  fun w w' h ↦ toBundleDistribution_injective <| by
    rw [← besselPotentialToDistribution_toBesselPotentialSpace B hp hp_top w, h,
      besselPotentialToDistribution_toBesselPotentialSpace]

/-- The embeddings of `W^{k,p}(V)` in the Bessel-potential spaces of two square chart partitions
are compatible with the identification of those spaces. -/
@[simp]
theorem besselPotentialSpaceCongr_toBesselPotentialSpace {ν : Type*} [Fintype ν]
    (B' : SquareChartPartition ν 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (w : SobolevSection A volume p k) :
    B.besselPotentialSpaceCongr B' k hp hp_top (toBesselPotentialSpace B hp hp_top w) =
      toBesselPotentialSpace B' hp hp_top w :=
  B'.besselPotentialToDistribution_injective (by simp)

include hp hp_top in
/-- **The `H^{k,p}` norm is bounded by the `W^{k,p}` norm.** Let `1 < p < ∞`. There is a constant
`C` such that the `H^{k,p}` norm, with respect to the square chart partition `B`, of the
distributional section of every `w ∈ W^{k,p}(V)` is at most `C ‖w‖`. -/
theorem exists_norm_ofMemBesselPotential_toBundleDistribution_le :
    ∃ C, ∀ (w : SobolevSection A volume p k)
      (hw : B.MemBesselPotential k p (toBundleDistribution A volume p k w)),
      ‖B.ofMemBesselPotential hw‖ ≤ C * ‖w‖ :=
  ⟨‖toBesselPotentialSpace (A := A) (k := k) B hp hp_top‖, fun w _ ↦ by
    simpa [toBesselPotentialSpace_apply] using
      (toBesselPotentialSpace B hp hp_top).le_opNorm w⟩

end SobolevSection

end TauCeti
