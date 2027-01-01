/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
import TauCeti.Analysis.Sobolev.BesselPotential.Separable

/-!
# The Sobolev spaces of distributional sections are second countable

The Sobolev space `H^s` of a square chart partition is a subspace of a finite Hilbert sum of
Bessel-potential spaces `H^s(E, ℂ)`. These are separable, so `H^s` is second countable.
-/

public section

open Bundle
open scoped Manifold ContDiff BesselPotentialSpace

namespace TauCeti.SquareChartPartition

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- The Sobolev space `H^s` of a square chart partition is second countable. -/
instance secondCountableTopology_sobolevSpace (A : SquareChartPartition ι I F V) (s : ℝ) :
    SecondCountableTopology (A.sobolevSpace s) :=
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have := (PiLp.homeomorph 2 fun _ : ι × Fin (Module.finrank ℝ F) ↦
    H^{s}(E, ℂ)).secondCountableTopology
  TopologicalSpace.Subtype.secondCountableTopology _

end TauCeti.SquareChartPartition
