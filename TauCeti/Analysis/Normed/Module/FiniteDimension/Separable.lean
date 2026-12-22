/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Topology.MetricSpace.HausdorffDistance

/-!
# Approximation of separable sets by finite-dimensional subspaces

A separable subset `S` of a normed space is approximated by an increasing sequence of
finite-dimensional subspaces: the distance from every point of `S` to the `n`-th subspace tends to
`0` (`TopologicalSpace.IsSeparable.exists_monotone_finiteDimensional_tendsto_infDist`). The space
itself need not be separable. This applies to the set of values of a strongly measurable function,
and replaces the choice of an orthonormal basis in arguments by projection onto finite-dimensional
subspaces.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne:
file `BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne,
declaration `exists_finiteDimensional_tendsto_starProjection`, stated there for the orthogonal
projections in a real Hilbert space.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

/-- **Finite-dimensional approximation of a separable set.** For a separable subset `S` of a
seminormed space, there is an increasing sequence of finite-dimensional subspaces whose distances
to every point of `S` tend to `0`. -/
theorem TopologicalSpace.IsSeparable.exists_monotone_finiteDimensional_tendsto_infDist
    (𝕜 : Type*) {E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {S : Set E} (hS : IsSeparable S) :
    ∃ V : ℕ → Submodule 𝕜 E, Monotone V ∧ (∀ n, FiniteDimensional 𝕜 (V n)) ∧
      ∀ x ∈ S, Tendsto (fun n ↦ Metric.infDist x (V n)) atTop (𝓝 0) := by
  obtain ⟨c, hc, hSc⟩ := hS
  -- Adding `0` to the countable set makes it nonempty, hence the range of a sequence.
  obtain ⟨u, hu⟩ := (hc.insert 0).exists_eq_range (insert_nonempty 0 c)
  have hmono : Monotone fun n ↦ Submodule.span 𝕜 (u '' Iic n) := fun m n hmn ↦
    Submodule.span_mono (image_mono (Iic_subset_Iic.2 hmn))
  refine ⟨_, hmono, fun n ↦ .span_of_finite 𝕜 ((finite_Iic n).image u), fun x hx ↦
    Metric.tendsto_infDist_of_mem_closure_iUnion (fun _ _ h ↦ hmono h) (closure_mono ?_ (hSc hx))⟩
  intro y hy
  obtain ⟨n, rfl⟩ := hu ▸ mem_insert_of_mem 0 hy
  exact mem_iUnion.2 ⟨n, Submodule.subset_span (mem_image_of_mem u self_mem_Iic)⟩
