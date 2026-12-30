/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action

/-!
# The integrated action as a Bochner integral

Let `m` be a left-invariant measure on a Hausdorff topological group `G` that is finite on compact
sets, let `𝕜` be `ℝ` or `ℂ`, and let `ρ` be a smooth representation of `G` over `𝕜`. For the
`𝕜`-valued Haar measure `TauCeti.HaarMeasureWithValues.ofMeasureRCLike 𝕜 m` the integrated action
`f · v` of a locally constant function `f` with compact support is defined by finite sums, and the
space of `ρ` has no topology. Its image under a linear map to a Banach space, for instance under a
linear functional, is a Bochner integral against `m`.

## Main results

* `TauCeti.HaarMeasureWithValues.map_integratedAction_ofMeasureRCLike`:
  `φ (f · v) = ∫ f(g) • φ (ρ(g) v) dm(g)` for a linear map `φ` to a Banach space.
-/

public section

open LocallyConstant MeasureTheory

namespace TauCeti.HaarMeasureWithValues

variable (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsMulLeftInvariant]
  [IsFiniteMeasureOnCompacts m]

/-- **The integrated action as a Bochner integral.** For a linear map `φ` from a smooth
representation to a Banach space, `φ (f · v) = ∫ f(g) • φ (ρ(g) v) dm(g)`. -/
theorem map_integratedAction_ofMeasureRCLike {V E : Type*} [AddCommMonoid V] [Module 𝕜 V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (ρ : Representation 𝕜 G V) [ρ.IsSmooth] (φ : V →ₗ[𝕜] E) (f : compactlySupported 𝕜 G 𝕜)
    (v : V) :
    φ (integratedAction (ofMeasureRCLike 𝕜 m) ρ f v) =
      ∫ g, (f : LocallyConstant G 𝕜) g • φ (ρ g v) ∂m := by
  rw [integratedAction_apply, ← CompactOpensAddContent.integral_comp_comm,
    integral_ofMeasureRCLike]
  simp

end TauCeti.HaarMeasureWithValues
