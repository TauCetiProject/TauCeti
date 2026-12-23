/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
-- Private: used only inside proofs.
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Slices of a parameter-preserving chart

Let `Ψ` be an open partial homeomorphism from `P × M` to `P × V`, for a normed space `P` of
parameters, a manifold `M` and a normed space `V`, which preserves the parameter. Its slice at
`s : P` (`OpenPartialHomeomorph.slice`) is the open partial homeomorphism `w ↦ (Ψ (s, w)).2` from
`M` to `V`, a chart of `M` for each parameter. This file shows that the slices of a chart which is
differentiable in both directions are again differentiable in both directions
(`OpenPartialHomeomorph.MDifferentiable.slice`). This is how a normal form for a family of
functions, stated in one chart of `P × M`, is read in charts of `M` at each parameter, as for
Cerf's normal form at a birth–death point.

## Main results

* `OpenPartialHomeomorph.MDifferentiable.slice`: the slices of a parameter-preserving chart which
  is differentiable in both directions are differentiable in both directions.
-/

public section

open scoped Manifold

namespace OpenPartialHomeomorph.MDifferentiable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H M : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {P V : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **The slices of a differentiable parameter-preserving chart are differentiable.** If an open
partial homeomorphism `Ψ` from `P × M` to `P × V` preserves the parameter and is differentiable
in both directions, then so is its slice `w ↦ (Ψ (s, w)).2` at every parameter `s`. -/
theorem slice {Ψ : OpenPartialHomeomorph (P × M) (P × V)} (hΨ : ∀ p ∈ Ψ.source, (Ψ p).1 = p.1)
    (hd : Ψ.MDifferentiable (𝓘(𝕜, P).prod I) 𝓘(𝕜, P × V)) (s : P) :
    (Ψ.slice hΨ s).MDifferentiable I 𝓘(𝕜, V) := by
  refine ⟨fun w hw ↦ ?_, fun y hy ↦ ?_⟩
  · -- The slice is `Prod.snd ∘ Ψ ∘ (s, ·)`.
    rw [OpenPartialHomeomorph.coe_slice]
    have hsnd : _root_.MDifferentiable 𝓘(𝕜, P × V) 𝓘(𝕜, V) Prod.snd :=
      (contDiff_snd (n := 1)).contMDiff.mdifferentiable one_ne_zero
    exact ((hsnd _).comp w ((hd.mdifferentiableAt ((Ψ.mem_slice_source hΨ s).1 hw)).comp w
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id))).mdifferentiableWithinAt
  · -- Its inverse is `Prod.snd ∘ Ψ⁻¹ ∘ (s, ·)`.
    rw [OpenPartialHomeomorph.coe_slice_symm]
    have hmk : _root_.MDifferentiable 𝓘(𝕜, V) 𝓘(𝕜, P × V) fun y ↦ (s, y) :=
      ((contDiff_const (c := s)).prodMk (contDiff_id (n := 1))).contMDiff.mdifferentiable
        one_ne_zero
    exact (mdifferentiableAt_snd.comp y ((hd.mdifferentiableAt_symm
      ((Ψ.mem_slice_target hΨ s).1 hy)).comp y (hmk y))).mdifferentiableWithinAt

end OpenPartialHomeomorph.MDifferentiable
