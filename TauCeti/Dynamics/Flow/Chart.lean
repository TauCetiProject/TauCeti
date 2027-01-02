/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
-- Private: a point and its image under a time map lie in the same invariant set.
import TauCeti.Dynamics.Flow.Stable

/-!
# Transporting `C^n` charts along a flow

A `C^n` chart with `C^n` inverse that cuts out a set invariant under a flow with `C^n` time maps
can be moved along the orbits of the flow: composed with a time map, it becomes a `C^n` chart
around any point whose orbit reaches its source, cutting out the same set. This is how a local
description of a stable or unstable set near a fixed point becomes a description around every
point of that set.

## Main declarations

* `TauCeti.exists_chart_of_isInvariant`: if an orbit of a flow with `C^n` time maps reaches the
  source of a `C^n` chart cutting out an invariant set, there is a `C^n` chart around its starting
  point cutting out the same set by the same condition. The statement gives only the existence of
  the chart; the proof takes the composition of the given chart with a time map.
-/

public section

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : WithTop ℕ∞}

/-- **Transporting a chart along a flow.** Let `φ` be a flow whose time maps are `C^n`, and `S` a
set invariant under it that is cut out on the source of a `C^n` chart `q` with `C^n` inverse by
`q w ∈ L`. If the orbit of `y` reaches the source of `q` at time `T`, there is a `C^n` chart `e`
around `y`, with `C^n` inverse, cutting out `S` by the same condition `e w ∈ L`. The proof takes `q`
composed with the time-`T` map; the statement does not say that `e` is this composition. -/
theorem exists_chart_of_isInvariant {τ : Type*} [TopologicalSpace τ] [AddGroup τ]
    {φ : _root_.Flow τ E} (hφ : ∀ t, ContDiff 𝕜 n (φ t)) {S : Set E}
    (hS : IsInvariant φ S) {q : OpenPartialHomeomorph E F}
    (hqC : ∀ z ∈ q.source, ContDiffAt 𝕜 n q z) (hqCs : ∀ z ∈ q.target, ContDiffAt 𝕜 n q.symm z)
    {L : Set F} (hqS : ∀ w ∈ q.source, w ∈ S ↔ q w ∈ L) {y : E} {T : τ}
    (hT : φ T y ∈ q.source) :
    ∃ e : OpenPartialHomeomorph E F, y ∈ e.source ∧
      (∀ z ∈ e.source, ContDiffAt 𝕜 n e z) ∧
      (∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z) ∧
      ∀ z ∈ e.source, z ∈ S ↔ e z ∈ L := by
  let e := (φ.toHomeomorph T).toOpenPartialHomeomorph.trans q
  have hesource : e.source = {z | φ T z ∈ q.source} := by
    ext z
    simp [e]
  have he : (e : E → F) = q ∘ φ T := by
    ext z
    simp [e]
  have hes : (e.symm : F → E) = φ (-T) ∘ q.symm := by
    ext z
    simp [e]
  refine ⟨e, by rw [hesource]; exact hT, fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hesource] at hz
    rw [he]
    exact (hqC _ hz).comp z (hφ T).contDiffAt
  · rw [OpenPartialHomeomorph.trans_target] at hz
    rw [hes]
    exact (hφ (-T)).contDiffAt.comp z (hqCs z hz.1)
  · rw [hesource] at hz
    rw [he]
    exact (hS.flow_apply_mem_iff T).symm.trans (hqS _ hz)

end TauCeti
