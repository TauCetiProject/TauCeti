/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic

/-!
# Flow-out of a set

For complete smooth fields, meeting a set and being reached from it describe the same
invariant set. The definition uses the former description even for partial flows.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Points whose trajectory meets the set `V` at some real time. -/
def flowOut (Z : (x : M) → TangentSpace I x) (V : Set M) : Set M :=
  {x | ∃ t : ℝ, flowOf Z t x ∈ V}

variable {Z : (x : M) → TangentSpace I x} {V : Set M} {x : M}

/-- Membership in the flow-out is witnessed by a hitting time. -/
theorem mem_flowOut : x ∈ flowOut Z V ↔ ∃ t : ℝ, flowOf Z t x ∈ V :=
  Iff.rfl

/-- Every set lies in its own flow-out. -/
theorem subset_flowOut : V ⊆ flowOut Z V :=
  fun x hx ↦ ⟨0, by rwa [flowOf_zero Z x]⟩

/-- Enlarging the target set enlarges its flow-out. -/
theorem flowOut_mono {W : Set M} (h : V ⊆ W) : flowOut Z V ⊆ flowOut Z W := by
  rintro _ ⟨t, ht⟩
  exact ⟨t, h ht⟩

section GroupLaw

variable (hadd : ∀ (s t : ℝ) (x : M), flowOf Z s (flowOf Z t x) = flowOf Z (s + t) x)
include hadd

/-- Under the flow group law, the flow-out consists of the points reached from the set by the
flow. -/
theorem mem_flowOut_iff :
    x ∈ flowOut Z V ↔ ∃ t : ℝ, ∃ y ∈ V, flowOf Z t y = x := by
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨-t, _, ht, ?_⟩, ?_⟩
  · rw [hadd, neg_add_cancel, flowOf_zero Z]
  · rintro ⟨t, y, hy, rfl⟩
    exact ⟨-t, by rwa [hadd, neg_add_cancel, flowOf_zero Z]⟩

/-- The flow-out is invariant when the flow satisfies the group law. -/
theorem flowOf_mem_flowOut_iff (s : ℝ) :
    flowOf Z s x ∈ flowOut Z V ↔ x ∈ flowOut Z V := by
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t + s, by rwa [← hadd]⟩, fun ⟨t, ht⟩ ↦ ⟨t - s, ?_⟩⟩
  rwa [hadd, sub_add_cancel]

end GroupLaw

end TauCeti
