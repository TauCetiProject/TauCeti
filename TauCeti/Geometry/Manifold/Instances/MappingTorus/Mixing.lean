/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.TopologicalMixing
public import TauCeti.Geometry.Manifold.Instances.MappingTorus
import TauCeti.Topology.Instances.AddCircle.Flow

/-!
# Constant-roof suspension flows are not mixing

If `M` is nonempty, the suspension flow `[t, x] ↦ [t + s, x]` on the mapping torus of any
diffeomorphism `φ` of `M` is not topologically mixing
(`TauCeti.SmoothMappingTorus.not_isTopologicallyMixing_flow`): the projection to the circle is a
semiconjugacy onto the rotation flow of the circle, whose time-one map is the identity.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Chapter 17.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **A constant-roof suspension is not mixing.** The suspension flow on the mapping torus of a
diffeomorphism of a nonempty manifold is not topologically mixing: it covers the rotation flow of
the circle, whose time-one map is the identity. -/
theorem not_isTopologicallyMixing_flow {n : ℕ∞ω} [Nonempty M] (φ : M ≃ₘ^n⟮I, I⟯ M) :
    ¬ (flow φ).IsTopologicallyMixing := fun h ↦ by
  have hs : Flow.IsSemiconjugacy (proj φ) (flow φ) (AddCircle.translationFlow 1) :=
    ⟨continuous_proj φ, proj_surjective φ, fun t y ↦ by
      rw [proj_flow, AddCircle.translationFlow_apply]⟩
  refine Flow.not_isTopologicallyMixing_of_apply_eq_id one_pos ?_ (h.of_isSemiconjugacy hs)
  exact (AddCircle.translationFlow_eq_id_iff 1).2 (AddSubgroup.mem_zmultiples 1)

end SmoothMappingTorus

end TauCeti
