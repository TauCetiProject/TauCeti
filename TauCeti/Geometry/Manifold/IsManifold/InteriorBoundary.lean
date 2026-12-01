/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Manifold interior, boundary, and common supports

A model space `H`, charted over itself, has the identity as its preferred chart. So a point of `H`
is an interior point for a model with corners `I` exactly when `I` sends it into the interior of
its range (`ModelWithCorners.isInteriorPoint_iff_mem_interior_range_self`).

A family agreeing with a fixed map off one closed subset of the manifold interior agrees with it
on a single open neighborhood of the boundary. Restriction to an open submanifold containing a
common compact interior support preserves that support as the preimage under inclusion.
-/

public section

open Function Set TopologicalSpace

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}

/-- On a model space, a point is an interior point exactly when the model sends it into the
interior of its range. -/
theorem isInteriorPoint_iff_mem_interior_range_self {z : H} :
    I.IsInteriorPoint z ↔ I z ∈ interior (range I) := by
  rw [IsInteriorPoint, extChartAt_self_apply]

end ModelWithCorners

section FamilySupport

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {T N : Type*}

/-- If a family agrees with one map away from a fixed closed subset of the manifold interior,
one open neighborhood of the boundary works for the whole family. -/
theorem IsClosed.exists_isOpen_boundary_subset_eqOn_family {K : Set M} {S : Set T}
    (hK : IsClosed K) (hKi : K ⊆ I.interior M) {F : T → M → N} {f : M → N}
    (hF : ∀ t ∈ S, EqOn (F t) f Kᶜ) :
    ∃ U : Set M, IsOpen U ∧ I.boundary M ⊆ U ∧ ∀ t ∈ S, EqOn (F t) f U := by
  refine ⟨Kᶜ, hK.isOpen_compl, ?_, hF⟩
  exact fun _ hx hxK ↦ Set.disjoint_left.mp (I.disjoint_interior_boundary (M := M)) (hKi hxK) hx

/-- The preimage of a common compact interior support in an open submanifold containing it is
compact, lies in the submanifold interior, and supports the restricted family. -/
theorem TopologicalSpace.Opens.isCompact_preimage_subset_interior_eqOn_compl
    {K : Set M} {S : Set T} (U : Opens M) (hK : IsCompact K) (hKU : K ⊆ (U : Set M))
    (hKi : K ⊆ I.interior M) {F : T → M → N} {f : M → N}
    (hF : ∀ t ∈ S, EqOn (F t) f Kᶜ) :
    IsCompact ((Subtype.val : U → M) ⁻¹' K) ∧
      (Subtype.val : U → M) ⁻¹' K ⊆ I.interior U ∧
      ∀ t ∈ S, EqOn (F t ∘ Subtype.val) (f ∘ Subtype.val)
        ((Subtype.val : U → M) ⁻¹' K)ᶜ := by
  refine ⟨?_, ?_, fun t ht x hx ↦ hF t ht hx⟩
  · apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    rwa [Subtype.range_coe]
  · rw [I.interior_open]
    exact fun _ hx ↦ hKi hx

end FamilySupport
