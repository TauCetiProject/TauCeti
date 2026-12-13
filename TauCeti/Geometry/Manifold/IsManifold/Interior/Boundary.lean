/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Interior points, density of the manifold interior, and common supports

A model space `H`, charted over itself, has the identity as its preferred chart. So a point of `H`
is an interior point for a model with corners `I` exactly when `I` sends it into the interior of
its range (`ModelWithCorners.isInteriorPoint_iff_mem_interior_range_self`).

The intrinsic interior of a `C^n` manifold with `n ≠ 0` is dense
(`ModelWithCorners.dense_interior`), allowing properties of its closure to be transferred to
the whole manifold. More generally, the interior of a charted space is dense as soon as every
extended preferred chart detects interior points (`ModelWithCorners.dense_interior_of_chart`); in a
`C^n` manifold with `n ≠ 0` they do
(`ModelWithCorners.mem_interior_iff_extChartAt_mem_interior_range`).

A family agreeing with a fixed map off one closed subset of the manifold interior agrees with it
on a single open neighborhood of the boundary. Restriction to an open submanifold containing a
common compact interior support preserves that support as the preimage under inclusion.
-/

public section

open Function Manifold Set TopologicalSpace
open scoped ContDiff

namespace ModelWithCorners

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}

/-- On a model space, a point is an interior point exactly when the model sends it into the
interior of its range. -/
@[simp] theorem isInteriorPoint_iff_mem_interior_range_self {z : H} :
    I.IsInteriorPoint z ↔ I z ∈ interior (range I) := by
  rw [IsInteriorPoint, extChartAt_self_apply]

/-- The intrinsic interior of a charted space is dense when every extended preferred chart detects
interior points: it reads a point of its source in the interior of the range of `I` exactly when
that point is an interior point. -/
theorem dense_interior_of_chart {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (hInterior : ∀ x, ∀ y ∈ (extChartAt I x).source,
      y ∈ I.interior M ↔ extChartAt I x y ∈ interior (range I)) :
    Dense (I.interior M) := by
  intro x
  have hx := (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt.mem_closure_image
    (extChartAt_target_subset_closure_interior (mem_extChartAt_target (I := I) x))
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at hx
  refine closure_mono ?_ hx
  rintro y ⟨z, hz, rfl⟩
  have hz' := interior_subset hz
  refine (hInterior x _ ((extChartAt I x).map_target hz')).2 ?_
  rw [(extChartAt I x).right_inv hz']
  exact interior_mono (extChartAt_target_subset_range x) hz

/-- In a `C^n` manifold with `n ≠ 0`, the extended preferred chart at `x` reads a point `y` of its
source in the interior of the range of `I` exactly when `y` is an interior point. -/
theorem mem_interior_iff_extChartAt_mem_interior_range {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M] (hn : n ≠ 0) {x y : M}
    (hy : y ∈ (extChartAt I x).source) :
    y ∈ I.interior M ↔ extChartAt I x y ∈ interior (range I) :=
  (I.isInteriorPoint_iff_of_mem_atlas hn (chart_mem_atlas H x)
    (by rwa [← extChartAt_source I])).trans
    ((extChartAt_target_eventuallyEqSet_of_mem ((extChartAt I x).map_source hy)).mem_interior_iff)

/-- The intrinsic interior of a `C^n` manifold with `n ≠ 0` is dense. -/
theorem dense_interior {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ∞ω} [IsManifold I n M] (hn : n ≠ 0) : Dense (I.interior M) :=
  dense_interior_of_chart fun _ _ ↦ I.mem_interior_iff_extChartAt_mem_interior_range hn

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
