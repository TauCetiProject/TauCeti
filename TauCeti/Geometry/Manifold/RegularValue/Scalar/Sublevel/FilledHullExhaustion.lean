/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.ConnectedExhaustion
public import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Topology.FilledHullExhaustion

/-!
# Filled-hull exhaustions of smooth manifolds (L4)

This file instantiates the hole-filling exhaustion of `TauCeti.Topology.FilledHullExhaustion` with
the connected regular exhaustion of
`TauCeti.exists_compactExhaustion_isConnected_scalarRegularSublevel` from `#56941`. On a
noncompact, connected, finite-dimensional smooth manifold without boundary with a base point `p`,
it produces:

* a compact exhaustion `K` by connected regular zero sublevels `K n = {g n ≤ 0}` with connected
  interiors containing `p`;
* a second compact exhaustion `L` whose stages are the relatively compact filled hulls
  `L n = relCompactFilledHull M (K n)` of the first one; and
* the structural properties of the filled hulls: each `L n` is connected, contains `p` in its
  interior, has frontier contained in `K n`, and every component of `M \ L n` has noncompact
  closure.

The filled hulls `L n` are the compact regular domains on which the retraction assembly (L5) of
the Anghel–Stan construction operates; the remaining geometric input is the regular-domain
boundary decomposition and connected frontier (A2/A3-1 and L2) together with the ray-slit
retraction (L3).

## Main results

* `TauCeti.exists_filledHull_compactExhaustion`: the manifold-level L4 hole-filling exhaustion.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **L4 manifold hole-filling exhaustion.** A noncompact, preconnected, finite-dimensional
Hausdorff sigma-compact smooth manifold without boundary and a base point `p` admit a compact
exhaustion `K` by connected regular zero sublevels with connected interiors containing `p`, and a
compact exhaustion `L` by their relatively compact filled hulls. Each filled hull is connected,
contains `p` in its interior and has frontier in the corresponding original stage, and every
complementary component of a filled hull has noncompact closure. -/
theorem exists_filledHull_compactExhaustion [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [PreconnectedSpace M] [NoncompactSpace M] (p : M) :
    ∃ (K L : CompactExhaustion M) (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
      (∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = relCompactFilledHull M (K n)) ∧
      (∀ n, IsConnected (L n) ∧ p ∈ interior (L n) ∧ frontier (L n) ⊆ K n) ∧
      (∀ n, ∀ x, x ∉ L n → ¬IsCompact (closure (connectedComponentIn (L n)ᶜ x))) := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨K, g, hK⟩ := exists_compactExhaustion_isConnected_scalarRegularSublevel (I := I) p
  have hKpre : ∀ n, IsPreconnected (K n) := fun n => (hK n).2.2.2.1.isPreconnected
  have hKne : ∀ n, (K n).Nonempty := fun n => (hK n).2.2.2.1.nonempty
  have hp : ∀ n, p ∈ interior (K n) := fun n => (hK n).2.2.1
  have hfill := filledHull_exhaustion_of_compactExhaustion K hKpre hKne p hp
  have hUnion : ⋃ n, relCompactFilledHull M (K n) = univ := by
    apply subset_antisymm (subset_univ _)
    rw [← K.iUnion_eq]
    exact iUnion_mono fun n => subset_relCompactFilledHull (K n)
  let L : CompactExhaustion M :=
    { toFun := fun n => relCompactFilledHull M (K n)
      isCompact' := fun n => (hfill n).1
      subset_interior_succ' := fun n => (hfill n).2.2.2.1
      iUnion_eq' := hUnion }
  exact ⟨K, L, g, hK, fun _ => rfl,
    fun n => ⟨(hfill n).2.1, (hfill n).2.2.1, (hfill n).2.2.2.2⟩,
    fun _ x hx =>
      not_isCompact_closure_connectedComponentIn_compl_relCompactFilledHull hx⟩

end TauCeti
