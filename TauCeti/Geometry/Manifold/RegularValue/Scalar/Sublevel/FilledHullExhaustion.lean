/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.ConnectedExhaustion
import TauCeti.Geometry.Manifold.Topology
public import TauCeti.Topology.FilledIn.Exhaustion
import TauCeti.Topology.Compactness.Compact

/-!
# Filled-hull exhaustions of smooth manifolds

This file instantiates the hole-filling construction of `TauCeti.Topology.FilledIn.Exhaustion`
with the connected regular exhaustion of
`TauCeti.exists_compactExhaustion_isConnected_scalarRegularSublevel`. On a noncompact, connected,
finite-dimensional smooth manifold without boundary with a base point `p`, it produces:

* a compact exhaustion `K` by connected regular zero sublevels `K n = {g n ≤ 0}` with connected
  interiors containing `p`;
* a second compact exhaustion `L` whose stages are the filled hulls `L n = fillIn univ (K n)` of
  the first one, so `L` is a compact exhaustion by connected filled hulls; and
* the structural properties of the filled hulls: each `L n` is connected, contains `p` in its
  interior, has frontier contained in `frontier (K n)`, and every component of `M \ L n` has
  noncompact closure.

## Main results

* `TauCeti.exists_compactExhaustion_fillIn_univ_scalarRegularSublevel`: the manifold-level
  hole-filling exhaustion.

## References

* C. Anghel and R. Stan, *Uniformization of Riemann surfaces revisited*,
  arXiv:2008.12189v2, §6 (Theorem 12). This file formalizes the first step of their exhaustion
  proof: enlarging the connected regular sublevel stages `K n` by filling in the relatively compact
  complementary components, so that each complementary component of the resulting stage
  `L n = fillIn univ (K n)` has noncompact closure.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Manifold hole-filling exhaustion.** A noncompact, preconnected, finite-dimensional Hausdorff
sigma-compact smooth manifold without boundary and a base point `p` admit a compact exhaustion `K`
by connected regular zero sublevels with connected interiors containing `p`, and a compact
exhaustion `L` by their filled hulls. Each filled hull is connected, contains `p` in its interior
and has frontier in the frontier of the corresponding original stage, and every complementary
component of a filled hull has noncompact closure. -/
theorem exists_compactExhaustion_fillIn_univ_scalarRegularSublevel [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M] [NoncompactSpace M] (p : M) :
    ∃ (K L : CompactExhaustion M) (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
      (∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = fillIn univ (K n)) ∧
      (∀ n, IsConnected (L n) ∧ p ∈ interior (L n) ∧ frontier (L n) ⊆ frontier (K n)) ∧
      (∀ n, ∀ x, x ∉ L n → ¬IsCompact (closure (connectedComponentIn (L n)ᶜ x))) := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨K, g, hK⟩ := exists_compactExhaustion_isConnected_scalarRegularSublevel (I := I) p
  have hKpre : ∀ n, IsPreconnected (K n) := fun n => (hK n).2.2.2.1.isPreconnected
  have hKne : ∀ n, (K n).Nonempty := fun n => (hK n).2.2.2.1.nonempty
  have hp : ∀ n, p ∈ interior (K n) := fun n => (hK n).2.2.1
  have hX : ∀ x : M, ¬IsCompact (connectedComponent x) := not_isCompact_connectedComponent
  have hKclosed : ∀ n, IsClosed (K n) := fun n => (K.isCompact n).isClosed
  have hLapply : ∀ n, K.fillIn hX n = fillIn univ (K n) := fun n =>
    CompactExhaustion.fillIn_apply K hX n
  have hLconn : ∀ n, IsConnected (fillIn univ (K n)) := fun n =>
    (hKclosed n).isConnected_fillIn isOpen_univ (hKpre n) (hKne n)
  have hpint : ∀ n, p ∈ interior (fillIn univ (K n)) := fun n =>
    interior_mono ((fillIn univ).le_closure (K n)) (hp n)
  have hfront : ∀ n, frontier (fillIn univ (K n)) ⊆ frontier (K n) := fun n =>
    (hKclosed n).frontier_fillIn_subset_frontier isOpen_univ
  refine ⟨K, K.fillIn hX, g, hK, hLapply, fun n => ?_, fun n x hx => ?_⟩
  · rw [hLapply n]
    exact ⟨hLconn n, hpint n, hfront n⟩
  · rw [hLapply n] at hx ⊢
    exact not_isCompact_closure_connectedComponentIn_compl_fillIn_univ hx

end TauCeti
