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
`TauCeti.exists_compactExhaustion_isConnected_scalarRegularSublevel`. On a connected,
finite-dimensional, Hausdorff, sigma-compact smooth manifold without boundary with a base point `p`,
it produces:

* a compact exhaustion `K` by connected regular zero sublevels `K n = {g n ≤ 0}` with connected
  interiors containing `p`;
* a second compact exhaustion `L` whose stages are the filled hulls `L n = fillIn univ (K n)` of
  the first one, so `L` is a compact exhaustion by connected filled hulls (on a compact manifold,
  `L n = univ` for all `n`); and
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
  complementary components, so that on a noncompact manifold each complementary component of the
  resulting stage `L n = fillIn univ (K n)` has noncompact closure.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Manifold hole-filling exhaustion.** A preconnected, finite-dimensional, Hausdorff,
sigma-compact smooth manifold without boundary and a base point `p` admit a compact exhaustion `K`
by connected regular zero sublevels with connected interiors containing `p`, and a compact
exhaustion `L` by their filled hulls. Each filled hull is connected, contains `p` in its interior
and has frontier in the frontier of the corresponding original stage, and every complementary
component of a filled hull has noncompact closure. On a compact manifold,
`fillIn univ (K n) = univ` for every `n`, so `L` is the constant exhaustion by `univ`. -/
theorem exists_compactExhaustion_fillIn_univ_scalarRegularSublevel [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M] (p : M) :
    ∃ (K L : CompactExhaustion M) (g : ℕ → C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
      (∀ n, IsRegularValue I 𝓘(ℝ) (g n) 0 ∧ K n = {x | g n x ≤ 0} ∧
        p ∈ interior (K n) ∧ IsConnected (K n) ∧ IsConnected (interior (K n))) ∧
      (∀ n, L n = fillIn univ (K n)) ∧
      (∀ n, IsConnected (L n) ∧ p ∈ interior (L n) ∧ frontier (L n) ⊆ frontier (K n)) ∧
      (∀ n, ∀ x, x ∉ L n → ¬IsCompact (closure (connectedComponentIn (L n)ᶜ x))) := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨K, g, hK⟩ := exists_compactExhaustion_isConnected_scalarRegularSublevel (I := I) p
  have hKconn : ∀ n, IsConnected (K n) := fun n => (hK n).2.2.2.1
  have hp : ∀ n, p ∈ interior (K n) := fun n => (hK n).2.2.1
  have hKclosed : ∀ n, IsClosed (K n) := fun n => (K.isCompact n).isClosed
  by_cases hM : CompactSpace M
  · -- On a compact manifold every filling in the whole space is the whole space.
    have : CompactSpace M := hM
    have hfill : ∀ n, fillIn univ (K n) = univ := fun n => fillIn_univ_eq_univ (K n)
    have hconnUniv : IsConnected (univ : Set M) := ⟨⟨p, mem_univ p⟩, isPreconnected_univ⟩
    let L : CompactExhaustion M :=
      { toFun := fun _ => univ
        isCompact' := fun _ => isCompact_univ
        subset_interior_succ' := fun _ => by simp
        iUnion_eq' := by
          ext x
          simp }
    refine ⟨K, L, g, hK, ?_, ?_, ?_⟩
    · intro n
      rw [hfill n]
      rfl
    · intro n
      refine ⟨?_, ?_, ?_⟩
      · change IsConnected (univ : Set M)
        exact hconnUniv
      · change p ∈ interior (univ : Set M)
        simp
      · change frontier (univ : Set M) ⊆ frontier (K n)
        simp
    · intro n x hx
      exact absurd (by change x ∈ (univ : Set M); exact mem_univ x) hx
  · have : NoncompactSpace M := not_compactSpace_iff.mp hM
    have hX : ∀ x : M, ¬IsCompact (connectedComponent x) := not_isCompact_connectedComponent
    refine ⟨K, K.fillIn hX, g, hK, fun n => CompactExhaustion.fillIn_apply K hX n, ?_, ?_⟩
    · intro n
      rw [CompactExhaustion.fillIn_apply K hX n]
      refine ⟨?_, ?_, ?_⟩
      · exact IsConnected.fillIn (by rw [← compl_eq_univ_sdiff]; exact (hKclosed n).isOpen_compl)
          (hKconn n)
      · exact interior_mono ((fillIn univ).le_closure (K n)) (hp n)
      · exact (isOpen_univ.sdiff (hKclosed n)).frontier_fillIn_subset_frontier
    · intro n x hx
      rw [CompactExhaustion.fillIn_apply K hX n] at hx ⊢
      exact not_isCompact_closure_connectedComponentIn_compl_fillIn_univ hx

end TauCeti
