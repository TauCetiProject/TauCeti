/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic

/-!
# Distance-transitive graphs

We define `SimpleGraph.IsDistanceTransitive` and show that it implies
`SimpleGraph.IsDistanceRegular` from `TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Basic`.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, Springer, 2001, §4.5.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*}

/-- A graph `G` is distance-transitive if it is connected and any ordered pair of vertices
can be carried by a graph automorphism to any ordered pair at the same distance. -/
structure IsDistanceTransitive (G : SimpleGraph V) : Prop where
  /-- The graph `G` is connected. -/
  connected : G.Connected
  /-- Equal distances allow an automorphism `φ` that maps `x` to `x'` and `y` to `y'`. -/
  exists_iso_of_dist_eq {x y x' y' : V} (h : G.dist x y = G.dist x' y') :
    ∃ φ : G ≃g G, φ x = x' ∧ φ y = y'

/-- The structure fields characterize distance-transitivity. -/
@[simp] theorem isDistanceTransitive_def {G : SimpleGraph V} :
    G.IsDistanceTransitive ↔ G.Connected ∧
      ∀ ⦃x y x' y' : V⦄, G.dist x y = G.dist x' y' →
        ∃ φ : G ≃g G, φ x = x' ∧ φ y = y' := by
  constructor
  · intro h
    exact ⟨h.connected, fun {_ _ _ _} hdist ↦ h.exists_iso_of_dist_eq hdist⟩
  · rintro ⟨hconn, htrans⟩
    exact ⟨hconn, fun hdist ↦ htrans hdist⟩

namespace Iso

/-- A graph isomorphism transports the number of neighbours satisfying a distance predicate. -/
theorem card_filter_adj_dist_eq {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (x y : V) (p : ℕ → Prop) [DecidablePred p] :
    #{z | G.Adj y z ∧ p (G.dist x z)} =
      #{w | H.Adj (φ y) w ∧ p (H.dist (φ x) w)} := by
  refine card_equiv φ.toEquiv (fun z ↦ ?_)
  simp only [mem_filter, mem_univ, true_and, RelIso.coe_fn_toEquiv,
    φ.map_adj_iff, φ.dist_eq]

end Iso

/-- A finite distance-transitive graph `G` is distance-regular: automorphisms preserve the
counts of neighbours lying one step closer to or farther from the first vertex. -/
theorem IsDistanceTransitive.isDistanceRegular {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.IsDistanceTransitive) : G.IsDistanceRegular := by
  refine (isDistanceRegular_def G).mpr ⟨hG.connected, ?_⟩
  intro x y x' y' hxy
  obtain ⟨φ, hx, hy⟩ := hG.exists_iso_of_dist_eq hxy
  have card_eq (p : ℕ → Prop) [DecidablePred p] :
      #{z | G.Adj y z ∧ p (G.dist x z)} = #{z | G.Adj y' z ∧ p (G.dist x' z)} := by
    simpa only [hx, hy] using φ.card_filter_adj_dist_eq x y p
  rw [← hxy]
  exact ⟨card_eq (fun d ↦ d + 1 = G.dist x y), card_eq (fun d ↦ d = G.dist x y + 1)⟩

end SimpleGraph
