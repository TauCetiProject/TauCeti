/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Fine simple graphs

A graph is fine if each edge belongs to only finitely many cycles of each length. We represent
cycles containing an edge by walks beginning with that oriented edge. Fixing the first edge
removes the ambiguity of cyclic permutation and orientation: each unoriented simple cycle
containing the edge has exactly one such representation. In particular, the tail of the cycle
is a walk from the second endpoint back to the first.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012),
  1250016, §2, property (F1) and Definition 2(1).
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph is fine if for each oriented edge and each tail length `n`, there are only
finitely many cycles of length `n + 1` beginning with that edge. -/
def IsFine (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (h : G.Adj u v) (n : ℕ),
    {p : G.Walk v u | p.length = n ∧ (Walk.cons h p).IsCycle}.Finite

/-- Fineness is equivalent to finiteness of the set of cycle tails for each oriented edge
and length. -/
theorem isFine_def : G.IsFine ↔ ∀ ⦃u v : V⦄ (h : G.Adj u v) (n : ℕ),
    {p : G.Walk v u | p.length = n ∧ (Walk.cons h p).IsCycle}.Finite := Iff.rfl

/-- In a fine graph, the set of cycle tails of a given length after an oriented edge is finite. -/
theorem IsFine.finite_cycleTails (hG : G.IsFine) {u v : V} (h : G.Adj u v) (n : ℕ) :
    {p : G.Walk v u | p.length = n ∧ (Walk.cons h p).IsCycle}.Finite := hG h n

/-- Fineness is inherited along any injective graph homomorphism. -/
theorem IsFine.comap (hH : H.IsFine) (f : G →g H) (hf : Function.Injective f) : G.IsFine := by
  intro u v h n
  refine Set.Finite.of_injOn (f := Walk.map f) ?_
    (Walk.map_injective_of_injective hf v u).injOn (hH.finite_cycleTails (f.map_rel h) n)
  intro p hp
  exact ⟨by simpa using hp.1, by simpa using hp.2.map hf⟩

/-- A spanning subgraph of a fine graph is fine. -/
theorem IsFine.anti {G' : SimpleGraph V} (hG : G'.IsFine) (h : G ≤ G') : G.IsFine :=
  hG.comap (.ofLE h) Function.injective_id

/-- Every subgraph of a fine graph is fine. -/
theorem IsFine.subgraph (hG : G.IsFine) (K : G.Subgraph) : K.coe.IsFine :=
  hG.comap _ K.hom_injective

/-- Isomorphic graphs are fine together. -/
theorem Iso.isFine_iff (f : G ≃g H) : G.IsFine ↔ H.IsFine :=
  ⟨fun h ↦ h.comap f.symm f.symm.injective, fun h ↦ h.comap f f.injective⟩

/-- Every acyclic graph is fine, even when its vertices have infinite degree. -/
theorem IsAcyclic.isFine (hG : G.IsAcyclic) : G.IsFine := by
  intro u v h n
  refine Set.finite_empty.subset ?_
  intro p hp
  exact (hG (Walk.cons h p) hp.2).elim

/-- Every locally finite graph is fine. -/
theorem isFine_of_locallyFinite (G : SimpleGraph V) [LocallyFinite G] : G.IsFine := by
  classical
  intro u v h n
  exact (Set.toFinite {p : G.Walk v u | p.length = n}).subset fun _ hp ↦ hp.1

/-- The complete graph on an infinite vertex type is not fine: each edge lies in infinitely
many triangles. -/
theorem not_isFine_top [Infinite V] : ¬ (⊤ : SimpleGraph V).IsFine := by
  classical
  let u : V := Classical.choice inferInstance
  obtain ⟨v, hv⟩ := exists_ne u
  let G : SimpleGraph V := ⊤
  have huv : G.Adj u v := (top_adj u v).mpr hv.symm
  intro hG
  let S : Set V := ({u, v} : Set V)ᶜ
  have hS : S.Infinite := ((Set.finite_singleton v).insert u).infinite_compl
  have hw (w : S) : (w : V) ≠ u ∧ (w : V) ≠ v := by
    have h := w.property
    change (w : V) ∉ ({u, v} : Set V) at h
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact h
  let p (w : S) : G.Walk v u :=
    .cons ((top_adj v (w : V)).mpr (hw w).2.symm)
      (.cons ((top_adj (w : V) u).mpr (hw w).1) .nil)
  have hp (w : S) : (p w).length = 2 ∧ (Walk.cons huv (p w)).IsCycle := by
    refine ⟨rfl, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simp [p]⟩⟩
    simp [p, Walk.isPath_def, hv, (hw w).1, (hw w).2.symm]
  have hinj : Function.Injective p := by
    intro a b hab
    apply Subtype.ext
    simpa [p] using congrArg (fun q : G.Walk v u ↦ q.getVert 1) hab
  let _ : Infinite S := hS.to_subtype
  have hfin := hG.finite_cycleTails huv 2
  exact (Set.infinite_univ : (Set.univ : Set S).Infinite).not_finite
    (Set.Finite.of_injOn (f := p) (fun w _ ↦ hp w) hinj.injOn hfin)

end SimpleGraph
