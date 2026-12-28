/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Zigzag.Orientation
import TauCeti.Combinatorics.Quiver.Path.OfFn
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# The cyclic orientation of a cycle graph

On a cycle with at least three vertices, `cyclicOrientation` directs each vertex to its
successor modulo the order of the cycle. Following these arrows from zero gives a path
through every vertex exactly once. The last arrow returns to zero, so the orientation
is not acyclic.
-/

public section

open SimpleGraph

namespace TauCeti.DoubledQuiver.Orientation

/-- The orientation of the cycle on `n + 3` vertices in which each vertex points to its
successor modulo `n + 3`. -/
def cyclicOrientation (n : ℕ) : Orientation (cycleGraph (n + 3)) where
  carrier := {d | d.snd = d.fst + 1}
  symm_mem_iff_notMem d := by
    simp only [Set.mem_ofPred_eq, Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
    constructor
    · intro h h'
      exact add_one_add_one_ne_self (by omega) d.fst (by rw [← h', ← h])
    · exact (eq_add_one_or_eq_add_one_of_cycleGraph_adj d.adj).resolve_left

/-- A dart is chosen exactly when its head is the successor of its tail. -/
@[simp]
theorem mem_cyclicOrientation_iff {n : ℕ} {d : (cycleGraph (n + 3)).Dart} :
    d ∈ cyclicOrientation n ↔ d.snd = d.fst + 1 := Iff.rfl

/-- The arrow from a vertex to its modular successor in the cyclic orientation. -/
private def cyclicArrow {n : ℕ} (i j : Fin (n + 3)) (h : j = i + 1) :
    OrientedQuiver.vertex _ (cyclicOrientation n) i ⟶
      OrientedQuiver.vertex _ (cyclicOrientation n) j :=
  OrientedQuiver.arrow _ _ (by rw [h]; exact cycleGraph_adj_add_one (by omega) i)
    (mem_cyclicOrientation_iff.mpr h)

/-- An arrow in the cyclic orientation goes precisely from a vertex to its successor. -/
@[simp]
theorem nonempty_hom_cyclicOrientation_iff {n : ℕ} {i j : Fin (n + 3)} :
    Nonempty (OrientedQuiver.vertex _ (cyclicOrientation n) i ⟶
      OrientedQuiver.vertex _ (cyclicOrientation n) j) ↔ j = i + 1 := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ⟨cyclicArrow i j h⟩⟩
  exact mem_cyclicOrientation_iff.mp ((OrientedQuiver.homEquiv _ _ i j) e).property

/-- Following successive arrows from zero visits every vertex of the cycle exactly once. -/
theorem exists_path_cyclicOrientation (n : ℕ) :
    ∃ p : Quiver.Path (OrientedQuiver.vertex _ (cyclicOrientation n) 0)
        (OrientedQuiver.vertex _ (cyclicOrientation n) (Fin.last (n + 2))),
      p.vertices = List.ofFn (OrientedQuiver.vertex _ (cyclicOrientation n)) ∧
        p.vertices.Nodup := by
  let v := OrientedQuiver.vertex _ (cyclicOrientation n)
  let e (i : Fin (n + 2)) : v i.castSucc ⟶ v i.succ :=
    cyclicArrow i.castSucc i.succ Fin.coeSucc_eq_succ.symm
  refine ⟨Quiver.Path.ofFn v e, Quiver.Path.vertices_ofFn v e, ?_⟩
  rw [Quiver.Path.vertices_ofFn, List.nodup_ofFn]
  exact Function.LeftInverse.injective (OrientedQuiver.vertexEquiv_symm_vertex _ _)

/-- The cyclic orientation of any cycle of order at least three is not acyclic. -/
theorem not_isAcyclic_cyclicOrientation (n : ℕ) :
    ¬TauCeti.Quiver.IsAcyclic (OrientedQuiver _ (cyclicOrientation n)) := by
  intro h
  obtain ⟨p, _, _⟩ := exists_path_cyclicOrientation n
  exact h.not_length_pos
    (p.cons (cyclicArrow (Fin.last (n + 2)) 0 (Fin.last_add_one _).symm)) (by simp)

end TauCeti.DoubledQuiver.Orientation
