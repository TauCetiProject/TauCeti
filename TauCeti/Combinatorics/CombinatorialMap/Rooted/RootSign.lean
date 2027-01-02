/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Combinatorics.CombinatorialMap.Rooted.Basic
import TauCeti.Combinatorics.CombinatorialMap.Distance

/-!
# The root sign of a pointed rooted map

In a connected bipartite map with a marked vertex, the two ends of an edge lie at distances from the
marked vertex that differ by `1`. So the root dart points either away from the marked vertex or
towards it. The *root sign* records which. In the bijections between pointed rooted maps and
labelled trees, it is the sign that accompanies the tree.

## Main definitions

* `TauCeti.CombinatorialMap.PointedRootedClass.rootSign`: the root sign, `true` when the root dart
  ends one step farther from the marked vertex than it starts.

## Main statements

* `TauCeti.CombinatorialMap.PointedRootedClass.rootSign_mk_eq_false_iff`: in a bipartite map whose
  root vertex is joined by a path to the marked vertex, the sign is `false` iff the root dart ends
  one step closer to the marked vertex than it starts.

## References

* J.-F. Marckert, G. Miermont, *Invariance principles for random bipartite planar maps*, Ann.
  Probab. 35 (2007), 1642–1705, p. 4 of arXiv:math/0504110v3 (distances to the marked vertex across
  an edge of a bipartite map).
-/

open Equiv

public section

namespace TauCeti

namespace CombinatorialMap

namespace PointedRootedClass

variable {D : Type*} {P : CombinatorialMap D → Prop} {r : D}

/-- The **root sign** of a pointed rooted class: `true` when the root dart `r` ends one step farther
from the marked vertex than it starts, `false` otherwise. In a connected bipartite map, `false`
means that the root dart ends one step closer to the marked vertex
(`TauCeti.CombinatorialMap.PointedRootedClass.rootSign_mk_eq_false_iff`). -/
noncomputable def rootSign : PointedRootedClass P r → Bool :=
  lift (fun M p ↦ decide (M.val.graph.dist (M.val.vertexOf (M.val.α r)) (M.val.vertexOf p) =
    M.val.graph.dist (M.val.vertexOf r) (M.val.vertexOf p) + 1))
    fun ⟨M, _⟩ ⟨_, _⟩ p p' τ hr hτ hp ↦ by
      subst hτ
      have hr' : τ.symm r = r := τ.symm_apply_eq.2 hr.symm
      simp only [← hp]
      simp [hr']

/-- The root sign of the class of a map rooted at `r` and pointed at the vertex of `p` is `true` iff
the end of `r` is one step farther from this vertex than its start. -/
@[simp]
theorem rootSign_mk (M : {M // P M}) (p : D) :
    (mk r M p).rootSign = decide
      (M.val.graph.dist (M.val.vertexOf (M.val.α r)) (M.val.vertexOf p) =
        M.val.graph.dist (M.val.vertexOf r) (M.val.vertexOf p) + 1) := by
  rw [rootSign, lift_mk]

/-- In a bipartite map, if the root vertex is joined by a path to the marked vertex, then the root
sign is `false` iff the root dart ends one step closer to the marked vertex than it starts. -/
theorem rootSign_mk_eq_false_iff {M : {M // P M}} (hM : M.val.IsBipartite) {p : D}
    (hr : M.val.graph.Reachable (M.val.vertexOf r) (M.val.vertexOf p)) :
    (mk r M p).rootSign = false ↔
      M.val.graph.dist (M.val.vertexOf r) (M.val.vertexOf p) =
        M.val.graph.dist (M.val.vertexOf (M.val.α r)) (M.val.vertexOf p) + 1 := by
  rw [rootSign_mk, decide_eq_false_iff_not]
  have := hM.dist_graph_vertexOf_α_eq_add_one_or hr
  omega

/-- Transport along a bijection of the darts preserves the root sign. -/
@[simp]
theorem rootSign_transportEquiv {D' : Type*} {P' : CombinatorialMap D' → Prop} (e : D ≃ D')
    (h : ∀ M, P M ↔ P' (M.transport e)) (c : PointedRootedClass P r) :
    (transportEquiv e h r c).rootSign = c.rootSign := by
  obtain ⟨M, p, rfl⟩ := c.exists_mk_eq
  simp

end PointedRootedClass

end CombinatorialMap

end TauCeti
