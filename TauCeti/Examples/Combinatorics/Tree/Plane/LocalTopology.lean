/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Combinatorics.Tree.Plane.WeakConvergence

/-!
# Examples: the local topology on plane trees

* Paths: the subtree at the first child of the path with `n + 2` vertices is the path with `n + 1`
  vertices. These subtrees converge to the ray, which is the subtree at the first child of the ray,
  but none of them is equal to it. So `TauCeti.LocallyFiniteTree.child` at `1` is continuous for the
  local topology on its values and not for the discrete one.
* Stars: the root degree tends to infinity, so the stars have no limit, and the space of locally
  finite plane trees is not compact.
* The indicator of a vertex is continuous.
-/

public section

open Filter TauCeti TauCeti.LocallyFiniteTree
open scoped Topology

namespace TauCeti.Examples.LocalConvergence

/-! ### The first child of a path -/

/-- The subtree at the first child of the path with `n + 2` vertices is the path with `n + 1`
vertices. -/
theorem child_one_path_succ (n : ℕ) :
    (path (n + 1)).toLocallyFinite.child 1 = (path n).toLocallyFinite := by
  rw [path_succ]
  simpa using PlaneTree.child_toLocallyFinite_node () (ts := [path n]) (j := 0) (by simp)

/-- The complete `b`-ary tree is its own subtree at every child of the root. -/
theorem child_regular {b j : ℕ} (hj : 1 ≤ j ∧ j ≤ b) : (regular b).child j = regular b := by
  rw [regular_eq, child_prune_const hj]

-- The first children converge, by continuity.
example : Tendsto (fun n ↦ (path n).toLocallyFinite.child 1) atTop (𝓝 ((regular 1).child 1)) :=
  ((continuous_child 1).tendsto _).comp tendsto_path

-- They are never equal to their limit, since they are finite.
example (n : ℕ) : (path (n + 1)).toLocallyFinite.child 1 ≠ (regular 1).child 1 := by
  rw [child_one_path_succ, child_regular ⟨le_rfl, le_rfl⟩]
  intro h
  have := h ▸ (path n).isFinite_toLocallyFinite
  simp [regular_eq] at this

-- So the first child is not locally constant.
example : ¬IsLocallyConstant fun T : LocallyFiniteTree ↦ T.child 1 := by
  simp

/-! ### Stars have no limit -/

-- The root degree of the stars tends to infinity, and a limit would bound it.
example (S : LocallyFiniteTree) :
    ¬Tendsto (fun n ↦ (star n).toLocallyFinite) atTop (𝓝 S) := by
  intro h
  have hdeg := (continuous_rootDegree.tendsto S).comp h
  simp only [Function.comp_def, PlaneTree.rootDegree_toLocallyFinite, star_eq,
    PlaneTree.children_node, List.length_replicate] at hdeg
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ hdeg

example : ¬IsCompact (Set.univ : Set LocallyFiniteTree) := noncompact_univ _

/-! ### The indicator of a vertex -/

example (u : List ℕ) : Continuous fun T : LocallyFiniteTree ↦ decide (T.IsVertex u) := by
  simpa [continuous_bool_rng true, Set.preimage] using u.isClopen_setOf_isVertex

end TauCeti.Examples.LocalConvergence
