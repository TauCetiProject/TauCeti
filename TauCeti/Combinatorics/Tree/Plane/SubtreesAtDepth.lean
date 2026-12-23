/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.LocallyFinite
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# Cutting a plane tree at a given depth

Cutting a plane tree `s` at depth `h` separates it into the numbers of children of its vertices of
depth less than `h` and the forest of its subtrees rooted at depth `h`. The numbers of children
depend only on the truncation of `s` at height `h`, and the truncation puts no condition on the
forest except its number of trees. The truncation forgets labels. So the unlabelled plane trees
(`PlaneTree Unit`) with a given truncation `t` of height at most `h` correspond to the unlabelled
plane forests with as many trees as `t` has vertices at depth `h`. This turns a sum over the
unlabelled trees with a given truncation into a sum over forests.

## Main definitions

* `TauCeti.PlaneTree.degreesDepthLT t h`: the numbers of children of the vertices of `t` of depth
  less than `h`, in depth-first order.
* `TauCeti.PlaneTree.subtreesAtDepth t h`: the forest of the subtrees of `t` rooted at its vertices
  of depth `h`, in depth-first order.

## Main statements

* `TauCeti.PlaneTree.length_degreesDepthLT`: `degreesDepthLT t h` has one entry for each vertex of
  the first `h` generations.
* `TauCeti.PlaneTree.mem_degreesDepthLT_iff`: the entries of `degreesDepthLT t h` are the numbers of
  children of the vertices of depth less than `h`.
* `TauCeti.PlaneTree.map_some_subtreesAtDepth`: `subtreesAtDepth t h` lists the fringe subtrees
  `t.fringe? u` at the vertices `u` of depth `h`, in depth-first order and with multiplicity.
* `TauCeti.PlaneTree.mem_subtreesAtDepth_iff`: the subtrees at depth `h` are the fringe subtrees
  `t.fringe? u` at the addresses `u` of length `h`.
* `TauCeti.PlaneTree.degrees_perm_degreesDepthLT_append`: the two parts together have the degrees
  of `t`, up to order.
* `TauCeti.PlaneTree.sum_degreesDepthLT_add_one`: the vertices of depth less than `h` have in total
  one child fewer than there are vertices of depth at most `h`.
* `TauCeti.PlaneTree.bijOn_subtreesAtDepth`: for `t` of height at most `h`, taking the subtrees at
  depth `h` is a bijection from the unlabelled plane trees with truncation `t` at height `h` to the
  unlabelled plane forests of `t.generationSize h` trees.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Lemma 14.9, p. 65, whose proof lists the vertices of a
  subtree containing the root first and the other vertices after them.
-/

public section

namespace TauCeti

variable {α : Type*}

namespace PlaneTree

/-! ### Degrees at depth less than `h` -/

/-- The numbers of children of the vertices of `t` of depth less than `h`, in depth-first order. -/
def degreesDepthLT (t : PlaneTree α) (h : ℕ) : List ℕ :=
  (t.vertices.filter fun u ↦ u.length < h).map t.degreeAt

/-- The defining formula of `TauCeti.PlaneTree.degreesDepthLT`. -/
theorem degreesDepthLT_def (t : PlaneTree α) (h : ℕ) :
    t.degreesDepthLT h = (t.vertices.filter fun u ↦ u.length < h).map t.degreeAt := (rfl)

/-- No vertex has depth less than `0`. -/
@[simp] theorem degreesDepthLT_zero (t : PlaneTree α) : t.degreesDepthLT 0 = [] := by
  simp [degreesDepthLT_def]

/-- There is one entry of `degreesDepthLT` for each vertex of depth less than `h`: its length is the
total size of the first `h` generations. -/
theorem length_degreesDepthLT (t : PlaneTree α) (h : ℕ) :
    (t.degreesDepthLT h).length = ∑ k ∈ Finset.range h, t.generationSize k := by
  rw [degreesDepthLT_def, List.length_map, ← List.countP_eq_length_filter,
    sum_range_generationSize_eq_countP]

/-- The entries of `degreesDepthLT` are the numbers of children of the vertices of depth less than
`h`. -/
theorem mem_degreesDepthLT_iff {t : PlaneTree α} {h k : ℕ} :
    k ∈ t.degreesDepthLT h ↔ ∃ u ∈ t.vertices, u.length < h ∧ t.degreeAt u = k := by
  simp [degreesDepthLT_def, and_assoc]

/-- The vertices of `node a ts` of depth less than `h + 1` are the root and the vertices of depth
less than `h` of its children. -/
@[simp] theorem degreesDepthLT_node_succ (a : α) (ts : PlaneForest α) (h : ℕ) :
    (node a ts).degreesDepthLT (h + 1) =
      ts.length :: ts.flatMap fun t ↦ t.degreesDepthLT h := by
  -- Generalize over the trees `ps` preceding `ts`, which shift the numbering of `ts`.
  suffices H : ∀ ps : PlaneForest α,
      ((PlaneForest.verticesFrom ts (ps.length + 1)).filter fun u ↦ u.length < h + 1).map
        (node a (ps ++ ts)).degreeAt = ts.flatMap fun t ↦ t.degreesDepthLT h by
    simpa [degreesDepthLT_def] using H []
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro ps
    have := ih (ps ++ [t])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at this
    rw [PlaneForest.verticesFrom_cons, List.filter_append, List.map_append, this,
      List.flatMap_cons, degreesDepthLT_def, List.filter_map, List.map_map]
    simp [Function.comp_def]

/-- The only vertex of a leaf is its root, which has no children. -/
@[simp] theorem degreesDepthLT_leaf_succ (a : α) (h : ℕ) :
    (leaf a).degreesDepthLT (h + 1) = [0] := by
  simp [leaf_def]

/-- At a depth larger than the height, `degreesDepthLT` is the whole depth-first word. -/
theorem degreesDepthLT_of_height_lt {t : PlaneTree α} {h : ℕ} (ht : t.height < h) :
    t.degreesDepthLT h = t.degrees := by
  rw [degreesDepthLT_def, degrees_eq_map_degreeAt, List.filter_eq_self.2]
  exact fun u hu ↦ by simpa using (length_le_height hu).trans_lt ht

/-- The numbers of children at depth less than `h` depend only on the truncation at height `h`. -/
@[simp] theorem degreesDepthLT_truncate (s : PlaneTree α) (h : ℕ) :
    (s.toLocallyFinite.truncate h).degreesDepthLT h = s.degreesDepthLT h := by
  induction h generalizing s with
  | zero => simp
  | succ h ih =>
    obtain ⟨a, ts⟩ := s
    simp [LocallyFiniteTree.truncate_toLocallyFinite_node_succ, List.flatMap_map, ih]

/-! ### The subtrees at depth `h` -/

/-- The forest of the subtrees of `t` rooted at its vertices of depth `h`, in depth-first order. -/
def subtreesAtDepth : PlaneTree α → ℕ → PlaneForest α
  | t, 0 => [t]
  | node _ ts, h + 1 => ts.flatMap fun t ↦ t.subtreesAtDepth h

/-- The only subtree at depth `0` is the tree itself. -/
@[simp] theorem subtreesAtDepth_zero (t : PlaneTree α) : t.subtreesAtDepth 0 = [t] := by
  cases t
  rw [subtreesAtDepth]

/-- The subtrees of `node a ts` at depth `h + 1` are those of its children at depth `h`. -/
@[simp] theorem subtreesAtDepth_node_succ (a : α) (ts : PlaneForest α) (h : ℕ) :
    (node a ts).subtreesAtDepth (h + 1) = ts.flatMap fun t ↦ t.subtreesAtDepth h := by
  rw [subtreesAtDepth]

/-- A leaf has no subtrees at positive depth. -/
@[simp] theorem subtreesAtDepth_leaf_succ (a : α) (h : ℕ) :
    (leaf a).subtreesAtDepth (h + 1) = [] := by
  simp [leaf_def]

/-- The entries of `t.subtreesAtDepth h` are the values of `t.fringe?` along the vertices of depth
`h`, in depth-first order. -/
theorem map_some_subtreesAtDepth (t : PlaneTree α) (h : ℕ) :
    (t.subtreesAtDepth h).map some = (t.vertices.filter fun u ↦ u.length = h).map t.fringe? := by
  induction h generalizing t with
  | zero =>
    -- The only address of length `0` is the root.
    obtain ⟨a, ts⟩ := t
    rw [vertices_node, List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
    · simp
    · intro u hu
      obtain ⟨j, t, -, v, -, rfl⟩ := PlaneForest.mem_verticesFrom.1 hu
      simp
  | succ h ih =>
    obtain ⟨a, ts⟩ := t
    -- Generalize over the trees `ps` preceding `ts`, which shift the numbering of `ts`.
    suffices H : ∀ ps : PlaneForest α,
        ((PlaneForest.verticesFrom ts (ps.length + 1)).filter fun u ↦ u.length = h + 1).map
          (node a (ps ++ ts)).fringe? = (ts.flatMap fun t ↦ t.subtreesAtDepth h).map some by
      simpa using (H []).symm
    induction ts with
    | nil => simp
    | cons t ts iht =>
      intro ps
      have := iht (ps ++ [t])
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at this
      rw [PlaneForest.verticesFrom_cons, List.filter_append, List.map_append, this,
        List.flatMap_cons, List.map_append, ih, List.filter_map, List.map_map]
      simp [Function.comp_def]

/-- The subtrees at depth `h` are the fringe subtrees rooted at the addresses of length `h`. -/
theorem mem_subtreesAtDepth_iff {t s : PlaneTree α} {h : ℕ} :
    s ∈ t.subtreesAtDepth h ↔ ∃ u : List ℕ, u.length = h ∧ t.fringe? u = some s := by
  rw [← List.mem_map_of_injective (Option.some_injective _), map_some_subtreesAtDepth]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨u, hu, hs⟩ ↦ ⟨u, hu.2, hs⟩,
    fun ⟨u, hu, hs⟩ ↦ ⟨u, ⟨mem_vertices_of_fringe?_eq_some hs, hu⟩, hs⟩⟩

/-- There is one subtree at depth `h` for each vertex of depth `h`. -/
@[simp] theorem length_subtreesAtDepth (t : PlaneTree α) (h : ℕ) :
    (t.subtreesAtDepth h).length = t.generationSize h := by
  induction h generalizing t with
  | zero => simp
  | succ h ih =>
    obtain ⟨a, ts⟩ := t
    simp [List.length_flatMap, ih]

/-- The degrees of a plane tree are, up to order, those of its vertices of depth less than `h`
followed by those of its subtrees at depth `h`. -/
theorem degrees_perm_degreesDepthLT_append (t : PlaneTree α) (h : ℕ) :
    t.degrees.Perm (t.degreesDepthLT h ++ PlaneForest.degrees (t.subtreesAtDepth h)) := by
  induction h generalizing t with
  | zero => simp
  | succ h ih =>
    obtain ⟨a, ts⟩ := t
    rw [degrees_node, degreesDepthLT_node_succ, subtreesAtDepth_node_succ, List.cons_append,
      PlaneForest.degrees_eq_flatMap, PlaneForest.degrees_eq_flatMap, List.flatMap_assoc]
    refine .cons _ (.trans ?_ (List.flatMap_append_perm _ _ _).symm)
    refine List.Perm.flatMap_left _ fun t _ ↦ ?_
    rw [← PlaneForest.degrees_eq_flatMap]
    exact ih t

/-- The vertices of a plane tree are those of depth less than `h` and those of its subtrees at
depth `h`. -/
theorem length_degreesDepthLT_add_size (t : PlaneTree α) (h : ℕ) :
    (t.degreesDepthLT h).length + PlaneForest.size (t.subtreesAtDepth h) = t.size := by
  simpa using (t.degrees_perm_degreesDepthLT_append h).length_eq.symm

/-- Counting the vertices of depth at most `h` in two ways: they are the root and the children of
the vertices of depth less than `h`, and also the vertices of depth less than `h` and those of
depth `h`. -/
theorem sum_degreesDepthLT_add_one (t : PlaneTree α) (h : ℕ) :
    (t.degreesDepthLT h).sum + 1 = (t.degreesDepthLT h).length + t.generationSize h := by
  have h₁ := (t.degrees_perm_degreesDepthLT_append h).sum_eq
  have h₂ := PlaneForest.sum_degrees_add_length (t.subtreesAtDepth h)
  have h₃ := t.length_degreesDepthLT_add_size h
  have h₄ := t.sum_degrees_add_one
  rw [List.sum_append] at h₁
  rw [length_subtreesAtDepth] at h₂
  omega

/-- An unlabelled plane tree is determined by its truncation at height `h` and its subtrees at depth
`h`. -/
theorem eq_of_truncate_eq_of_subtreesAtDepth_eq {s s' : PlaneTree Unit} {h : ℕ}
    (ht : s.toLocallyFinite.truncate h = s'.toLocallyFinite.truncate h)
    (hf : s.subtreesAtDepth h = s'.subtreesAtDepth h) : s = s' := by
  induction h generalizing s s' with
  | zero => simpa using hf
  | succ h ih =>
    obtain ⟨⟨⟩, ts⟩ := s
    obtain ⟨⟨⟩, ts'⟩ := s'
    simp only [LocallyFiniteTree.truncate_toLocallyFinite_node_succ, node.injEq, true_and] at ht
    simp only [subtreesAtDepth_node_succ] at hf
    congr 1
    induction ts generalizing ts' with
    | nil => simpa using ht.symm
    | cons s ts iht =>
      obtain _ | ⟨s', ts'⟩ := ts'
      · simp at ht
      · simp only [List.map_cons, List.cons.injEq] at ht
        have hlen : (s.subtreesAtDepth h).length = (s'.subtreesAtDepth h).length := by
          have hs := LocallyFiniteTree.generationSize_truncate h s.toLocallyFinite h
          have hs' := LocallyFiniteTree.generationSize_truncate h s'.toLocallyFinite h
          rw [ht.1] at hs
          simpa using hs.symm.trans hs'
        obtain ⟨h₁, h₂⟩ := List.append_inj (by simpa using hf) hlen
        rw [ih ht.1 h₁, iht ts' ht.2 h₂]

/-- For an unlabelled plane tree `t` of height at most `h`, every unlabelled plane forest with as
many trees as `t` has vertices at depth `h` is the forest of subtrees at depth `h` of an unlabelled
plane tree with truncation `t` at height `h`. -/
theorem exists_truncate_eq_and_subtreesAtDepth_eq {t : PlaneTree Unit} {h : ℕ} (ht : t.height ≤ h)
    {f : PlaneForest Unit} (hf : f.length = t.generationSize h) :
    ∃ s : PlaneTree Unit, s.toLocallyFinite.truncate h = t ∧ s.subtreesAtDepth h = f := by
  induction h generalizing t f with
  | zero =>
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 (hf.trans t.generationSize_zero)
    refine ⟨s, ?_, by simp⟩
    rw [← LocallyFiniteTree.truncate_toLocallyFinite ht, LocallyFiniteTree.truncate_zero,
      LocallyFiniteTree.truncate_zero]
  | succ h ih =>
    obtain ⟨⟨⟩, ts⟩ := t
    suffices H : ∃ ss : PlaneForest Unit,
        (ss.map fun s ↦ s.toLocallyFinite.truncate h) = ts ∧
          (ss.flatMap fun s ↦ s.subtreesAtDepth h) = f by
      obtain ⟨ss, h₁, h₂⟩ := H
      exact ⟨node () ss, by rw [LocallyFiniteTree.truncate_toLocallyFinite_node_succ, h₁],
        by rw [subtreesAtDepth_node_succ, h₂]⟩
    rw [generationSize_node_succ] at hf
    rw [height_node] at ht
    induction ts generalizing f with
    | nil => exact ⟨[], by simp, (List.length_eq_zero_iff.1 (by simpa using hf)).symm⟩
    | cons t ts iht =>
      simp only [List.map_cons, List.foldr_cons, max_le_iff, List.sum_cons] at ht hf
      obtain ⟨s, hs, hsf⟩ := ih (t := t) (f := f.take (t.generationSize h)) (by omega)
        (List.length_take_of_le (by omega))
      obtain ⟨ss, hss, hssf⟩ := iht ht.2 (f := f.drop (t.generationSize h))
        (by rw [List.length_drop]; omega)
      exact ⟨s :: ss, by simp [hs, hss], by simp [hsf, hssf]⟩

/-- For an unlabelled plane tree `t` of height at most `h`, taking the subtrees at depth `h` is a
bijection from the unlabelled plane trees whose truncation at height `h` is `t` to the unlabelled
plane forests with as many trees as `t` has vertices at depth `h`. For `t` of height larger than `h`
the first set is empty. -/
theorem bijOn_subtreesAtDepth {t : PlaneTree Unit} {h : ℕ} (ht : t.height ≤ h) :
    Set.BijOn (fun s : PlaneTree Unit ↦ s.subtreesAtDepth h)
      {s | s.toLocallyFinite.truncate h = t} {f | f.length = t.generationSize h} := by
  refine ⟨?_, fun s hs s' hs' ↦ eq_of_truncate_eq_of_subtreesAtDepth_eq (hs.trans hs'.symm),
    fun f hf ↦ exists_truncate_eq_and_subtreesAtDepth_eq ht hf⟩
  rintro s rfl
  simp [LocallyFiniteTree.generationSize_truncate]

end PlaneTree

end TauCeti
