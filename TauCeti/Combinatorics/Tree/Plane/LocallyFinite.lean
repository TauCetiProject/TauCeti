/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.LocallyFinite
public import TauCeti.Combinatorics.Tree.Plane.Address
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Finite plane trees as locally finite trees, and truncations

A finite plane tree `t` is a locally finite plane tree through its degree function
`t.degreeAt`, which is canonical. Conversely, a locally finite tree `T` is cut down to a finite
plane tree by keeping its vertices of depth at most `h`: this is the truncation
`T.truncate h`, the restriction `r_h` of Abraham–Delmas. The truncations describe the local
topology of `TauCeti.LocallyFiniteTree` and give the cylinder events of the
Bienaymé–Galton–Watson tree: whether two trees have the same truncation at height `h` depends only
on their degrees at the addresses of length less than `h`.

## Main definitions

* `TauCeti.PlaneTree.toLocallyFinite`: a plane tree, with its labels forgotten, as the locally
  finite tree with degree function `t.degreeAt`.
* `TauCeti.LocallyFiniteTree.truncate h T`: the unlabelled plane tree of the vertices of `T` of
  depth at most `h`.
* `TauCeti.LocallyFiniteTree.toPlaneTree?`: the partial inverse of `toLocallyFinite`, defined on
  the finite trees, and `List.toPlaneForest?`, its version for lists of trees.

## Main statements

* `TauCeti.PlaneTree.toLocallyFinite_injective` and `TauCeti.PlaneTree.range_toLocallyFinite`:
  on unlabelled trees `toLocallyFinite` is injective with range the finite locally finite trees.
  It preserves vertices, degrees, the number of vertices, the generation sizes and the subtrees at
  the vertices (`TauCeti.PlaneTree.foldl_child_toLocallyFinite`).
* `TauCeti.LocallyFiniteTree.truncate_succ_eq_node_iff`: the truncation at height `h + 1` is
  `node () ts` exactly when the root has `ts.length` children whose subtrees have the
  truncations `ts[i]` at height `h`.
* `TauCeti.LocallyFiniteTree.degreeAt_truncate`: the truncation at height `h` has the degrees of
  `T` at the addresses of length less than `h`, and no other children; its vertices are those of
  `T` of depth at most `h` (`TauCeti.LocallyFiniteTree.mem_vertices_truncate`).
* `TauCeti.LocallyFiniteTree.truncate_eq_truncate_iff`: two trees have the same truncation at
  height `h` exactly when they have the same degrees at the addresses of length less than `h`;
  `TauCeti.LocallyFiniteTree.truncate_eq_truncate_of_le` lowers the finite cutoff at which two
  trees have equal truncations;
  `TauCeti.LocallyFiniteTree.truncate_eq_of_val_eq_on_isVertex` shows that agreement at the
  reached vertices suffices. Trees with the same truncations at every height are equal
  (`TauCeti.LocallyFiniteTree.eq_of_forall_truncate_eq`), and
  `TauCeti.LocallyFiniteTree.truncate_eq_iff` describes the trees with a given truncation.
  Pruning a degree function `d` gives truncation `t` at height `h` exactly when `t` has height
  at most `h` and `d` has the degrees of `t` at the vertices of `t` of depth less than `h`
  (`TauCeti.LocallyFiniteTree.truncate_prune_eq_iff`), and the truncation at height
  `t.height + 1` is `t` only for `t` itself
  (`TauCeti.LocallyFiniteTree.truncate_height_add_one_eq_iff`).
* `TauCeti.LocallyFiniteTree.generationSize_succ_prune`: if pruning `d` gives truncation `t` at
  height `n`, generation `n + 1` of the pruned tree has as many vertices as the sum of the values
  of `d` at the vertices of `t` of depth `n`.
* `TauCeti.LocallyFiniteTree.truncate_toLocallyFinite`: truncating a finite plane tree at a
  height at least its own gives it back.
* `TauCeti.LocallyFiniteTree.toPlaneTree?_eq_some_iff` and `List.toPlaneForest?_eq_some_iff`:
  `toPlaneTree?` and `toPlaneForest?` invert `toLocallyFinite`.
* `TauCeti.LocallyFiniteTree.measurable_vertexCount`: the number of vertices, possibly infinite, is
  measurable.
* `TauCeti.LocallyFiniteTree.measurable_map_degrees_toPlaneTree?` and
  `List.measurable_map_degrees_toPlaneForest?_ofFn`: the depth-first word of a tree or of a forest,
  undefined when it is infinite, is measurable.

## References

* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986), §2.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.1, (8), p. 5.
-/

public section

namespace TauCeti

variable {α : Type*}

namespace PlaneTree

/-! ### Plane trees as locally finite trees -/

/-- The degree function of a plane tree is canonical: an address that is not a child of a vertex
has no children. -/
theorem isCanonical_degreeAt (t : PlaneTree α) : IsCanonical t.degreeAt :=
  isCanonical_iff.2 fun _ _ hj ↦
    degreeAt_eq_zero_of_notMem (mt append_singleton_mem_vertices_iff.1 hj)

/-- The addresses of the degree function of a plane tree are its vertices. -/
@[simp] theorem isAddress_degreeAt {t : PlaneTree α} {u : List ℕ} :
    IsAddress t.degreeAt u ↔ u ∈ t.vertices := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u j ih =>
    rw [isAddress_append_singleton, ih, append_singleton_mem_vertices_iff]
    exact ⟨And.right, fun h ↦
      ⟨mem_vertices_of_append_mem (append_singleton_mem_vertices_iff.2 h), h⟩⟩

/-- A finite plane tree, with its labels forgotten, as a locally finite plane tree: its degree
function `t.degreeAt`. -/
def toLocallyFinite (t : PlaneTree α) : LocallyFiniteTree :=
  ⟨t.degreeAt, t.isCanonical_degreeAt⟩

/-- The degree function of `t.toLocallyFinite` is `t.degreeAt`. -/
@[simp] theorem val_toLocallyFinite (t : PlaneTree α) : t.toLocallyFinite.val = t.degreeAt := by
  rw [toLocallyFinite]

/-- `t.toLocallyFinite` is the pruning of the degree function of `t`. -/
theorem prune_degreeAt (t : PlaneTree α) : prune t.degreeAt = t.toLocallyFinite :=
  Subtype.ext (by rw [t.isCanonical_degreeAt.val_prune, val_toLocallyFinite])

/-- The vertices of `t.toLocallyFinite` are the vertices of `t`. -/
@[simp] theorem isVertex_toLocallyFinite {t : PlaneTree α} {u : List ℕ} :
    t.toLocallyFinite.IsVertex u ↔ u ∈ t.vertices := by
  rw [LocallyFiniteTree.isVertex_iff, val_toLocallyFinite, isAddress_degreeAt]

/-- The root of `t.toLocallyFinite` has as many children as the root of `t`. -/
@[simp] theorem rootDegree_toLocallyFinite (t : PlaneTree α) :
    t.toLocallyFinite.rootDegree = t.children.length := by
  rw [LocallyFiniteTree.rootDegree_eq, val_toLocallyFinite, degreeAt_nil]

/-- The subtree of `(node a ts).toLocallyFinite` at the child `[j + 1]` of the root is the
`j`-th tree of `ts`, counting from `0`. -/
theorem child_toLocallyFinite_node (a : α) {ts : PlaneForest α} {j : ℕ} (hj : j < ts.length) :
    (node a ts).toLocallyFinite.child (j + 1) = ts[j].toLocallyFinite := by
  refine Subtype.ext (funext fun u ↦ ?_)
  simp [List.getElem?_eq_getElem hj]

/-- The subtree of `t.toLocallyFinite` at a vertex `u` is the fringe subtree of `t` at `u`. -/
theorem foldl_child_toLocallyFinite {t s : PlaneTree α} {u : List ℕ}
    (h : t.fringe? u = some s) : u.foldl LocallyFiniteTree.child t.toLocallyFinite =
      s.toLocallyFinite := by
  refine Subtype.ext (funext fun v ↦ ?_)
  rw [LocallyFiniteTree.val_foldl_child_apply, val_toLocallyFinite, val_toLocallyFinite]
  rcases hv : s.fringe? v with _ | r
  · rw [degreeAt_eq_zero_of_notMem (fringe?_eq_none_iff.1 hv),
      degreeAt_eq_zero_of_notMem (fringe?_eq_none_iff.1 (by simp [fringe?_append, h, hv]))]
  · have huv : t.fringe? (u ++ v) = some r := by simp [fringe?_append, h, hv]
    rw [degreeAt_eq_of_fringe?_eq_some hv, degreeAt_eq_of_fringe?_eq_some huv]

/-- `t.toLocallyFinite` has `t.size` vertices. -/
@[simp] theorem vertexCount_toLocallyFinite (t : PlaneTree α) :
    t.toLocallyFinite.vertexCount = t.size := by
  simp only [LocallyFiniteTree.vertexCount_eq_encard, isVertex_toLocallyFinite]
  rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup t.nodup_vertices, length_vertices]

/-- `t.toLocallyFinite` is a finite tree. -/
@[simp] theorem isFinite_toLocallyFinite (t : PlaneTree α) : t.toLocallyFinite.IsFinite := by
  rw [← LocallyFiniteTree.vertexCount_ne_top_iff, vertexCount_toLocallyFinite]
  exact ENat.natCast_ne_top _

/-- `t.toLocallyFinite` has the generation sizes of `t`. -/
@[simp] theorem generationSize_toLocallyFinite (t : PlaneTree α) (n : ℕ) :
    t.toLocallyFinite.generationSize n = t.generationSize n := by
  have h : {u : List ℕ | u ∈ t.vertices ∧ u.length = n} =
      ↑(t.vertices.toFinset.filter (·.length = n)) := by
    ext u
    simp
  simp only [LocallyFiniteTree.generationSize_eq_ncard, isVertex_toLocallyFinite]
  rw [h, Set.ncard_coe_finset, t.nodup_vertices.card_eq_countP, generationSize_eq_countP]

/-- On unlabelled trees, `toLocallyFinite` is injective. -/
theorem toLocallyFinite_injective :
    Function.Injective (toLocallyFinite : PlaneTree Unit → LocallyFiniteTree) := by
  intro t s h
  apply degreeAt_injective
  rw [← val_toLocallyFinite, h, val_toLocallyFinite]

/-- Two unlabelled trees define the same locally finite tree exactly when they are equal. -/
@[simp] theorem toLocallyFinite_inj {t s : PlaneTree Unit} :
    t.toLocallyFinite = s.toLocallyFinite ↔ t = s :=
  toLocallyFinite_injective.eq_iff

end PlaneTree

namespace LocallyFiniteTree

/-! ### Truncations -/

/-- The truncation of a locally finite tree at height `h`: the unlabelled plane tree of its
vertices of depth at most `h`. At height `0` it is the one-vertex tree; at height `h + 1` it is
the root with the truncations at height `h` of the subtrees of its `rootDegree` children. -/
def truncate : ℕ → LocallyFiniteTree → PlaneTree Unit
  | 0, _ => .leaf ()
  | h + 1, T => .node () (List.ofFn fun j : Fin T.rootDegree ↦ truncate h (T.child ((j : ℕ) + 1)))

/-- The truncation at height `0` is the one-vertex tree. -/
@[simp] theorem truncate_zero (T : LocallyFiniteTree) : T.truncate 0 = .leaf () := by
  rw [truncate]

/-- The truncation at height `h + 1` is the root with the truncations at height `h` of the
subtrees of its children. -/
theorem truncate_succ (h : ℕ) (T : LocallyFiniteTree) :
    T.truncate (h + 1) =
      .node () (List.ofFn fun j : Fin T.rootDegree ↦ (T.child ((j : ℕ) + 1)).truncate h) := by
  rw [truncate]

/-- The truncation at height `h + 1` is the root with children `ts` exactly when the root has
`ts.length` children and the subtree at its `(i + 1)`-th child has truncation `ts[i]` at
height `h`. -/
theorem truncate_succ_eq_node_iff {h : ℕ} {T : LocallyFiniteTree} {ts : List (PlaneTree Unit)} :
    T.truncate (h + 1) = .node () ts ↔
      T.rootDegree = ts.length ∧
        ∀ (i : ℕ) (hi : i < ts.length), (T.child (i + 1)).truncate h = ts[i] := by
  rw [truncate_succ, PlaneTree.node.injEq, eq_self_iff_true, true_and]
  constructor
  · rintro rfl
    simp
  · rintro ⟨hk, hts⟩
    refine List.ext_getElem (by simp [hk]) fun i _ hi ↦ ?_
    simp [hts i hi]

/-- The truncation at height `h + 1` of a finite plane tree is the root with the truncations at
height `h` of its children. -/
@[simp] theorem truncate_toLocallyFinite_node_succ (a : α) (ts : PlaneForest α) (h : ℕ) :
    (PlaneTree.node a ts).toLocallyFinite.truncate (h + 1) =
      .node () (ts.map fun s ↦ s.toLocallyFinite.truncate h) := by
  refine truncate_succ_eq_node_iff.2 ⟨by simp, fun i hi ↦ ?_⟩
  rw [List.getElem_map, PlaneTree.child_toLocallyFinite_node a (by simpa using hi)]

/-- The truncation at height `1` is the root with `k` leaves as children exactly when the root of
`T` has `k` children. -/
theorem truncate_one_eq_iff {T : LocallyFiniteTree} {k : ℕ} :
    T.truncate 1 = .node () (List.replicate k (.leaf ())) ↔ T.rootDegree = k := by
  simp [truncate_succ_eq_node_iff]

/-- The truncation at height `h` has the degrees of `T` at the addresses of length less than `h`,
and no children elsewhere. -/
@[simp] theorem degreeAt_truncate (h : ℕ) (T : LocallyFiniteTree) (u : List ℕ) :
    (T.truncate h).degreeAt u = if u.length < h then T.val u else 0 := by
  induction h generalizing T u with
  | zero => rcases u with _ | ⟨_ | j, v⟩ <;> simp [PlaneTree.leaf_def]
  | succ h ih =>
    rcases u with _ | ⟨_ | j, v⟩
    · simp [truncate_succ, rootDegree_eq]
    · simp [truncate_succ, val_eq_zero_of_not_isVertex (u := 0 :: v) (by simp)]
    · rw [truncate_succ, PlaneTree.degreeAt_node_succ_cons, List.getElem?_ofFn]
      by_cases hj : j < T.rootDegree
      · simp [hj, ih]
      · have : ¬T.IsVertex ((j + 1) :: v) := fun hv ↦ hj (isVertex_cons.1 hv).2.1
        simp [hj, val_eq_zero_of_not_isVertex this]

/-- The vertices of the truncation at height `h` are the vertices of `T` of depth at most
`h`. -/
@[simp] theorem mem_vertices_truncate {h : ℕ} {T : LocallyFiniteTree} {u : List ℕ} :
    u ∈ (T.truncate h).vertices ↔ T.IsVertex u ∧ u.length ≤ h := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u j _ =>
    rw [PlaneTree.append_singleton_mem_vertices_iff, degreeAt_truncate,
      isVertex_append_singleton, List.length_append, List.length_singleton]
    by_cases hu : u.length < h
    · simp only [hu, ite_true]
      exact ⟨fun hj ↦ ⟨⟨isVertex_of_val_ne_zero (by omega), hj⟩, by omega⟩,
        fun hj ↦ hj.1.2⟩
    · simp only [hu, ite_false]
      omega

/-- The truncation at height `h` has height at most `h`. -/
theorem height_truncate_le (h : ℕ) (T : LocallyFiniteTree) : (T.truncate h).height ≤ h := by
  obtain ⟨u, hu, hlen⟩ := (T.truncate h).exists_mem_vertices_length_eq_height
  exact hlen ▸ (mem_vertices_truncate.1 hu).2

/-- The truncation at height `h` has the generation sizes of `T` up to depth `h`, and no vertices
below. -/
theorem generationSize_truncate (h : ℕ) (T : LocallyFiniteTree) (n : ℕ) :
    (T.truncate h).generationSize n = if n ≤ h then T.generationSize n else 0 := by
  rw [← PlaneTree.generationSize_toLocallyFinite, generationSize_eq_ncard,
    generationSize_eq_ncard]
  simp only [PlaneTree.isVertex_toLocallyFinite, mem_vertices_truncate]
  split_ifs with hn
  · congr 1
    ext u
    simp only [Set.mem_ofPred_eq]
    grind
  · rw [← Set.ncard_empty (List ℕ)]
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    grind

/-- Two trees have the same truncation at height `h` exactly when they have the same degrees at
the addresses of length less than `h`. -/
theorem truncate_eq_truncate_iff {h : ℕ} {T T' : LocallyFiniteTree} :
    T.truncate h = T'.truncate h ↔ ∀ u : List ℕ, u.length < h → T.val u = T'.val u := by
  constructor
  · intro heq u hu
    simpa [hu] using congrArg (PlaneTree.degreeAt · u) heq
  · intro heq
    refine PlaneTree.degreeAt_injective (funext fun u ↦ ?_)
    simp only [degreeAt_truncate]
    split_ifs with hu
    · exact heq u hu
    · rfl

/-- If `T.truncate k = S.truncate k` (`he`) and `h ≤ k` (`hk`), then the truncations of `T` and
`S` also agree at the lower finite cutoff `h`. -/
theorem truncate_eq_truncate_of_le {T S : LocallyFiniteTree} {h k : ℕ}
    (hk : h ≤ k) (he : T.truncate k = S.truncate k) : T.truncate h = S.truncate h := by
  rw [truncate_eq_truncate_iff] at he ⊢
  exact fun u hu ↦ he u (lt_of_lt_of_le hu hk)

/-- If `T` and `S` assign the same degree to every vertex of `S` of depth less than `h`, then
their truncations at height `h` agree. Thus only values at reached addresses of depth below the
cutoff matter; values at unreached addresses are irrelevant. -/
theorem truncate_eq_of_val_eq_on_isVertex {T S : LocallyFiniteTree} {h : ℕ}
    (heq : ∀ u, S.IsVertex u → u.length < h → T.val u = S.val u) :
    T.truncate h = S.truncate h :=
  truncate_eq_truncate_iff.2 fun _ hu ↦ val_eq_of_forall_prefix_val_eq fun v hvu hv ↦
    heq v hv (hvu.length_le.trans_lt hu)

/-- Two locally finite trees with the same truncations at every height are equal. -/
theorem eq_of_forall_truncate_eq {T T' : LocallyFiniteTree}
    (h : ∀ n, T.truncate n = T'.truncate n) : T = T' :=
  Subtype.ext (funext fun u ↦ truncate_eq_truncate_iff.1 (h (u.length + 1)) u (Nat.lt_succ_self _))

/-- Truncating the truncation at height `k` at height `h` gives the truncation at height
`min h k`. -/
@[simp] theorem truncate_toLocallyFinite_truncate (h k : ℕ) (T : LocallyFiniteTree) :
    (T.truncate k).toLocallyFinite.truncate h = T.truncate (min h k) := by
  refine PlaneTree.degreeAt_injective (funext fun u ↦ ?_)
  simp only [degreeAt_truncate, PlaneTree.val_toLocallyFinite, lt_min_iff]
  split_ifs <;> tauto

/-- Truncating a finite plane tree at a height at least its own gives it back. -/
theorem truncate_toLocallyFinite {t : PlaneTree Unit} {h : ℕ} (ht : t.height ≤ h) :
    t.toLocallyFinite.truncate h = t := by
  refine PlaneTree.degreeAt_injective (funext fun u ↦ ?_)
  rw [degreeAt_truncate, PlaneTree.val_toLocallyFinite]
  split_ifs with hu
  · rfl
  · exact (PlaneTree.degreeAt_eq_zero_of_height_le_length (by omega)).symm

/-- A tree has truncation `t` at height `h` exactly when `t` has height at most `h` and the degrees
of `T` and `t` agree at the addresses of length less than `h`. -/
theorem truncate_eq_iff {h : ℕ} {T : LocallyFiniteTree} {t : PlaneTree Unit} :
    T.truncate h = t ↔ t.height ≤ h ∧ ∀ u : List ℕ, u.length < h → T.val u = t.degreeAt u := by
  constructor
  · rintro rfl
    exact ⟨height_truncate_le h T, fun u hu ↦ by simp [hu]⟩
  · rintro ⟨ht, hu⟩
    rw [← truncate_toLocallyFinite ht, truncate_eq_truncate_iff]
    simpa using hu

/-- Pruning `d` gives a tree with truncation `t` at height `h` exactly when `t` has height at most
`h` and `d` gives the degrees of `t` at the vertices of `t` of depth less than `h`. The values of
`d` at all other addresses are irrelevant, so the event is a cylinder over finitely many
coordinates of `d`. -/
theorem truncate_prune_eq_iff {d : List ℕ → ℕ} {h : ℕ} {t : PlaneTree Unit} :
    (prune d).truncate h = t ↔
      t.height ≤ h ∧ ∀ u ∈ t.vertices, u.length < h → d u = t.degreeAt u := by
  constructor
  · rintro rfl
    refine ⟨height_truncate_le h _, fun u hu hlen ↦ ?_⟩
    simp [hlen, isVertex_prune.1 (mem_vertices_truncate.1 hu).1]
  · rintro ⟨ht, hd⟩
    have hadd : ∀ u ∈ t.vertices, u.length ≤ h → IsAddress d u := by
      intro u
      induction u using List.reverseRecOn with
      | nil => simp
      | append_singleton v j ih =>
        intro hu hlen
        rw [List.length_append, List.length_singleton] at hlen
        have hv : v ∈ t.vertices := PlaneTree.mem_vertices_of_append_mem hu
        rw [PlaneTree.append_singleton_mem_vertices_iff] at hu
        rw [isAddress_append_singleton, hd v hv (by omega)]
        exact ⟨ih hv (by omega), hu⟩
    rw [← truncate_toLocallyFinite ht]
    refine truncate_eq_of_val_eq_on_isVertex fun u hu hlen ↦ ?_
    rw [PlaneTree.isVertex_toLocallyFinite] at hu
    simp [hadd u hu hlen.le, hd u hu hlen]

/-- If the pruning of `d` has truncation `t` at height `n`, the size of its generation `n + 1` is
the sum of the values of `d` at the vertices of `t` of depth `n`. -/
theorem generationSize_succ_prune {d : List ℕ → ℕ} {n : ℕ} {t : PlaneTree Unit}
    (hd : (prune d).truncate n = t) :
    (prune d).generationSize (n + 1) =
      ∑ u ∈ t.vertices.toFinset.filter (·.length = n), d u := by
  have hset : ((prune d).finite_setOf_isVertex_length n).toFinset =
      t.vertices.toFinset.filter (·.length = n) := by
    ext u
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter,
      List.mem_toFinset, ← hd, mem_vertices_truncate]
    grind
  rw [generationSize_succ_eq_sum_val, ← hset]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Set.Finite.mem_toFinset] at hu
  rw [val_prune_apply, ite_eq_left (isVertex_prune.1 hu.1)]

/-- If generation `n` of `T` is empty, the truncation at height `n` is `T` itself, as a finite
plane tree. -/
theorem toLocallyFinite_truncate_of_generationSize_eq_zero {T : LocallyFiniteTree} {n : ℕ}
    (hn : T.generationSize n = 0) : (T.truncate n).toLocallyFinite = T := by
  refine Subtype.ext (funext fun u ↦ ?_)
  rw [PlaneTree.val_toLocallyFinite, degreeAt_truncate]
  split_ifs with hu
  · rfl
  · refine (val_eq_zero_of_not_isVertex fun hv ↦ ?_).symm
    exact generationSize_eq_zero_iff.1 (generationSize_eq_zero_of_le (not_lt.1 hu) hn) u hv rfl

/-- A tree has truncation `t` at the height `t.height + 1` exactly when it is `t`: the degrees at
depth `t.height` are then those of `t`, all zero, so no vertex lies deeper. The height `t.height`
itself does not suffice, since it leaves the degrees at depth `t.height` free. -/
@[simp]
theorem truncate_height_add_one_eq_iff {T : LocallyFiniteTree} {t : PlaneTree Unit} :
    T.truncate (t.height + 1) = t ↔ T = t.toLocallyFinite := by
  constructor
  · intro ht
    have hgen : T.generationSize (t.height + 1) = 0 := by
      have h := generationSize_truncate (t.height + 1) T (t.height + 1)
      simp only [le_refl, ite_true, ht,
        PlaneTree.generationSize_eq_zero_of_height_lt (Nat.lt_succ_self _)] at h
      omega
    rw [← toLocallyFinite_truncate_of_generationSize_eq_zero hgen, ht]
  · rintro rfl
    exact truncate_toLocallyFinite (Nat.le_succ _)

end LocallyFiniteTree

/-- The locally finite trees that come from finite plane trees are exactly the finite ones. -/
theorem PlaneTree.range_toLocallyFinite :
    Set.range (toLocallyFinite : PlaneTree Unit → LocallyFiniteTree) = {T | T.IsFinite} := by
  ext T
  refine ⟨?_, fun hT ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    exact t.isFinite_toLocallyFinite
  · obtain ⟨n, hn⟩ := LocallyFiniteTree.isFinite_iff_exists_generationSize_eq_zero.1 hT
    exact ⟨T.truncate n, LocallyFiniteTree.toLocallyFinite_truncate_of_generationSize_eq_zero hn⟩

namespace LocallyFiniteTree

/-- The number of vertices, with value `⊤` at the infinite trees, is a measurable function of the
tree. -/
@[fun_prop]
theorem measurable_vertexCount : Measurable vertexCount := by
  -- The value is `⊤` except at the finite trees, and there are countably many of them.
  refine measurable_const.measurable_of_countable_ne (f := fun _ ↦ ⊤) ?_
  simp only [ne_comm (a := (⊤ : ℕ∞)), vertexCount_ne_top_iff]
  rw [← PlaneTree.range_toLocallyFinite]
  exact Set.countable_range _

/-! ### The partial inverse of `toLocallyFinite` -/

/-- The finite plane tree of a locally finite tree, when the tree is finite, and `none` for an
infinite tree: the partial inverse `Function.partialInv` of the injective map
`PlaneTree.toLocallyFinite`. -/
noncomputable def toPlaneTree? : LocallyFiniteTree → Option (PlaneTree Unit) :=
  Function.partialInv PlaneTree.toLocallyFinite

/-- `toPlaneTree?` inverts `toLocallyFinite`: it returns `t` exactly on `t.toLocallyFinite`. -/
theorem toPlaneTree?_eq_some_iff {T : LocallyFiniteTree} {t : PlaneTree Unit} :
    T.toPlaneTree? = some t ↔ t.toLocallyFinite = T :=
  PlaneTree.toLocallyFinite_injective.isPartialInv t T

/-- `toPlaneTree?` is `none` exactly on the infinite trees. -/
theorem toPlaneTree?_eq_none_iff {T : LocallyFiniteTree} :
    T.toPlaneTree? = none ↔ ¬T.IsFinite := by
  rw [← not_iff_not, ← ne_eq, Option.ne_none_iff_exists', not_not]
  simp only [toPlaneTree?_eq_some_iff]
  rw [← Set.mem_range, PlaneTree.range_toLocallyFinite, Set.mem_ofPred_eq]

/-- Recovering a finite plane tree from the locally finite tree it defines. -/
@[simp] theorem toPlaneTree?_toLocallyFinite (t : PlaneTree Unit) :
    t.toLocallyFinite.toPlaneTree? = some t :=
  Function.partialInv_left PlaneTree.toLocallyFinite_injective t

/-- `toPlaneTree?` is measurable, for any σ-algebra on the optional finite plane trees. -/
@[fun_prop] theorem measurable_toPlaneTree? {_ : MeasurableSpace (Option (PlaneTree Unit))} :
    Measurable toPlaneTree? :=
  Option.measurable_of_measurableSet_eq_some fun t ↦ by
    simp only [toPlaneTree?_eq_some_iff, Set.ofPred_eq_eq_singleton']
    exact measurableSet_singleton _

/-- The depth-first word of a locally finite tree, `none` for an infinite tree, is measurable, for
any σ-algebra on the optional words. -/
theorem measurable_map_degrees_toPlaneTree? {_ : MeasurableSpace (Option (List ℕ))} :
    Measurable fun T : LocallyFiniteTree ↦ T.toPlaneTree?.map PlaneTree.degrees := by
  let : MeasurableSpace (Option (PlaneTree Unit)) := ⊤
  exact (measurable_from_top (f := Option.map PlaneTree.degrees)).comp measurable_toPlaneTree?

end LocallyFiniteTree

/-! ### Finite forests of locally finite trees -/

open LocallyFiniteTree

/-- The finite plane forest of a list of locally finite trees, when all of them are finite, and
`none` when one of them is infinite. -/
noncomputable def _root_.List.toPlaneForest? (L : List LocallyFiniteTree) :
    Option (PlaneForest Unit) :=
  L.mapM toPlaneTree?

/-- Unfolding `List.toPlaneForest?`. -/
theorem _root_.List.toPlaneForest?_def (L : List LocallyFiniteTree) :
    L.toPlaneForest? = L.mapM toPlaneTree? := (rfl)

/-- `toPlaneForest?` inverts `toLocallyFinite` tree by tree. -/
theorem _root_.List.toPlaneForest?_eq_some_iff {L : List LocallyFiniteTree}
    {f : PlaneForest Unit} :
    L.toPlaneForest? = some f ↔ f.map PlaneTree.toLocallyFinite = L := by
  rw [List.toPlaneForest?, List.mapM_eq_some_iff_forall₂, ← List.forall₂_eq_eq_eq,
    List.forall₂_map_left_iff]
  simp only [toPlaneTree?_eq_some_iff]
  exact ⟨List.Forall₂.flip, List.Forall₂.flip⟩

/-- `toPlaneForest?` is `none` exactly when one of the trees is infinite. -/
@[simp] theorem _root_.List.toPlaneForest?_eq_none_iff {L : List LocallyFiniteTree} :
    L.toPlaneForest? = none ↔ ∃ T ∈ L, ¬T.IsFinite := by
  simp [List.toPlaneForest?, toPlaneTree?_eq_none_iff]

/-- The empty list gives the empty forest. -/
@[simp] theorem _root_.List.toPlaneForest?_nil :
    ([] : List LocallyFiniteTree).toPlaneForest? = some [] :=
  List.toPlaneForest?_eq_some_iff.2 rfl

/-- The forest of a nonempty list is the tree of its head followed by the forest of its tail. -/
@[simp] theorem _root_.List.toPlaneForest?_cons (T : LocallyFiniteTree)
    (L : List LocallyFiniteTree) :
    (T :: L).toPlaneForest? = T.toPlaneTree?.bind fun t ↦ L.toPlaneForest?.map (t :: ·) := by
  simp [List.toPlaneForest?, Option.map_eq_bind]

/-- The forest of a concatenation is the concatenation of the forests. -/
@[simp] theorem _root_.List.toPlaneForest?_append (L L' : List LocallyFiniteTree) :
    (L ++ L').toPlaneForest? = L.toPlaneForest?.bind fun f ↦ L'.toPlaneForest?.map (f ++ ·) := by
  simp [List.toPlaneForest?, Option.map_eq_bind]

/-- Recovering a finite plane forest from the locally finite trees it defines. -/
@[simp] theorem _root_.List.toPlaneForest?_map_toLocallyFinite (f : PlaneForest Unit) :
    (f.map PlaneTree.toLocallyFinite).toPlaneForest? = some f :=
  List.toPlaneForest?_eq_some_iff.2 rfl

-- High priority, so that `simp` uses this form rather than `List.toPlaneForest?_cons` for `[T]`.
/-- A list of one tree gives the forest of this tree. -/
@[simp high] theorem _root_.List.toPlaneForest?_singleton (T : LocallyFiniteTree) :
    [T].toPlaneForest? = T.toPlaneTree?.map ([·]) := by
  simp [Option.map_eq_bind]

/-- The trees of a list have `n` vertices in total, with `n` finite, exactly when they form a finite
plane forest with `n` vertices. -/
theorem _root_.List.sum_map_vertexCount_eq_natCast_iff {L : List LocallyFiniteTree} {n : ℕ} :
    (L.map vertexCount).sum = n ↔ ∃ f, L.toPlaneForest? = some f ∧ f.size = n := by
  have hsize (f : PlaneForest Unit) :
      ((f.map PlaneTree.toLocallyFinite).map vertexCount).sum = f.size := by
    rw [PlaneForest.size_def, Nat.cast_list_sum]
    simp [Function.comp_def]
  constructor
  · intro h
    have hne : L.toPlaneForest? ≠ none := by
      rw [ne_eq, List.toPlaneForest?_eq_none_iff]
      rintro ⟨T, hT, hinf⟩
      rw [← vertexCount_ne_top_iff, not_not] at hinf
      have hle := List.single_le_sum (l := L.map vertexCount) (by simp) _ (List.mem_map_of_mem hT)
      rw [h, hinf, top_le_iff] at hle
      exact ENat.natCast_ne_top n hle
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hne
    refine ⟨f, hf, ?_⟩
    rw [← List.toPlaneForest?_eq_some_iff.1 hf, hsize] at h
    exact_mod_cast h
  · rintro ⟨f, hf, rfl⟩
    rw [← List.toPlaneForest?_eq_some_iff.1 hf, hsize]

/-- The trees of a finite family have `n` vertices in total, with `n` finite, exactly when they form
a finite plane forest with `n` vertices. -/
theorem sum_vertexCount_eq_natCast_iff {r n : ℕ} {F : Fin r → LocallyFiniteTree} :
    ∑ i, (F i).vertexCount = n ↔ ∃ f, (List.ofFn F).toPlaneForest? = some f ∧ f.size = n := by
  simp [← List.sum_map_vertexCount_eq_natCast_iff, List.map_ofFn, List.sum_ofFn]

/-- The depth-first word of a list of locally finite trees is a forest code for their number. -/
theorem _root_.List.isForestCode_of_map_degrees_toPlaneForest?_eq {L : List LocallyFiniteTree}
    {w : List ℕ} (h : L.toPlaneForest?.map PlaneForest.degrees = some w) :
    w.IsForestCode L.length := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [← List.toPlaneForest?_eq_some_iff.1 hf, List.length_map]
  exact f.isForestCode_degrees

/-- The forests with the depth-first word of a finite forest `f` consist of `f` alone. -/
theorem PlaneForest.setOf_map_degrees_toPlaneForest?_eq (f : PlaneForest Unit) :
    {F : Fin f.length → LocallyFiniteTree |
      (List.ofFn F).toPlaneForest?.map PlaneForest.degrees = some f.degrees} =
      {fun i ↦ f[i].toLocallyFinite} := by
  ext F
  simp only [Set.mem_ofPred_eq, Option.map_eq_some_iff, PlaneForest.degrees_injective.eq_iff,
    exists_eq_right, List.toPlaneForest?_eq_some_iff, Set.mem_singleton_iff]
  rw [← List.ofFn_getElem_eq_map, List.ofFn_inj, eq_comm]
  simp only [Fin.getElem_fin]

/-- The finite plane forest of `r` locally finite trees is a measurable function of the trees, for
any σ-algebra on the optional finite plane forests. -/
theorem _root_.List.measurable_toPlaneForest?_ofFn
    {_ : MeasurableSpace (Option (PlaneForest Unit))} (r : ℕ) :
    Measurable fun F : Fin r → LocallyFiniteTree ↦ (List.ofFn F).toPlaneForest? := by
  refine Option.measurable_of_measurableSet_eq_some fun f ↦ Set.Subsingleton.measurableSet ?_
  intro F hF G hG
  exact List.ofFn_injective
    ((List.toPlaneForest?_eq_some_iff.1 hF).symm.trans (List.toPlaneForest?_eq_some_iff.1 hG))

/-- The depth-first word of `r` locally finite trees, `none` when one of them is infinite, is a
measurable function of the trees, for any σ-algebra on the optional words. -/
theorem _root_.List.measurable_map_degrees_toPlaneForest?_ofFn
    {_ : MeasurableSpace (Option (List ℕ))} (r : ℕ) :
    Measurable fun F : Fin r → LocallyFiniteTree ↦
      (List.ofFn F).toPlaneForest?.map PlaneForest.degrees := by
  let : MeasurableSpace (Option (PlaneForest Unit)) := ⊤
  exact (measurable_from_top (f := Option.map PlaneForest.degrees)).comp
    (List.measurable_toPlaneForest?_ofFn r)

/-! ### Checks -/

section Checks

open PlaneTree LocallyFiniteTree

/-- The truncation at height `1` of the tree `node [node [leaf], leaf]` keeps its children
`[1]` and `[2]` and drops the vertex `[1, 1]` at depth `2`, which the truncation at height `2`
keeps. -/
example :
    [1] ∈ ((node () [node () [node () []], node () []]).toLocallyFinite.truncate 1).vertices ∧
    [2] ∈ ((node () [node () [node () []], node () []]).toLocallyFinite.truncate 1).vertices ∧
    [1, 1] ∉ ((node () [node () [node () []], node () []]).toLocallyFinite.truncate 1).vertices ∧
    [1, 1] ∈
      ((node () [node () [node () []], node () []]).toLocallyFinite.truncate 2).vertices := by
  simp

end Checks

end TauCeti
