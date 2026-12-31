/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.NoncrossingPartition.Basic
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Order.Partition.Fibre
public import TauCeti.Order.Partition.Pairing
import TauCeti.Combinatorics.NoncrossingPartition.Catalan
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Data.List.Lex

/-!
# Plane trees and noncrossing partitions

Number the vertices of a plane tree `t` with `n + 1` vertices, that is with `n` edges, by
`0, 1, …, n` in depth-first order, so that the root is the vertex `0`, and label the position
`i < n` by the vertex `i + 1`. Grouping the positions by the parent of the vertex they label gives
a partition `t.childPartition n` of `Fin n`: its parts are the sets of children of the vertices
that have children. This partition is noncrossing, and it determines the tree, so that it defines
a bijection from the plane trees with `n` edges onto `NC(n)`.

Vertices are Ulam–Harris addresses (`TauCeti.PlaneTree.vertices`), listed in depth-first order,
which is the lexicographic order. Noncrossingness is a statement about this order: a vertex that
lies after a child `u ++ [i]` of `u` and before a later child `u ++ [k]` descends from a child
`u ++ [m]` with `m < k`, and so does every child of its parent unless that parent is `u`. The tree
is recovered from its partition through its depth-first word of numbers of children
(`TauCeti.PlaneTree.degrees`): the vertex `k < n` has a child exactly when the position `k` is the
first one of its part, and then it has as many children as this part has elements. Since there
are `catalan n` plane trees with `n` edges and as many noncrossing partitions of `Fin n`, the
injective map is a bijection.

Under this bijection the number of parts is the number of vertices with at least one child, and
the noncrossing pairings correspond to the trees in which every vertex has zero or two children.
Labelling the vertices breadth-first instead would not give an injective map: for `n = 3` it sends
the two trees whose root has two children, one of which has a child, to the same partition.

## Main definitions

* `TauCeti.PlaneTree.childPartition t n`: the partition of `Fin n` into the sets of positions of
  the children of the vertices of `t`.
* `TauCeti.PlaneTree.equivNoncrossingPartition n`: the bijection from the plane trees with `n`
  edges onto the noncrossing partitions of `Fin n`.

## Main results

* `TauCeti.PlaneTree.isNoncrossing_childPartition`: the partition of a tree with `n + 1` vertices
  is noncrossing.
* `TauCeti.PlaneTree.mem_parts_childPartition_iff`, `TauCeti.PlaneTree.card_part_childPartition`:
  its parts are the sets of children of the vertices with a child, and each has as many elements
  as the corresponding vertex has children.
* `TauCeti.PlaneTree.eq_of_childPartition_eq`: an unlabelled plane tree is determined by its
  partition.
* `TauCeti.PlaneTree.card_parts_childPartition`: the number of parts is the number of vertices
  with at least one child.
* `TauCeti.PlaneTree.isPairing_childPartition_iff`: the partition is a pairing exactly when every
  vertex has zero or two children.

## References

* N. Dershowitz, S. Zaks, *Ordered trees and non-crossing partitions*, Discrete Math. 62 (1986),
  215–218.
* I. Kortchemski, C. Marzouk, *Simply generated non-crossing partitions*, Combin. Probab. Comput.
  26 (2017), 560–592, §2.1 and Proposition 4.
-/

public section

open Finset

namespace TauCeti.PlaneTree

variable {α : Type*}

/-- The partition of the positions `0, …, n - 1` grouping them by the parent of the vertex that
they label, where the position `i` labels the vertex `i + 1` of `t` in depth-first order and the
root is the vertex `0`. When `t` has `n + 1` vertices, its parts are the sets of children of the
vertices of `t` that have children (`TauCeti.PlaneTree.mem_parts_childPartition_iff`). -/
def childPartition (t : PlaneTree α) (n : ℕ) : Finpartition (univ : Finset (Fin n)) :=
  fibrePartition fun i : Fin n => (t.vertices.getD (i + 1) []).dropLast

/-- The part of the position `i` consists of the positions labelling vertices with the same
parent as the vertex labelled by `i`. -/
@[simp]
theorem part_childPartition (t : PlaneTree α) (n : ℕ) (i : Fin n) :
    (t.childPartition n).part i =
      ({j | (t.vertices.getD (j + 1) []).dropLast = (t.vertices.getD (i + 1) []).dropLast} :
        Finset (Fin n)) :=
  part_fibrePartition _ i

/-- Two positions lie in the same part exactly when the vertices that they label have the same
parent. -/
theorem part_childPartition_eq_part_iff {t : PlaneTree α} {n : ℕ} {i j : Fin n} :
    (t.childPartition n).part i = (t.childPartition n).part j ↔
      (t.vertices.getD (i + 1) []).dropLast = (t.vertices.getD (j + 1) []).dropLast := by
  rw [← (t.childPartition n).mem_part_iff_part_eq_part (mem_univ i) (mem_univ j),
    part_childPartition, mem_filter_univ, eq_comm]

section Size

variable {t : PlaneTree α} {n : ℕ}

/-! ### Vertices in depth-first order -/

private theorem getD_vertices_eq_getElem (ht : t.size = n + 1) {k : ℕ} (hk : k ≤ n) :
    t.vertices.getD k [] = t.vertices[k]'(by rw [length_vertices, ht]; omega) :=
  List.getD_eq_getElem _ _ _

private theorem getD_vertices_mem (ht : t.size = n + 1) {k : ℕ} (hk : k ≤ n) :
    t.vertices.getD k [] ∈ t.vertices := by
  rw [getD_vertices_eq_getElem ht hk]
  exact List.getElem_mem _

private theorem getD_vertices_lt_getD_vertices (ht : t.size = n + 1) {k l : ℕ} (hkl : k < l)
    (hl : l ≤ n) : t.vertices.getD k [] < t.vertices.getD l [] := by
  rw [getD_vertices_eq_getElem ht (by omega), getD_vertices_eq_getElem ht hl]
  exact List.pairwise_iff_getElem.1 t.pairwise_lt_vertices k l _ _ hkl

private theorem getD_vertices_lt_iff (ht : t.size = n + 1) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    t.vertices.getD k [] < t.vertices.getD l [] ↔ k < l := by
  refine ⟨fun h => ?_, fun h => getD_vertices_lt_getD_vertices ht h hl⟩
  by_contra hkl
  rcases (not_lt.1 hkl).lt_or_eq with hlk | rfl
  · exact lt_asymm h (getD_vertices_lt_getD_vertices ht hlk hk)
  · exact lt_irrefl _ h

private theorem getD_vertices_le_iff (ht : t.size = n + 1) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    t.vertices.getD k [] ≤ t.vertices.getD l [] ↔ k ≤ l := by
  rw [← not_lt, getD_vertices_lt_iff ht hl hk, not_lt]

private theorem getD_vertices_inj (ht : t.size = n + 1) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    t.vertices.getD k [] = t.vertices.getD l [] ↔ k = l := by
  rw [le_antisymm_iff, getD_vertices_le_iff ht hk hl, getD_vertices_le_iff ht hl hk,
    le_antisymm_iff]

private theorem getD_vertices_zero (t : PlaneTree α) : t.vertices.getD 0 [] = [] := by
  cases t
  simp

private theorem exists_getD_vertices_eq (ht : t.size = n + 1) {u : List ℕ}
    (hu : u ∈ t.vertices) : ∃ k ≤ n, t.vertices.getD k [] = u := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
  have hk' : k ≤ n := by rw [length_vertices, ht] at hk; omega
  exact ⟨k, hk', getD_vertices_eq_getElem ht hk'⟩

/-- Every vertex other than the root is labelled by a position. -/
private theorem exists_getD_vertices_succ_eq (ht : t.size = n + 1) {u : List ℕ}
    (hu : u ∈ t.vertices) (hne : u ≠ []) : ∃ i : Fin n, t.vertices.getD (i + 1) [] = u := by
  obtain ⟨k, hk, rfl⟩ := exists_getD_vertices_eq ht hu
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 :=
    Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h => hne (by rw [h, getD_vertices_zero]))
  exact ⟨⟨i, by omega⟩, rfl⟩

/-- No vertex lies strictly between a vertex `u` and its first child `u ++ [1]`. -/
private theorem append_one_le_of_lt {u x : List ℕ} (hx : x ∈ t.vertices) (h : u < x) :
    u ++ [1] ≤ x := by
  by_contra hlt
  obtain ⟨m, hm, z, rfl⟩ := List.lt_and_lt_append_singleton_iff.1 ⟨h, not_le.1 hlt⟩
  obtain rfl : m = 0 := by omega
  simpa using append_singleton_mem_vertices_iff.1 (mem_vertices_of_append_mem hx)

/-- The first child of the vertex `k` is the vertex `k + 1`. -/
private theorem getD_vertices_add_one_eq (ht : t.size = n + 1) {k : ℕ} (hk : k ≤ n)
    (h : t.vertices.getD k [] ++ [1] ∈ t.vertices) :
    k < n ∧ t.vertices.getD (k + 1) [] = t.vertices.getD k [] ++ [1] := by
  obtain ⟨l, hl, hle⟩ := exists_getD_vertices_eq ht h
  have hkl : k < l := (getD_vertices_lt_iff ht hk hl).1
    (hle ▸ List.lt_append_of_ne_nil _ (List.cons_ne_nil 1 []))
  have h₁ := append_one_le_of_lt (getD_vertices_mem ht (k := k + 1) (by omega))
    ((getD_vertices_lt_iff ht hk (by omega)).2 (Nat.lt_add_one k))
  have h₂ := (getD_vertices_le_iff ht (k := k + 1) (by omega) hl).2 hkl
  exact ⟨by omega, le_antisymm (hle ▸ h₂) h₁⟩

/-- The vertex labelled by a position is a child `p ++ [r]` of its parent `p`, with
`1 ≤ r ≤ t.degreeAt p`. -/
private theorem exists_getD_vertices_succ_eq_append (ht : t.size = n + 1) (i : Fin n) :
    ∃ r, 1 ≤ r ∧ r ≤ t.degreeAt (t.vertices.getD (i + 1) []).dropLast ∧
      t.vertices.getD (i + 1) [] = (t.vertices.getD (i + 1) []).dropLast ++ [r] := by
  have hne : t.vertices.getD (i + 1) [] ≠ [] := by
    have h := getD_vertices_lt_getD_vertices ht (k := 0) (l := i + 1) (Nat.succ_pos i) (by omega)
    rwa [getD_vertices_zero, List.nil_lt_iff] at h
  have hmem := getD_vertices_mem ht (k := i + 1) (by omega)
  rw [← List.dropLast_append_getLast hne] at hmem
  exact ⟨_, append_singleton_mem_vertices_iff.1 hmem |>.1,
    append_singleton_mem_vertices_iff.1 hmem |>.2, (List.dropLast_append_getLast hne).symm⟩

/-- A vertex `u` has as many children as there are positions labelling a child of `u`. -/
private theorem card_filter_dropLast_eq (ht : t.size = n + 1) {u : List ℕ}
    (hu : u ∈ t.vertices) :
    #({j | (t.vertices.getD (j + 1) []).dropLast = u} : Finset (Fin n)) = t.degreeAt u := by
  have hinj : Function.Injective fun j : Fin n => t.vertices.getD (j + 1) [] := fun i j h =>
    Fin.ext (by simpa using (getD_vertices_inj ht (by omega) (by omega)).1 h)
  have himg : ({j | (t.vertices.getD (j + 1) []).dropLast = u} : Finset (Fin n)).image
      (fun j : Fin n => t.vertices.getD (j + 1) []) =
        (Icc 1 (t.degreeAt u)).image (u ++ [·]) := by
    ext x
    simp only [mem_image, mem_filter_univ, mem_Icc]
    constructor
    · rintro ⟨j, rfl, rfl⟩
      obtain ⟨r, hr₁, hr₂, hr⟩ := exists_getD_vertices_succ_eq_append ht j
      exact ⟨r, ⟨hr₁, hr₂⟩, hr.symm⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨j, hj⟩ := exists_getD_vertices_succ_eq ht
        (append_singleton_mem_vertices_iff.2 hr) (by simp)
      exact ⟨j, by rw [hj, List.dropLast_concat], hj⟩
  rw [← card_image_of_injective _ hinj, himg,
    card_image_of_injective _ fun r s h => by simpa using h, Nat.card_Icc, Nat.add_sub_cancel]

/-! ### The partition of a tree -/

/-- The parts of the partition of a tree with `n + 1` vertices are the sets of positions labelling
the children of a vertex with at least one child. -/
theorem mem_parts_childPartition_iff (ht : t.size = n + 1) {B : Finset (Fin n)} :
    B ∈ (t.childPartition n).parts ↔
      ∃ u ∈ t.vertices, t.degreeAt u ≠ 0 ∧
        B = ({j | (t.vertices.getD (j + 1) []).dropLast = u} : Finset (Fin n)) := by
  rw [childPartition, mem_parts_fibrePartition]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨r, hr₁, hr₂, -⟩ := exists_getD_vertices_succ_eq_append ht i
    exact ⟨_, dropLast_mem_vertices (getD_vertices_mem ht (by omega)), by omega, rfl⟩
  · rintro ⟨u, -, hd, rfl⟩
    obtain ⟨i, hi⟩ := exists_getD_vertices_succ_eq ht
      (append_singleton_mem_vertices_iff.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hd⟩) (by simp)
    exact ⟨i, by rw [hi, List.dropLast_concat]⟩

/-- In the partition of a tree with `n + 1` vertices, the part of a position has as many elements
as the parent of the vertex that it labels has children. -/
theorem card_part_childPartition (ht : t.size = n + 1) (i : Fin n) :
    #((t.childPartition n).part i) = t.degreeAt (t.vertices.getD (i + 1) []).dropLast := by
  rw [part_childPartition,
    card_filter_dropLast_eq ht (dropLast_mem_vertices (getD_vertices_mem ht (by omega)))]

/-- The partition of a tree with `n + 1` vertices is noncrossing. -/
theorem isNoncrossing_childPartition (ht : t.size = n + 1) :
    (t.childPartition n).IsNoncrossing := by
  -- Positions `a < b < c < d` label vertices `A < B < C < D`, where `A` and `C` are children of
  -- `u` and `D` is a sibling of `B`. Then `B` descends from a child `u ++ [m]` of `u` that comes
  -- before `C`. Unless `B` is that child, so does `D`, and then `D < C`.
  rw [Finpartition.isNoncrossing_iff_part]
  intro a _ b _ c hc d hd hab hbc hcd
  rw [part_childPartition, mem_filter_univ] at hc hd
  rw [part_childPartition_eq_part_iff]
  have hlt {x y : Fin n} (h : x < y) :
      t.vertices.getD (x + 1) [] < t.vertices.getD (y + 1) [] :=
    getD_vertices_lt_getD_vertices ht (by simpa using h) (by omega)
  set u := (t.vertices.getD (a + 1) []).dropLast
  obtain ⟨_, -, -, hA⟩ := exists_getD_vertices_succ_eq_append ht a
  obtain ⟨k, -, -, hC⟩ := exists_getD_vertices_succ_eq_append ht c
  rw [hc] at hC
  -- the vertex labelled by `b` lies strictly between `u` and its child labelled by `c`
  obtain ⟨m, hm, hpre⟩ := List.lt_and_lt_append_singleton_iff.1
    ⟨(List.lt_append_of_ne_nil u (List.cons_ne_nil _ [])).trans (hA ▸ hlt hab), hC ▸ hlt hbc⟩
  obtain ⟨_, -, -, hB⟩ := exists_getD_vertices_succ_eq_append ht b
  rw [hB, List.prefix_concat_iff] at hpre
  rcases hpre with hpre | hpre
  · simpa using congrArg List.dropLast hpre
  · -- otherwise the vertex labelled by `d` also descends from `u ++ [m]`, so it precedes `C`
    have hD := hpre.trans (hd ▸ List.dropLast_prefix (t.vertices.getD (d + 1) []))
    exact absurd (hlt hcd) (lt_asymm (hC ▸ (List.lt_and_lt_append_singleton_iff.2 ⟨m, hm, hD⟩).2))

/-- If the vertex `k < n` has no child, the vertex `k + 1` has an earlier sibling: otherwise it
would be the first child of its parent, which is then the vertex `k`. -/
private theorem exists_mem_part_lt_of_degreeAt_eq_zero (ht : t.size = n + 1) {k : ℕ} (h : k < n)
    (hd : t.degreeAt (t.vertices.getD k []) = 0) :
    ∃ j ∈ (t.childPartition n).part ⟨k, h⟩, (j : ℕ) < k := by
  obtain ⟨r, hr₁, hr₂, hr⟩ := exists_getD_vertices_succ_eq_append ht ⟨k, h⟩
  simp only at hr₂ hr
  generalize hp : (t.vertices.getD (k + 1) []).dropLast = p at hr₂ hr
  have hpv : p ∈ t.vertices := hp ▸ dropLast_mem_vertices (getD_vertices_mem ht (k := k + 1) h)
  rcases (Nat.le_iff_lt_or_eq.1 hr₁).symm with rfl | hr₁
  · -- the vertex `k + 1` would be the first child of `p`, so `p` would be the vertex `k`
    exfalso
    obtain ⟨m, hm, hpm⟩ := exists_getD_vertices_eq ht hpv
    have hmem : t.vertices.getD m [] ++ [1] ∈ t.vertices := by
      rw [hpm, ← hr]
      exact getD_vertices_mem ht h
    obtain ⟨hmn, h₁⟩ := getD_vertices_add_one_eq ht hm hmem
    obtain rfl : m = k := by
      have := (getD_vertices_inj ht (k := m + 1) (l := k + 1) (by omega) (by omega)).1
        (by rw [h₁, hpm, hr])
      omega
    have := append_singleton_mem_vertices_iff.1 hmem
    omega
  · -- the previous sibling `p ++ [r - 1]` comes before it in the same part
    obtain ⟨j, hj⟩ := exists_getD_vertices_succ_eq ht
      (append_singleton_mem_vertices_iff.2
        (⟨by omega, by omega⟩ : 1 ≤ r - 1 ∧ r - 1 ≤ t.degreeAt p)) (by simp)
    refine ⟨j, by simp only [part_childPartition, mem_filter_univ, hj, List.dropLast_concat, hp],
      ?_⟩
    have := (getD_vertices_lt_iff ht (k := j + 1) (l := k + 1) (by omega) (by omega)).1
      (by
        rw [hj, hr]
        exact (List.append_left_lt_iff p).2 (List.cons_lt_cons_of_lt (by omega)))
    omega

/-- If the vertex `k + 1` is the first child of the vertex `k`, then the part of `k` consists of
the positions of the children of the vertex `k`, all at least `k`. -/
private theorem le_of_mem_part_of_getD_vertices_add_one_eq (ht : t.size = n + 1) {k : ℕ}
    (h : k < n) (hsucc : t.vertices.getD (k + 1) [] = t.vertices.getD k [] ++ [1]) :
    ∀ j ∈ (t.childPartition n).part ⟨k, h⟩, k ≤ (j : ℕ) := by
  intro j hj
  rw [part_childPartition, mem_filter_univ] at hj
  obtain ⟨r, hr₁, -, hr⟩ := exists_getD_vertices_succ_eq_append ht j
  simp only [hj, hsucc, List.dropLast_concat] at hr
  have := (getD_vertices_le_iff ht (k := k + 1) (l := j + 1) (by omega) (by omega)).1
    (by
      rw [hsucc, hr]
      rcases Nat.le_iff_lt_or_eq.1 hr₁ with hr₁ | rfl
      · exact ((List.append_left_lt_iff _).2 (List.cons_lt_cons_of_lt hr₁)).le
      · exact le_rfl)
  omega

/-- The vertex `k` of a tree with `n + 1` vertices has a child exactly when `k < n` and `k` is the
first position of its part, and then it has as many children as this part has elements. -/
private theorem degreeAt_getD_vertices (ht : t.size = n + 1) {k : ℕ} (hk : k ≤ n) :
    t.degreeAt (t.vertices.getD k []) =
      if h : k < n then
        if ∀ j ∈ (t.childPartition n).part ⟨k, h⟩, k ≤ (j : ℕ) then
          #((t.childPartition n).part ⟨k, h⟩)
        else 0
      else 0 := by
  by_cases hd : t.degreeAt (t.vertices.getD k []) = 0
  · rw [hd]
    split_ifs with h h' <;> try rfl
    obtain ⟨j, hj, hjk⟩ := exists_mem_part_lt_of_degreeAt_eq_zero ht h hd
    exact absurd (h' j hj) (not_le.2 hjk)
  · obtain ⟨hkn, hsucc⟩ := getD_vertices_add_one_eq ht hk
      (append_singleton_mem_vertices_iff.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hd⟩)
    have hfirst := le_of_mem_part_of_getD_vertices_add_one_eq ht hkn hsucc
    -- `split_ifs` closes the branches contradicting `hkn` and `hfirst`
    split_ifs
    rw [card_part_childPartition ht, hsucc, List.dropLast_concat]

/-- An unlabelled plane tree with `n + 1` vertices is determined by its partition. -/
theorem eq_of_childPartition_eq {s t : PlaneTree Unit} (hs : s.size = n + 1)
    (ht : t.size = n + 1) (h : s.childPartition n = t.childPartition n) : s = t := by
  refine degrees_injective (List.ext_getElem ?_ fun k hks hkt => ?_)
  · simp [degrees_eq_map_degreeAt, length_vertices, hs, ht]
  · have hk : k ≤ n := by
      rw [degrees_eq_map_degreeAt, List.length_map, length_vertices, hs] at hks
      omega
    simp only [degrees_eq_map_degreeAt, List.getElem_map]
    rw [← getD_vertices_eq_getElem hs hk, ← getD_vertices_eq_getElem ht hk,
      degreeAt_getD_vertices hs hk, degreeAt_getD_vertices ht hk, h]

/-- The partition of a tree with `n + 1` vertices has as many parts as the tree has vertices with
at least one child. -/
theorem card_parts_childPartition (ht : t.size = n + 1) :
    #(t.childPartition n).parts = t.degrees.countP (· ≠ 0) := by
  have hrange : Set.range (fun i : Fin n => (t.vertices.getD (i + 1) []).dropLast) =
      ↑(t.vertices.filter (t.degreeAt · ≠ 0)).toFinset := by
    ext u
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨r, hr₁, hr₂, -⟩ := exists_getD_vertices_succ_eq_append ht i
      exact ⟨dropLast_mem_vertices (getD_vertices_mem ht (by omega)), by omega⟩
    · rintro ⟨-, hd⟩
      obtain ⟨i, hi⟩ := exists_getD_vertices_succ_eq ht
        (append_singleton_mem_vertices_iff.2 ⟨le_rfl, Nat.one_le_iff_ne_zero.2 hd⟩) (by simp)
      exact ⟨i, by rw [hi, List.dropLast_concat]⟩
  rw [childPartition, card_parts_fibrePartition, hrange, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (t.nodup_vertices.filter _), ← List.countP_eq_length_filter,
    degrees_eq_map_degreeAt, List.countP_map]
  rfl

/-- The partition of a tree with `n + 1` vertices is a pairing exactly when every vertex has zero
or two children. -/
theorem isPairing_childPartition_iff (ht : t.size = n + 1) :
    (t.childPartition n).IsPairing ↔ ∀ d ∈ t.degrees, d = 0 ∨ d = 2 := by
  rw [Finpartition.isPairing_iff, degrees_eq_map_degreeAt, List.forall_mem_map]
  constructor
  · intro h u hu
    refine or_iff_not_imp_left.2 fun hd => ?_
    rw [← card_filter_dropLast_eq ht hu]
    exact h _ ((mem_parts_childPartition_iff ht).2 ⟨u, hu, hd, rfl⟩)
  · intro h B hB
    obtain ⟨u, hu, hd, rfl⟩ := (mem_parts_childPartition_iff ht).1 hB
    rw [card_filter_dropLast_eq ht hu]
    exact (h u hu).resolve_left hd

end Size

/-! ### The bijection -/

/-- The bijection from the unlabelled plane trees with `n` edges, that is with `n + 1` vertices,
onto the noncrossing partitions of `Fin n`, sending a tree to the partition of the positions of
its non-root vertices into the sets of children of a common vertex. -/
noncomputable def equivNoncrossingPartition (n : ℕ) :
    {t : PlaneTree Unit // t.size = n + 1} ≃ NoncrossingPartition (univ : Finset (Fin n)) :=
  Equiv.ofBijective
    (fun t => ⟨t.val.childPartition n, isNoncrossing_childPartition t.property⟩) <|
    Function.Injective.bijective_of_nat_card_le
      (fun s t h => Subtype.ext
        (eq_of_childPartition_eq s.property t.property (congrArg Subtype.val h))) <| by
        rw [Nat.card_eq_fintype_card, NoncrossingPartition.card_fin_eq_catalan,
          card_planeTree_size (Nat.le_add_left 1 n), Nat.add_sub_cancel]

/-- The bijection sends a tree to its partition. -/
@[simp]
theorem coe_equivNoncrossingPartition_apply (n : ℕ) (t : {t : PlaneTree Unit // t.size = n + 1}) :
    (equivNoncrossingPartition n t : Finpartition (univ : Finset (Fin n))) =
      t.val.childPartition n :=
  (rfl)

/-! ### Examples with three edges

Positions `0, 1, 2` label the vertices `1, 2, 3`. -/

/-- The path with three edges gives the partition into singletons, one part for each of its three
vertices with a child. -/
example : (node () [node () [node () [leaf ()]]]).childPartition 3 = ⊥ := by
  have hv : (node () [node () [node () [leaf ()]]]).vertices = [[], [1], [1, 1], [1, 1, 1]] := by
    simp [vertices_node]
  refine Finpartition.ext_of_part fun a _ => ?_
  rw [Finpartition.part_bot (mem_univ a), part_childPartition, hv]
  fin_cases a <;> decide

/-- The root with three children gives the partition with one part. -/
example : (node () [leaf (), leaf (), leaf ()]).childPartition 3 = ⊤ := by
  have hv : (node () [leaf (), leaf (), leaf ()]).vertices = [[], [1], [2], [3]] := by
    simp [vertices_node]
  refine Finpartition.ext_of_part fun a _ => ?_
  rw [Finpartition.part_top (mem_univ a), part_childPartition, hv]
  fin_cases a <;> decide

/-- If the first of the two children of the root has a child, the depth-first labels are `1, 2`
for the first child and its child and `3` for the second child: the partition is `{1, 3}{2}`. -/
example : ((node () [node () [leaf ()], leaf ()]).childPartition 3).part 0 = {0, 2} ∧
    ((node () [node () [leaf ()], leaf ()]).childPartition 3).part 1 = {1} := by
  have hv : (node () [node () [leaf ()], leaf ()]).vertices = [[], [1], [1, 1], [2]] := by
    simp [vertices_node]
  rw [part_childPartition, part_childPartition, hv]
  decide

/-- If the second of the two children of the root has a child, the partition is `{1, 2}{3}`. -/
example : ((node () [leaf (), node () [leaf ()]]).childPartition 3).part 0 = {0, 1} ∧
    ((node () [leaf (), node () [leaf ()]]).childPartition 3).part 2 = {2} := by
  have hv : (node () [leaf (), node () [leaf ()]]).vertices = [[], [1], [2], [2, 1]] := by
    simp [vertices_node]
  rw [part_childPartition, part_childPartition, hv]
  decide

end TauCeti.PlaneTree
