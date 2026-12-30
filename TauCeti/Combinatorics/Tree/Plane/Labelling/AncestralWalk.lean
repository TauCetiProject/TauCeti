/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Labelling.Basic
import Mathlib.Data.List.Infix
import TauCeti.Combinatorics.Tree.Plane.Labelling.FirstChild

/-!
# The walk of ancestral labels around a labelled plane tree

The depth-first walk around a labelled tree with `n` edges makes `2 * n` steps. At every step read
the labels on the path from the root to the visited vertex. This is a walk on finite sequences of
integers: a step to a child appends a label that differs by at most `1` from the last one, and a
step to the parent removes the last label. The walk starts and ends at the sequence `[0]` of the
label of the root.

The main result is the converse: every such walk is the walk of ancestral labels of a labelled
tree, and this tree is unique. So operations on labelled trees that are natural for the depth-first
walk, such as reversing it or replacing the part after a given time, can be defined on the walks.

At a given time only the depth and the label of the visited vertex are needed to follow the walk.
Hence the depths and labels up to the time `k` determine the ancestral labels at the time `k`, and
so do the depths and labels from the time `k` on.

## Main definitions

* `TauCeti.LabelledTree.visit x k`: the depth and the label of the vertex visited at the time `k`.
* `TauCeti.LabelledTree.ancestorLabel x k j`: the label of the ancestor at depth `j` of the vertex
  visited at the time `k`.
* `TauCeti.LabelledTree.visitAtom i j x`: the labelled trees with the same visits as `x` at the
  times `i, …, j`.
* `TauCeti.LabelledTree.ancestralWalk x`: the list of the sequences of ancestral labels.
* `TauCeti.LabelledTree.IsAncestralStep`: the steps of these walks.

## Main statements

* `TauCeti.LabelledTree.exists_ancestralWalk_eq`: every closed walk is the walk of ancestral labels
  of a labelled tree, up to the label of the root.
* `TauCeti.LabelledTree.ancestralWalk_injective`: the walk determines the labelled tree.
* `TauCeti.LabelledTree.visitAtom_eq_of_mem` shows that any member of a visit atom represents
  the same atom.
* `TauCeti.LabelledTree.ancestorLabel_eq_of_mem_visitAtom`: the visits on either side of a time
  determine the ancestral labels at this time.

## References

* J.-F. Le Gall, *Geodesics in large planar maps and in the Brownian map*, Acta Math. 205 (2010),
  287–360, appendix.
  https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/GeoFinal.pdf
-/

public section

namespace TauCeti.LabelledTree

open TauCeti.PlaneTree

variable {n p q : ℕ}

/-! ### Visits and ancestral labels -/

/-- The depth and the label of the vertex visited at the time `k` by the depth-first walk around a
labelled tree. -/
def visit (x : LabelledTree n) (k : ℕ) : ℕ × ℤ :=
  ((x.val.1.contourAddr k).length, x.val.1.contourLabel x.val.2 k)

/-- The defining formula of `TauCeti.LabelledTree.visit`. -/
theorem visit_def (x : LabelledTree n) (k : ℕ) :
    x.visit k = ((x.val.1.contourAddr k).length, x.val.1.contourLabel x.val.2 k) := (rfl)

/-- From the time `2 * n` on, the walk is at the root. -/
theorem visit_of_le (x : LabelledTree n) {k : ℕ} (hk : 2 * n ≤ k) : x.visit k = (0, 0) := by
  have hk' : 2 * (x.val.1.size - 1) ≤ k := by rwa [x.property.1, Nat.add_sub_cancel]
  rw [visit_def, contourLabel_def, contourAddr_eq_nil_of_le _ hk', x.property.2.apply_nil,
    List.length_nil]

/-- The walk starts at the root. -/
@[simp] theorem visit_zero (x : LabelledTree n) : x.visit 0 = (0, 0) := by
  simp [visit_def, x.property.2.apply_nil]

/-- At a time `k ≤ 2 * n` the number of steps made so far exceeds the depth of the visited vertex by
an even number `2 * r`. -/
theorem exists_visit_fst_add_two_mul_eq (x : LabelledTree n) {k : ℕ} (hk : k ≤ 2 * n) :
    ∃ r, (x.visit k).1 + 2 * r = k := by
  have hn : 2 * (x.val.1.size - 1) = 2 * n := by rw [x.property.1, Nat.add_sub_cancel]
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    rw [visit_def] at hr ⊢
    obtain ⟨j, hj⟩ | ⟨j, hj⟩ := x.val.1.contourAddr_add_one (i := k) (by omega)
    · exact ⟨r, by simp [hj] at hr ⊢; omega⟩
    · exact ⟨r + 1, by simp [hj] at hr ⊢; omega⟩

/-- The label of the ancestor at depth `j` of the vertex visited at the time `k`. For `j` larger
than the depth of this vertex, it is the label of the vertex itself. -/
def ancestorLabel (x : LabelledTree n) (k j : ℕ) : ℤ :=
  x.val.2 ((x.val.1.contourAddr k).take j)

/-- The defining formula of `TauCeti.LabelledTree.ancestorLabel`. -/
theorem ancestorLabel_def (x : LabelledTree n) (k j : ℕ) :
    x.ancestorLabel k j = x.val.2 ((x.val.1.contourAddr k).take j) := (rfl)

/-- The ancestor at depth `0` is the root, which has label `0`. -/
@[simp] theorem ancestorLabel_zero (x : LabelledTree n) (k : ℕ) : x.ancestorLabel k 0 = 0 := by
  rw [ancestorLabel_def, List.take_zero, x.property.2.apply_nil]

/-- From the depth of the visited vertex on, the ancestral label is the label of this vertex. -/
theorem ancestorLabel_of_le (x : LabelledTree n) {k j : ℕ} (h : (x.visit k).1 ≤ j) :
    x.ancestorLabel k j = (x.visit k).2 := by
  rw [ancestorLabel_def, List.take_of_length_le h, visit_def, contourLabel_def]

/-- The labels of an ancestor and of the next one differ by at most `1`. -/
theorem abs_ancestorLabel_add_one_sub_le_one (x : LabelledTree n) (k j : ℕ) :
    |x.ancestorLabel k (j + 1) - x.ancestorLabel k j| ≤ 1 := by
  rcases lt_or_ge j (x.val.1.contourAddr k).length with hj | hj
  · have hu : (x.val.1.contourAddr k).take j ++ [(x.val.1.contourAddr k)[j]] ∈
        x.val.1.vertices := by
      rw [List.take_append_getElem hj]
      exact take_mem_vertices (contourAddr_mem_vertices _ k) _
    rw [ancestorLabel_def, ancestorLabel_def, ← List.take_append_getElem hj]
    exact x.property.2.abs_sub_le_one hu
  · rw [ancestorLabel_def, ancestorLabel_def, List.take_of_length_le hj,
      List.take_of_length_le (by omega)]
    simp

/-- All labels of a labelled tree have a property iff the labels read at the times `0, …, 2 * n` of
the depth-first walk have it. -/
theorem forall_mem_vertices_iff_forall_visit (x : LabelledTree n) (P : ℤ → Prop) :
    (∀ u ∈ x.val.1.vertices, P (x.val.2 u)) ↔ ∀ k ≤ 2 * n, P (x.visit k).2 := by
  have hlen : x.val.1.contourAddresses.length = 2 * n + 1 := by
    rw [length_contourAddresses, x.property.1]
    omega
  refine ⟨fun h k _ ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [visit_def, contourLabel_def]
    exact h _ (contourAddr_mem_vertices _ k)
  · have hk := List.idxOf_lt_length_of_mem (mem_contourAddresses.2 hu)
    have := h _ (Nat.le_of_lt_succ (hlen ▸ hk))
    rwa [visit_def, contourLabel_def, contourAddr_idxOf hu] at this

/-- The labelled trees with the same visits as `x` at the times `i, …, j`. -/
def visitAtom (i j : ℕ) (x : LabelledTree n) : Set (LabelledTree n) :=
  {y | ∀ k ∈ Set.Icc i j, y.visit k = x.visit k}

@[simp] theorem mem_visitAtom {i j : ℕ} {x y : LabelledTree n} :
    y ∈ visitAtom i j x ↔ ∀ k ∈ Set.Icc i j, y.visit k = x.visit k :=
  Iff.rfl

theorem self_mem_visitAtom (i j : ℕ) (x : LabelledTree n) : x ∈ visitAtom i j x :=
  fun _ _ ↦ rfl

/-- Any member of a visit atom represents the same atom. -/
theorem visitAtom_eq_of_mem {i j : ℕ} {x y : LabelledTree n} (h : y ∈ visitAtom i j x) :
    visitAtom i j y = visitAtom i j x := by
  ext z
  simp only [mem_visitAtom]
  exact forall₂_congr fun k hk ↦ by rw [mem_visitAtom.1 h k hk]

/-! ### Steps of the walk of ancestral labels -/

/-- `IsPush v w` says that the sequence `w` arises from the nonempty sequence `v` by appending an
integer that differs by at most `1` from the last entry of `v`. -/
private def IsPush (v w : List ℤ) : Prop :=
  ∃ (s : List ℤ) (a b : ℤ), |b - a| ≤ 1 ∧ v = s ++ [a] ∧ w = s ++ [a, b]

/-- The steps of the walk of ancestral labels: append an integer that differs by at most `1` from
the last entry, or undo such a step. -/
def IsAncestralStep (v w : List ℤ) : Prop := IsPush v w ∨ IsPush w v

theorem isAncestralStep_def {v w : List ℤ} :
    IsAncestralStep v w ↔ (∃ (s : List ℤ) (a b : ℤ), |b - a| ≤ 1 ∧ v = s ++ [a] ∧ w = s ++ [a, b]) ∨
      ∃ (s : List ℤ) (a b : ℤ), |b - a| ≤ 1 ∧ w = s ++ [a] ∧ v = s ++ [a, b] := Iff.rfl

theorem IsAncestralStep.symm {v w : List ℤ} (h : IsAncestralStep v w) : IsAncestralStep w v :=
  Or.symm h

private theorem IsPush.dropLast_eq {v w : List ℤ} (h : IsPush v w) : w.dropLast = v := by
  obtain ⟨s, a, b, -, rfl, rfl⟩ := h
  simp

private theorem IsPush.length_eq {v w : List ℤ} (h : IsPush v w) : w.length = v.length + 1 := by
  obtain ⟨s, a, b, -, rfl, rfl⟩ := h
  simp

/-- Putting a fixed sequence before all states, and adding a constant to all labels, does not change
the steps. -/
theorem IsAncestralStep.append_map {v w : List ℤ} (h : IsAncestralStep v w) (u : List ℤ) (c : ℤ) :
    IsAncestralStep (u ++ v.map (c + ·)) (u ++ w.map (c + ·)) := by
  have key {v w : List ℤ} (h : IsPush v w) : IsPush (u ++ v.map (c + ·)) (u ++ w.map (c + ·)) := by
    obtain ⟨s, a, b, hab, rfl, rfl⟩ := h
    exact ⟨u ++ s.map (c + ·), c + a, c + b, by simpa using hab, by simp, by simp⟩
  exact h.imp key key

/-- A step is determined by its start, the length of its end and the last entry of its end. -/
theorem IsAncestralStep.eq_of_length_eq {v w w' : List ℤ} (h : IsAncestralStep v w)
    (h' : IsAncestralStep v w') (hl : w.length = w'.length) (hlast : w.getLast? = w'.getLast?) :
    w = w' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · obtain ⟨s, a, b, -, rfl, rfl⟩ := h
    obtain ⟨s', a', b', -, hs, rfl⟩ := h'
    obtain ⟨rfl, hs⟩ := List.append_inj' hs rfl
    simp_all
  · have := h.length_eq
    have := h'.length_eq
    omega
  · have := h.length_eq
    have := h'.length_eq
    omega
  · rw [← h.dropLast_eq, h'.dropLast_eq]

/-- A walk is determined by its start and the lengths and last entries of its states. -/
theorem eq_of_isChain_of_map_eq {L L' : List (List ℤ)} (hL : L.IsChain IsAncestralStep)
    (hL' : L'.IsChain IsAncestralStep) (hhead : L.head? = L'.head?)
    (h : L.map (fun s ↦ (s.length, s.getLast?)) = L'.map fun s ↦ (s.length, s.getLast?)) :
    L = L' := by
  induction L generalizing L' with
  | nil => simpa using hhead.symm
  | cons v L ih =>
    cases L' with
    | nil => simp at hhead
    | cons v' L' =>
      obtain rfl : v = v' := by simpa using hhead
      simp only [List.map_cons, List.cons.injEq, true_and] at h
      refine congrArg _ (ih hL.of_cons hL'.of_cons ?_ h)
      match L, L' with
      | [], [] => rfl
      | w :: L, w' :: L' =>
        rw [List.isChain_cons_cons] at hL hL'
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
        simpa using hL.1.eq_of_length_eq hL'.1 h.1.1 h.1.2

/-- **First descent.** A walk that starts at `w ++ a :: s` and ends at a sequence not longer than
`w` is a walk from `a :: s` to `[a]` with `w` put before all its states, followed by a walk that
starts at `w`. -/
theorem exists_eq_map_append_of_isChain (w : List ℤ) (a : ℤ) (s : List ℤ) {L : List (List ℤ)}
    (hL : L.IsChain IsAncestralStep) (hhead : L.head? = some (w ++ a :: s)) {e : List ℤ}
    (hlast : L.getLast? = some e) (he : e.length ≤ w.length) :
    ∃ M L' : List (List ℤ), L = M.map (w ++ ·) ++ L' ∧ M.IsChain IsAncestralStep ∧
      M.head? = some (a :: s) ∧ M.getLast? = some [a] ∧ L'.head? = some w := by
  induction L generalizing s with
  | nil => simp at hhead
  | cons v L ih =>
    obtain rfl : v = w ++ a :: s := by simpa using hhead
    match L with
    | [] =>
      obtain rfl : w ++ a :: s = e := by simpa using hlast
      simp at he
    | v' :: L =>
      rw [List.isChain_cons_cons] at hL
      have hlast' : (v' :: L).getLast? = some e := by simpa using hlast
      -- It suffices to know the next state, unless the walk is at the end of the first part.
      have key (s' : List ℤ) (hs' : v' = w ++ a :: s')
          (hstep : IsAncestralStep (a :: s) (a :: s')) :
          ∃ M L' : List (List ℤ), (w ++ a :: s) :: v' :: L = M.map (w ++ ·) ++ L' ∧
            M.IsChain IsAncestralStep ∧ M.head? = some (a :: s) ∧ M.getLast? = some [a] ∧
            L'.head? = some w := by
        obtain ⟨M, L', hM, hc, hh, hl, hL'⟩ := ih s' hL.2 (by simp [hs']) hlast'
        refine ⟨(a :: s) :: M, L', by simp [hM], ?_, rfl, ?_, hL'⟩
        · exact List.isChain_cons.2 ⟨fun y hy ↦ by simp_all, hc⟩
        · rw [List.getLast?_cons, hl, Option.getD_some]
      rcases List.eq_nil_or_concat s with rfl | ⟨s, b, rfl⟩
      · rcases hL.1 with ⟨u, c, b, hcb, hu, rfl⟩ | h
        · obtain ⟨rfl, hc⟩ := List.append_inj' hu rfl
          obtain rfl : a = c := by simpa using hc
          exact key [b] (by simp) (.inl ⟨[], a, b, hcb, rfl, rfl⟩)
        · refine ⟨[[a]], v' :: L, by simp, by simp, rfl, rfl, ?_⟩
          simp [← h.dropLast_eq]
      · rcases hL.1 with ⟨u, c, d, hcd, hu, rfl⟩ | ⟨u, c, d, hcd, rfl, hu⟩
        · have hu' : (w ++ a :: s) ++ [b] = u ++ [c] := by simpa using hu
          obtain ⟨rfl, hc⟩ := List.append_inj' hu' rfl
          obtain rfl : b = c := by simpa using hc
          exact key (s ++ [b, d]) (by simp) (.inl ⟨a :: s, b, d, hcd, by simp, by simp⟩)
        · have hu' : (w ++ a :: s) ++ [b] = (u ++ [c]) ++ [d] := by simpa using hu
          obtain ⟨hs, hd⟩ := List.append_inj' hu' rfl
          obtain rfl : b = d := by simpa using hd
          refine key s hs.symm (.inr ?_)
          rcases List.eq_nil_or_concat s with rfl | ⟨s, c', rfl⟩
          · obtain ⟨-, hc⟩ := List.append_inj' hs rfl
            obtain rfl : a = c := by simpa using hc
            exact ⟨[], a, b, hcd, rfl, rfl⟩
          · have hu'' : (w ++ a :: s) ++ [c'] = u ++ [c] := by simpa using hs
            obtain ⟨-, hc⟩ := List.append_inj' hu'' rfl
            obtain rfl : c' = c := by simpa using hc
            exact ⟨a :: s, c', b, hcd, by simp, by simp⟩

/-! ### The walk of ancestral labels -/

/-- The walk of ancestral labels of a labelled tree: the list of the sequences of the labels on the
paths from the root to the vertices visited at the times `0, …, 2 * n`. -/
def ancestralWalk (x : LabelledTree n) : List (List ℤ) :=
  x.val.1.contourAddresses.map fun u ↦ u.inits.map x.val.2

/-- The defining formula of `TauCeti.LabelledTree.ancestralWalk`. -/
theorem ancestralWalk_def (x : LabelledTree n) :
    x.ancestralWalk = x.val.1.contourAddresses.map fun u ↦ u.inits.map x.val.2 := (rfl)

@[simp] theorem length_ancestralWalk (x : LabelledTree n) :
    x.ancestralWalk.length = 2 * n + 1 := by
  rw [ancestralWalk, List.length_map, length_contourAddresses, x.property.1]
  omega

/-- At the time `k` the walk is at the sequence of the labels of the ancestors of the visited
vertex, from the root to the vertex itself. -/
theorem getElem_ancestralWalk (x : LabelledTree n) {k : ℕ} (hk : k < x.ancestralWalk.length) :
    x.ancestralWalk[k] = (List.range ((x.visit k).1 + 1)).map (x.ancestorLabel k) := by
  have hk' : k < x.val.1.contourAddresses.length := by simpa [ancestralWalk] using hk
  simp only [ancestralWalk, List.getElem_map, ← contourAddr_eq_getElem _ hk', visit_def]
  refine List.ext_getElem (by simp) fun j hj hj' ↦ ?_
  simp [ancestorLabel_def]

/-- The state of the walk at the time `k` has one more entry than the depth of the visited
vertex. -/
theorem length_getElem_ancestralWalk (x : LabelledTree n) {k : ℕ}
    (hk : k < x.ancestralWalk.length) : x.ancestralWalk[k].length = (x.visit k).1 + 1 := by
  rw [getElem_ancestralWalk]
  simp

/-- The last entry of the state of the walk at the time `k` is the label of the visited vertex. -/
theorem getLast?_getElem_ancestralWalk (x : LabelledTree n) {k : ℕ}
    (hk : k < x.ancestralWalk.length) : x.ancestralWalk[k].getLast? = some (x.visit k).2 := by
  rw [getElem_ancestralWalk, List.range_succ, List.map_append]
  simp [ancestorLabel_of_le]

/-- If the walks around two labelled trees are at the same state at the times `k` and `l`, then the
vertices visited at these times have the same depth and the same label. -/
theorem visit_eq_of_getElem_ancestralWalk_eq {x : LabelledTree p} {y : LabelledTree q} {k l : ℕ}
    {hk : k < x.ancestralWalk.length} {hl : l < y.ancestralWalk.length}
    (h : x.ancestralWalk[k] = y.ancestralWalk[l]) : x.visit k = y.visit l := by
  refine Prod.ext ?_ ?_
  · simpa only [length_getElem_ancestralWalk, Nat.add_right_cancel_iff] using
      congrArg List.length h
  · simpa only [getLast?_getElem_ancestralWalk, Option.some_inj] using congrArg List.getLast? h

/-- If the walks around two labelled trees are at the same state at the times `k` and `l`, then the
vertices visited at these times have the same ancestral labels. -/
theorem ancestorLabel_eq_of_getElem_ancestralWalk_eq {x : LabelledTree p} {y : LabelledTree q}
    {k l : ℕ} {hk : k < x.ancestralWalk.length} {hl : l < y.ancestralWalk.length}
    (h : x.ancestralWalk[k] = y.ancestralWalk[l]) : x.ancestorLabel k = y.ancestorLabel l := by
  have hvisit := visit_eq_of_getElem_ancestralWalk_eq h
  rw [getElem_ancestralWalk, getElem_ancestralWalk, hvisit, List.map_inj_left] at h
  funext j
  rcases lt_or_ge j ((y.visit l).1 + 1) with hj | hj
  · exact h j (List.mem_range.2 hj)
  · rw [ancestorLabel_of_le x (by rw [hvisit]; omega), ancestorLabel_of_le y (by omega), hvisit]

/-- The states of the walk are nonempty, since every path from the root contains the root. -/
theorem ne_nil_of_mem_ancestralWalk {x : LabelledTree n} {s : List ℤ} (hs : s ∈ x.ancestralWalk) :
    s ≠ [] := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  exact List.length_pos_iff.1 (by rw [length_getElem_ancestralWalk]; omega)

/-- The walk starts at the label of the root. -/
@[simp] theorem head?_ancestralWalk (x : LabelledTree n) : x.ancestralWalk.head? = some [0] := by
  simp [ancestralWalk, x.property.2.apply_nil]

/-- The walk ends at the label of the root. -/
@[simp] theorem getLast?_ancestralWalk (x : LabelledTree n) :
    x.ancestralWalk.getLast? = some [0] := by
  simp [ancestralWalk, x.property.2.apply_nil]

/-- The ancestral labels of a labelled tree change by the steps `IsAncestralStep`. -/
theorem isChain_ancestralWalk (x : LabelledTree n) :
    x.ancestralWalk.IsChain IsAncestralStep := by
  have key {u : List ℕ} {j : ℕ} (hu : u ++ [j] ∈ x.val.1.vertices) :
      IsPush (u.inits.map x.val.2) ((u ++ [j]).inits.map x.val.2) := by
    have hu' : u.inits = u.inits.dropLast ++ [u] := by
      rcases List.eq_nil_or_concat u with rfl | ⟨u, a, rfl⟩ <;> simp [List.inits_append]
    refine ⟨u.inits.dropLast.map x.val.2, x.val.2 u, x.val.2 (u ++ [j]),
      x.property.2.abs_sub_le_one hu, ?_, ?_⟩
    · conv_lhs => rw [hu']
      simp
    · rw [List.inits_append]
      conv_lhs => rw [hu']
      simp
  rw [ancestralWalk, List.isChain_map]
  refine List.isChain_iff_getElem.2 fun i hi ↦ ?_
  have hmem {k : ℕ} (hk : k < x.val.1.contourAddresses.length) :=
    mem_contourAddresses.1 (List.getElem_mem hk)
  obtain ⟨j, hj⟩ | ⟨j, hj⟩ :=
    List.isChain_iff_getElem.1 (isChain_contourAddresses x.val.1) i hi
  · rw [hj]
    exact .inl (key (hj ▸ hmem hi))
  · rw [hj]
    exact .inr (key (hj ▸ hmem (Nat.lt_of_succ_lt hi)))

/-- **The visits determine the labelled tree.** -/
theorem ext_visit {x y : LabelledTree n} (h : ∀ k ≤ 2 * n, x.visit k = y.visit k) : x = y := by
  have hx : 2 * (x.val.1.size - 1) = 2 * n := by rw [x.property.1, Nat.add_sub_cancel]
  have hxy : x.val.1 = y.val.1 := by
    refine eq_of_contour_getD_eq (x.property.1.trans y.property.1.symm) fun k hk ↦ ?_
    simpa [visit_def, length_contourAddr] using congrArg Prod.fst (h k (hx ▸ hk))
  refine Subtype.ext (Prod.ext hxy ?_)
  refine (x.property.2.forall_contourLabel_eq_iff (hxy ▸ y.property.2)).1 fun k hk ↦ ?_
  simpa [visit_def, hxy] using congrArg Prod.snd (h k (hx ▸ hk.le))

/-- **The walk of ancestral labels determines the labelled tree.** -/
theorem ancestralWalk_injective :
    Function.Injective (ancestralWalk : LabelledTree n → List (List ℤ)) := fun x y h ↦
  ext_visit fun k hk ↦ by
    have hx : k < x.ancestralWalk.length := by simpa using Nat.lt_succ_of_le hk
    exact visit_eq_of_getElem_ancestralWalk_eq (hk := hx) (hl := h ▸ hx) (by simp only [h])

private theorem map_ancestralWalk (x : LabelledTree n) :
    x.ancestralWalk.map (fun s ↦ (s.length, s.getLast?)) =
      (List.range (2 * n + 1)).map fun k ↦ ((x.visit k).1 + 1, some (x.visit k).2) :=
  List.ext_getElem (by simp) fun k hk _ ↦ by
    simp [length_getElem_ancestralWalk, getLast?_getElem_ancestralWalk]

private theorem map_take_ancestralWalk (x : LabelledTree n) (k : ℕ) :
    (x.ancestralWalk.take k).map (fun s ↦ (s.length, s.getLast?)) =
      (List.range (min k (2 * n + 1))).map fun j ↦ ((x.visit j).1 + 1, some (x.visit j).2) := by
  rw [List.map_take, map_ancestralWalk, ← List.map_take, List.take_range]

/-- The trees with the same visits as `x` up to the time `k` are those whose walks of ancestral
labels agree with that of `x` up to the time `k`. -/
theorem mem_visitAtom_zero_iff {x y : LabelledTree n} {k : ℕ} :
    y ∈ visitAtom 0 k x ↔ y.ancestralWalk.take (k + 1) = x.ancestralWalk.take (k + 1) := by
  refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · refine eq_of_isChain_of_map_eq (y.isChain_ancestralWalk.take _) (x.isChain_ancestralWalk.take _)
      (by simp [List.head?_take]) ?_
    rw [map_take_ancestralWalk, map_take_ancestralWalk]
    refine List.map_congr_left fun j hj ↦ ?_
    rw [h j ⟨j.zero_le, by simp at hj; omega⟩]
  · have := congrArg (List.map fun s ↦ (s.length, s.getLast?)) h
    rw [map_take_ancestralWalk, map_take_ancestralWalk, List.map_inj_left] at this
    rcases le_or_gt j (2 * n) with hjn | hjn
    · simpa [Prod.ext_iff] using this j (by have := hj.2; simp; omega)
    · rw [visit_of_le _ hjn.le, visit_of_le _ hjn.le]

/-- The trees with the same visits as `x` from the time `k` on are those whose walks of ancestral
labels agree with that of `x` from the time `k` on. -/
theorem mem_visitAtom_two_mul_iff {x y : LabelledTree n} {k : ℕ} :
    y ∈ visitAtom k (2 * n) x ↔ y.ancestralWalk.drop k = x.ancestralWalk.drop k := by
  rcases lt_or_ge (2 * n) k with hk | hk
  · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega)]
    simp [Set.Icc_eq_empty_of_lt hk]
  have hrev (z : LabelledTree n) : (z.ancestralWalk.drop k).reverse.IsChain IsAncestralStep :=
    List.isChain_reverse.2 ((z.isChain_ancestralWalk.drop k).imp fun _ _ h ↦ h.symm)
  have hhead (z : LabelledTree n) : (z.ancestralWalk.drop k).reverse.head? = some [0] := by
    rw [List.head?_reverse, List.getLast?_drop, length_ancestralWalk, ite_eq_right (by omega),
      getLast?_ancestralWalk]
  refine ⟨fun h ↦ List.reverse_injective <|
    eq_of_isChain_of_map_eq (hrev y) (hrev x) (by rw [hhead, hhead]) ?_, fun h j hj ↦ ?_⟩
  · simp only [List.map_reverse, List.map_drop, map_ancestralWalk]
    refine congrArg _ (List.ext_getElem (by simp) fun i hi _ ↦ ?_)
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [h (k + i) ⟨by omega, by simp at hi; omega⟩]
  · have h' := congrArg (List.map fun s ↦ (s.length, s.getLast?)) h
    simp only [List.map_drop, map_ancestralWalk] at h'
    have := List.getElem_of_eq h' (i := j - k) (by simp; have := hj.1; have := hj.2; omega)
    simpa [Prod.ext_iff, Nat.add_sub_cancel' hj.1] using this

/-- **The visits on either side of a time determine the ancestral labels at this time.** If two
labelled trees have the same visits up to the time `k`, or the same visits from the time `k` on,
then they have the same ancestral labels at the time `k`. -/
theorem ancestorLabel_eq_of_mem_visitAtom {x y : LabelledTree n} {k : ℕ}
    (h : y ∈ visitAtom 0 k x ∨ y ∈ visitAtom k (2 * n) x) :
    y.ancestorLabel k = x.ancestorLabel k := by
  rcases lt_or_ge (2 * n) k with hk | hk
  · -- The walks are at the root.
    funext j
    rw [ancestorLabel_of_le _ (by simp [visit_of_le _ hk.le]),
      ancestorLabel_of_le _ (by simp [visit_of_le _ hk.le]), visit_of_le _ hk.le,
      visit_of_le _ hk.le]
  have hy : k < y.ancestralWalk.length := by simpa using Nat.lt_succ_of_le hk
  have hx : k < x.ancestralWalk.length := by simpa using Nat.lt_succ_of_le hk
  refine ancestorLabel_eq_of_getElem_ancestralWalk_eq (hk := hy) (hl := hx) ?_
  rcases h with h | h
  · rw [mem_visitAtom_zero_iff] at h
    rw [← List.getElem_take (j := k + 1) (h := by simp; omega), List.getElem_of_eq h,
      List.getElem_take]
  · rw [mem_visitAtom_two_mul_iff] at h
    have := List.getElem_of_eq h (i := 0) (by simp; omega)
    rwa [List.getElem_drop, List.getElem_drop] at this

/-! ### Realization of walks -/

/-- The labelled tree obtained from `z` by attaching the labelled tree `y` as the subtree of a new
first child of the root, with label `δ`. -/
private def attach (δ : {δ : ℤ // |δ| ≤ 1}) (y : LabelledTree p) (z : LabelledTree q) :
    LabelledTree (p + q + 1) :=
  ⟨(node z.val.1.label (y.val.1 :: z.val.1.children),
    (labellingNodeConsEquiv _ _ _).symm (δ, ⟨y.val.2, y.property.2⟩, ⟨z.val.2, by
      simpa using z.property.2⟩)), by
    have hy := y.property.1
    have hz := z.property.1
    rw [← node_label_children z.val.1] at hz
    simp only [size_node, List.map_cons, List.sum_cons] at hz ⊢
    omega, Subtype.property _⟩

private theorem ancestralWalk_attach (δ : {δ : ℤ // |δ| ≤ 1}) (y : LabelledTree p)
    (z : LabelledTree q) : (attach δ y z).ancestralWalk =
      [0] :: y.ancestralWalk.map (fun s ↦ 0 :: s.map (δ.val + ·)) ++ z.ancestralWalk := by
  have hz : z.val.1.contourAddresses =
      (node z.val.1.label z.val.1.children).contourAddresses := by simp
  simp only [ancestralWalk, attach, contourAddresses_node_cons, List.map_append, List.map_cons,
    List.map_map, hz]
  congr 1
  · refine congrArg₂ _ (by simp) (List.map_congr_left fun u hu ↦ ?_)
    simp only [Function.comp_apply, List.inits_cons, List.map_cons, List.map_map,
      labellingNodeConsEquiv_symm_apply_coe_nil]
    refine congrArg _ (List.map_congr_left fun v hv ↦ ?_)
    obtain ⟨w, rfl⟩ := (List.mem_inits _ _).1 hv
    have hv : v ∈ y.val.1.vertices := mem_vertices_of_append_mem (mem_contourAddresses.1 hu)
    simp [hv]
  · refine List.map_congr_left fun u hu ↦ ?_
    match u with
    | [] => simp [z.property.2.apply_nil]
    | 0 :: u => exact absurd (mem_contourAddresses.1 hu) (zero_cons_notMem_vertices _ _)
    | (j + 1) :: u =>
      simp [z.property.2.apply_nil, Function.comp_def]

/-- **Realization of walks.** Every walk with the steps `IsAncestralStep` that starts and ends at
the sequence `[c]` is the walk of ancestral labels of a labelled tree, with all labels raised by
`c`. -/
theorem exists_ancestralWalk_eq (c : ℤ) {L : List (List ℤ)} (hL : L.IsChain IsAncestralStep)
    (hhead : L.head? = some [c]) (hlast : L.getLast? = some [c]) :
    ∃ (n : ℕ) (x : LabelledTree n), L = x.ancestralWalk.map (List.map (c + ·)) := by
  induction hN : L.length using Nat.strong_induction_on generalizing L c with
  | _ N ih =>
    subst hN
    match L with
    | [] => simp at hhead
    | [v] =>
      obtain rfl : v = [c] := by simpa using hhead
      refine ⟨0, ⟨(leaf (), 0), by simp, (isLabelling_def _ _).2 (by simp)⟩, ?_⟩
      simp [ancestralWalk]
    | v :: v' :: L =>
      obtain rfl : v = [c] := by simpa using hhead
      rw [List.isChain_cons_cons] at hL
      -- The first step goes to a child of the root.
      obtain ⟨b, hb, rfl⟩ : ∃ b : ℤ, |b - c| ≤ 1 ∧ v' = [c, b] := by
        rcases hL.1 with ⟨s, a, b, hab, hs, rfl⟩ | ⟨s, a, b, -, rfl, hs⟩
        · obtain ⟨rfl, ha⟩ := List.append_inj' (show [] ++ [c] = s ++ [a] from hs) rfl
          obtain rfl : c = a := by simpa using ha
          exact ⟨b, hab, rfl⟩
        · simpa using congrArg List.length hs
      obtain ⟨M, L', hML, hMc, hMh, hMl, hL'⟩ :=
        exists_eq_map_append_of_isChain [c] b [] hL.2 rfl (e := [c]) (by simpa using hlast) le_rfl
      have hlen := congrArg List.length hML
      have hL'ne : L' ≠ [] := by rintro rfl; simp at hL'
      have hMne : M ≠ [] := by rintro rfl; simp at hMh
      have := List.length_pos_iff.2 hL'ne
      have := List.length_pos_iff.2 hMne
      simp only [List.length_append, List.length_map, List.length_cons] at hlen
      obtain ⟨p, y, rfl⟩ := ih M.length (by simp only [List.length_cons]; omega) b hMc hMh hMl rfl
      obtain ⟨q, z, rfl⟩ := ih L'.length (by simp only [List.length_cons]; omega) c
        (List.isChain_append.1 (hML ▸ hL.2)).2.1 hL' (by
          rw [List.getLast?_cons_cons, hML, List.getLast?_append_of_ne_nil _ hL'ne] at hlast
          exact hlast) rfl
      refine ⟨_, attach ⟨b - c, hb⟩ y z, ?_⟩
      rw [hML, ancestralWalk_attach]
      simp [Function.comp_def, ← add_assoc]

/-- A closed walk with the steps `IsAncestralStep` that starts at `[0]` and has `2 * n` steps is the
walk of ancestral labels of exactly one labelled tree with `n` edges. -/
theorem existsUnique_ancestralWalk_eq {L : List (List ℤ)} (hL : L.IsChain IsAncestralStep)
    (hhead : L.head? = some [0]) (hlast : L.getLast? = some [0]) (hlen : L.length = 2 * n + 1) :
    ∃! x : LabelledTree n, x.ancestralWalk = L := by
  obtain ⟨m, x, rfl⟩ := exists_ancestralWalk_eq 0 hL hhead hlast
  obtain rfl : m = n := by simpa using hlen
  exact ⟨x, by simp, fun y hy ↦ ancestralWalk_injective (by simpa using hy)⟩

end TauCeti.LabelledTree
