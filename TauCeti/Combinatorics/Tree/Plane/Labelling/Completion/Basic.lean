/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Combinatorics.Tree.Plane.Labelling.AncestralWalk
public import TauCeti.Combinatorics.Tree.Plane.Labelling.Positive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Completions of a revealed part of the depth-first walk around a labelled plane tree

Stop the depth-first walk around a labelled tree at the time `k`, at a vertex of depth `h`. The rest
of the walk explores, for `j = h, h - 1, …, 0`, the part of the tree that is attached to the
ancestor at depth `j` and has not been visited yet, and makes one step towards the root between two
successive parts. Each part is a labelled tree, with labels relative to the label of the ancestor.
The predicate `TauCeti.LabelledTree.ExploresAfter y k z` says that these are the trees `z j`.

Every labelled tree explores exactly one family after the time `k`. Conversely, every family of
`h + 1` labelled trees with the right total number of edges is explored by exactly one labelled tree
with a given walk up to the time `k`. Hence the trees with a given walk up to the time `k`
correspond to the families of `h + 1` labelled trees with `n - (k + h) / 2` edges in total.

## Main definitions

* `TauCeti.LabelledTree.ExploresAfter y k z`: after the time `k` the depth-first walk around `y`
  explores the labelled trees `z h, …, z 0`, attached to the ancestors at depths `h, …, 0` of the
  vertex visited at the time `k`.

## Main statements

* `TauCeti.LabelledTree.existsUnique_exploresAfter`: the family explored after a time exists and is
  unique.
* `TauCeti.LabelledTree.existsUnique_mem_visitAtom_exploresAfter`: the walk up to the time `k` can
  be completed by any family of labelled trees with the right number of edges, in exactly one way.
* `TauCeti.LabelledTree.ExploresAfter.mem_positive_iff`: positivity of the labels of a completion,
  in terms of the explored trees.

## References

* J.-F. Le Gall, *Geodesics in large planar maps and in the Brownian map*, Acta Math. 205 (2010),
  287–360, appendix, pp. 57–58 of the author's version.
  https://www.imo.universite-paris-saclay.fr/~jean-francois.le-gall/GeoFinal.pdf
-/

public section

namespace TauCeti.LabelledTree

open Finset TauCeti.PlaneTree

variable {n i k h : ℕ}

/-- After the time `k` the depth-first walk around the labelled tree `y` explores the labelled trees
`z h, …, z 0`: at the time `k` it is at a vertex of depth `h`, and for `j = h, …, 0` it goes around
a copy of `z j` attached to the ancestor at depth `j` of this vertex, with all labels raised by the
label of the ancestor, and then steps to the ancestor at depth `j - 1`, or ends if `j = 0`. -/
structure ExploresAfter (y : LabelledTree n) (k : ℕ) (z : Fin (h + 1) → Σ m, LabelledTree m) :
    Prop where
  /-- The walk makes `2 * n` steps: `k` steps before it explores the trees `z j`, twice the number
  of edges of these trees, and `h` steps between them. -/
  add_eq : k + h + 2 * ∑ j, (z j).1 = 2 * n
  /-- The walk around `z j` starts after the walks around the trees `z l` with `j < l`, each of them
  followed by one step towards the root. -/
  visit_eq : ∀ (j : Fin (h + 1)) (t : ℕ), t ≤ 2 * (z j).1 →
    y.visit (k + ∑ l ∈ Ioi j, (2 * (z l).1 + 1) + t) =
      (j + ((z j).2.visit t).1, y.ancestorLabel k j + ((z j).2.visit t).2)

/-! ### The concatenated walk -/

/-- The walk that goes around the trees `z (h - 1), …, z 0`, where `z j` is attached to the end of a
path from the root with the labels `W 0, …, W j`. -/
private def concatWalk (W : ℕ → ℤ) : ∀ h : ℕ, (Fin h → Σ m, LabelledTree m) → List (List ℤ)
  | 0, _ => []
  | h + 1, z =>
    (z (Fin.last h)).2.ancestralWalk.map (fun s ↦ (List.range h).map W ++ s.map (W h + ·)) ++
      concatWalk W h fun j ↦ z j.castSucc

variable {W : ℕ → ℤ}

private theorem concatWalk_succ (z : Fin (h + 1) → Σ m, LabelledTree m) :
    concatWalk W (h + 1) z = (z (Fin.last h)).2.ancestralWalk.map
      (fun s ↦ (List.range h).map W ++ s.map (W h + ·)) ++ concatWalk W h fun j ↦ z j.castSucc :=
  rfl

private theorem length_concatWalk (z : Fin h → Σ m, LabelledTree m) :
    (concatWalk W h z).length = ∑ j, (2 * (z j).1 + 1) := by
  induction h with
  | zero => simp [concatWalk]
  | succ h ih =>
    rw [concatWalk, List.length_append, List.length_map, length_ancestralWalk, ih,
      Fin.sum_univ_castSucc, add_comm]

private theorem sum_two_mul_add_one (z : Fin (h + 1) → Σ m, LabelledTree m) :
    ∑ j, (2 * (z j).1 + 1) = h + 1 + 2 * ∑ j, (z j).1 := by
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    add_comm]

private theorem head?_concatWalk (z : Fin (h + 1) → Σ m, LabelledTree m) :
    (concatWalk W (h + 1) z).head? = some ((List.range (h + 1)).map W) := by
  simp [concatWalk, List.head?_append, List.range_succ]

private theorem getLast?_concatWalk (z : Fin (h + 1) → Σ m, LabelledTree m) :
    (concatWalk W (h + 1) z).getLast? = some [W 0] := by
  induction h with
  | zero => simp [concatWalk]
  | succ h ih => rw [concatWalk, List.getLast?_append, ih, Option.some_or]

private theorem isChain_concatWalk (hW : ∀ j, |W (j + 1) - W j| ≤ 1)
    (z : Fin h → Σ m, LabelledTree m) : (concatWalk W h z).IsChain IsAncestralStep := by
  induction h with
  | zero => simp [concatWalk]
  | succ h ih =>
    rw [concatWalk, List.isChain_append]
    refine ⟨?_, ih _, fun v hv w hw ↦ ?_⟩
    · exact List.isChain_map_of_isChain _ (fun _ _ hvw ↦ hvw.append_map _ _)
        (isChain_ancestralWalk _)
    · cases h with
      | zero => simp [concatWalk] at hw
      | succ h =>
        rw [head?_concatWalk] at hw
        obtain rfl : (List.range (h + 1)).map W = w := by simpa using hw
        obtain rfl : (List.range (h + 1)).map W ++ [W (h + 1)] = v := by simpa using hv
        refine isAncestralStep_def.2 (.inr ⟨(List.range h).map W, _, _, hW h, ?_, ?_⟩) <;>
          simp [List.range_succ]

private theorem sum_Ioi_castSucc (f : Fin (h + 1) → ℕ) (j : Fin h) :
    ∑ l ∈ Ioi j.castSucc, f l = f (Fin.last h) + ∑ l ∈ Ioi j, f l.castSucc := by
  simp [← filter_lt_eq_Ioi, sum_filter, Fin.sum_univ_castSucc, add_comm]

private theorem sum_Ioi_last (f : Fin (h + 1) → ℕ) : ∑ l ∈ Ioi (Fin.last h), f l = 0 := by
  rw [← Fin.top_eq_last, Ioi_top, sum_empty]

/-- The state of the concatenated walk at the time `t` of the walk around `z j`. -/
private theorem getElem?_concatWalk (z : Fin h → Σ m, LabelledTree m) (j : Fin h) {t : ℕ}
    (ht : t ≤ 2 * (z j).1) :
    (concatWalk W h z)[∑ l ∈ Ioi j, (2 * (z l).1 + 1) + t]? =
      some ((List.range j).map W ++
        ((z j).2.ancestralWalk[t]'(by simpa using Nat.lt_succ_of_le ht)).map (W j + ·)) := by
  induction h with
  | zero => exact j.elim0
  | succ h ih =>
    induction j using Fin.lastCases with
    | last =>
      have ht' : t < (z (Fin.last h)).2.ancestralWalk.length := by simpa using Nat.lt_succ_of_le ht
      rw [concatWalk, sum_Ioi_last, zero_add, List.getElem?_append_left (by
        simpa using ht'), List.getElem?_map, List.getElem?_eq_getElem (by simpa using ht')]
      simp
    | cast j =>
      rw [concatWalk, sum_Ioi_castSucc, add_assoc, List.getElem?_append_right (by simp),
        List.length_map, length_ancestralWalk, Nat.add_sub_cancel_left]
      exact ih (fun j ↦ z j.castSucc) j ht

/-- Every time of the concatenated walk belongs to the walk around one of the trees. -/
private theorem exists_eq_sum_Ioi_add (m : Fin h → ℕ) {s : ℕ} (hs : s < ∑ j, (2 * m j + 1)) :
    ∃ (j : Fin h) (t : ℕ), t ≤ 2 * m j ∧ s = ∑ l ∈ Ioi j, (2 * m l + 1) + t := by
  induction h generalizing s with
  | zero => simp at hs
  | succ h ih =>
    rw [Fin.sum_univ_castSucc] at hs
    rcases le_or_gt s (2 * m (Fin.last h)) with hs' | hs'
    · exact ⟨Fin.last h, s, hs', by rw [sum_Ioi_last, zero_add]⟩
    · obtain ⟨j, t, ht, hj⟩ := ih (fun j ↦ m j.castSucc) (s := s - (2 * m (Fin.last h) + 1))
        (by omega)
      exact ⟨j.castSucc, t, ht, by rw [sum_Ioi_castSucc]; omega⟩

/-- The concatenated walk determines the trees. -/
private theorem concatWalk_injective : Function.Injective (concatWalk W h) := by
  induction h with
  | zero => exact fun z z' _ ↦ Subsingleton.elim _ _
  | succ h ih =>
    intro z z' hz
    -- The walk around the first tree is the initial part of the walk above the depth `h`.
    have hlt (z : Fin (h + 1) → Σ m, LabelledTree m) :
        (concatWalk W (h + 1) z).takeWhile (fun s ↦ h < s.length) =
          (z (Fin.last h)).2.ancestralWalk.map
            fun s ↦ (List.range h).map W ++ s.map (W h + ·) := by
      rw [concatWalk, List.takeWhile_append_of_pos fun s hs ↦ ?_]
      · cases h with
        | zero => simp [concatWalk]
        | succ h =>
          have := head?_concatWalk (W := W) fun j ↦ z j.castSucc
          obtain ⟨L, hL⟩ := List.head?_eq_some_iff.1 this
          simp [hL]
      · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
        have := List.length_pos_iff.2 (ne_nil_of_mem_ancestralWalk hs')
        simpa using this
    have hlast : (z (Fin.last h)).2.ancestralWalk = (z' (Fin.last h)).2.ancestralWalk := by
      have := hlt z
      rw [hz, hlt z'] at this
      refine (List.map_injective_iff.2 fun s s' hs ↦ ?_) this.symm
      exact List.map_injective_iff.2 (add_right_injective _) (List.append_cancel_left hs)
    have hrest := ih (a₁ := fun j ↦ z j.castSucc) (a₂ := fun j ↦ z' j.castSucc) (by
      rw [concatWalk, concatWalk, hlast] at hz
      exact List.append_cancel_left hz)
    funext j
    induction j using Fin.lastCases with
    | last =>
      generalize z (Fin.last h) = a at hlast
      generalize z' (Fin.last h) = b at hlast
      obtain ⟨m, a⟩ := a
      obtain ⟨m', b⟩ := b
      obtain rfl : m = m' := by simpa using congrArg List.length hlast
      exact congrArg (Sigma.mk m) (ancestralWalk_injective hlast)
    | cast j => exact congrFun hrest j

/-- Every walk from the sequence `W 0, …, W h` to the sequence `W 0` is a concatenated walk. -/
private theorem exists_eq_concatWalk {L : List (List ℤ)} (hL : L.IsChain IsAncestralStep)
    (hhead : L.head? = some ((List.range (h + 1)).map W)) (hlast : L.getLast? = some [W 0]) :
    ∃ z : Fin (h + 1) → Σ m, LabelledTree m, L = concatWalk W (h + 1) z := by
  induction h generalizing L with
  | zero =>
    obtain ⟨m, x, rfl⟩ := exists_ancestralWalk_eq (W 0) hL (by simpa using hhead) hlast
    exact ⟨fun _ ↦ ⟨m, x⟩, by simp [concatWalk]⟩
  | succ h ih =>
    obtain ⟨M, L', rfl, hMc, hMh, hMl, hL'⟩ :=
      exists_eq_map_append_of_isChain ((List.range (h + 1)).map W) (W (h + 1)) [] hL
        (by rw [hhead, List.range_succ (n := h + 1), List.map_append, List.map_singleton]) hlast
        (by simp)
    obtain ⟨m, x, rfl⟩ := exists_ancestralWalk_eq (W (h + 1)) hMc hMh hMl
    have hne : L' ≠ [] := by rintro rfl; simp at hL'
    obtain ⟨z, rfl⟩ := ih (List.isChain_append.1 hL).2.1 hL'
      (by rwa [List.getLast?_append_of_ne_nil _ hne] at hlast)
    refine ⟨Fin.snoc (α := fun _ ↦ Σ m, LabelledTree m) z ⟨m, x⟩, ?_⟩
    have hz : (fun j : Fin (h + 1) ↦
        Fin.snoc (α := fun _ ↦ Σ m, LabelledTree m) z ⟨m, x⟩ j.castSucc) = z :=
      funext fun j ↦ Fin.snoc_castSucc _ _ _
    rw [concatWalk_succ (h := h + 1), hz, Fin.snoc_last, List.map_map, Function.comp_def]

/-- The explored trees, read off the walk of ancestral labels. -/
private theorem exploresAfter_iff {y : LabelledTree n} {z : Fin (h + 1) → Σ m, LabelledTree m} :
    y.ExploresAfter k z ↔ k ≤ 2 * n ∧ (y.visit k).1 = h ∧
      y.ancestralWalk.drop k = concatWalk (y.ancestorLabel k) (h + 1) z := by
  have hsum := sum_two_mul_add_one z
  -- The depths and labels of the visits of the concatenated walk.
  have hstate (j : Fin (h + 1)) {t : ℕ} (ht : t ≤ 2 * (z j).1) :
      ((concatWalk (y.ancestorLabel k) (h + 1) z).map fun s ↦ (s.length, s.getLast?))[
          ∑ l ∈ Ioi j, (2 * (z l).1 + 1) + t]? =
        some (j + ((z j).2.visit t).1 + 1, some (y.ancestorLabel k j + ((z j).2.visit t).2)) := by
    rw [List.getElem?_map, getElem?_concatWalk z j ht]
    simp [List.getLast?_append, length_ancestralWalk_getElem, getLast?_ancestralWalk_getElem,
      add_assoc]
  have hvisit {s : ℕ} (hs : k + s < 2 * n + 1) :
      ((y.ancestralWalk.drop k).map fun s ↦ (s.length, s.getLast?))[s]? =
        some ((y.visit (k + s)).1 + 1, some (y.visit (k + s)).2) := by
    rw [List.getElem?_map, List.getElem?_drop, List.getElem?_eq_getElem (by simpa using hs)]
    simp [length_ancestralWalk_getElem, getLast?_ancestralWalk_getElem]
  refine ⟨fun hy ↦ ?_, fun ⟨_, _, hL⟩ ↦ ?_⟩
  · have hadd := hy.add_eq
    have hh : (y.visit k).1 = h := by
      simpa [sum_Ioi_last] using congrArg Prod.fst (hy.visit_eq (Fin.last h) 0 (Nat.zero_le _))
    refine ⟨by omega, hh, eq_of_isChain_of_map_eq (y.isChain_ancestralWalk.drop _)
      (isChain_concatWalk (y.abs_ancestorLabel_add_one_sub_le_one k) z) ?_ ?_⟩
    · rw [head?_concatWalk, List.head?_drop, List.getElem?_eq_getElem (by simp; omega),
        ancestralWalk_getElem, hh]
    · refine List.ext_getElem? fun s ↦ ?_
      rcases lt_or_ge s (∑ j, (2 * (z j).1 + 1)) with hs | hs
      · obtain ⟨j, t, ht, rfl⟩ := exists_eq_sum_Ioi_add (fun j ↦ (z j).1) hs
        rw [hstate j ht, hvisit (by omega), ← add_assoc, hy.visit_eq j t ht]
      · rw [List.getElem?_eq_none (by simp; omega),
          List.getElem?_eq_none (by simpa [length_concatWalk] using hs)]
  · have hlen := congrArg List.length hL
    rw [List.length_drop, length_ancestralWalk, length_concatWalk, hsum] at hlen
    refine ⟨by omega, fun j t ht ↦ ?_⟩
    have hj := hstate j ht
    have hlt := (List.getElem?_eq_some_iff.1 hj).1
    rw [← hL] at hj hlt
    rw [hvisit (by simp at hlt; omega)] at hj
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.add_right_cancel_iff, ← add_assoc] at hj
    exact Prod.ext hj.1 hj.2

/-! ### The explored trees and the completions -/

namespace ExploresAfter

variable {y : LabelledTree n} {z z' : Fin (h + 1) → Σ m, LabelledTree m}

/-- At the time after which it explores `h + 1` trees, the walk is at depth `h`. -/
theorem visit_fst (hy : y.ExploresAfter k z) : (y.visit k).1 = h := (exploresAfter_iff.1 hy).2.1

/-- The explored trees are determined by the labelled tree and the time. -/
theorem unique (hy : y.ExploresAfter k z) (hy' : y.ExploresAfter k z') : z = z' :=
  concatWalk_injective <|
    (exploresAfter_iff.1 hy).2.2.symm.trans (exploresAfter_iff.1 hy').2.2

/-- A labelled tree is determined by its visits up to a time and the trees explored after this
time. -/
theorem eq_of_mem_visitAtom {y' : LabelledTree n} (hy : y.ExploresAfter k z)
    (hy' : y'.ExploresAfter k z) (h : y' ∈ visitAtom 0 k y) : y' = y := by
  obtain ⟨-, -, hL⟩ := exploresAfter_iff.1 hy
  obtain ⟨-, -, hL'⟩ := exploresAfter_iff.1 hy'
  refine ext_visit fun j hj ↦ ?_
  rcases le_or_gt j k with hjk | hjk
  · exact mem_visitAtom.1 h j ⟨j.zero_le, hjk⟩
  · rw [ancestorLabel_eq_of_mem_visitAtom (.inl h), ← hL, ← mem_visitAtom_two_mul_iff] at hL'
    exact mem_visitAtom.1 hL' j ⟨hjk.le, hj⟩

/-- The labels of a labelled tree at the visits from the time `k` on are the labels of the explored
trees, raised by the labels of the ancestors to which these trees are attached. -/
theorem forall_visit_iff (hy : y.ExploresAfter k z) (P : ℤ → Prop) :
    (∀ s, k ≤ s → s ≤ 2 * n → P (y.visit s).2) ↔
      ∀ j, ∀ u ∈ (z j).2.val.1.vertices, P (y.ancestorLabel k j + (z j).2.val.2 u) := by
  have hadd := hy.add_eq
  have hsum := sum_two_mul_add_one z
  simp only [fun j ↦ forall_mem_vertices_iff_forall_visit (z j).2 (P <| y.ancestorLabel k j + ·)]
  refine ⟨fun h j t ht ↦ ?_, fun h s hks hs ↦ ?_⟩
  · have := h (k + ∑ l ∈ Ioi j, (2 * (z l).1 + 1) + t) (by omega) (by
      have := hsum ▸ sum_le_univ_sum_of_nonneg (s := insert j (Ioi j))
        (f := fun l ↦ 2 * (z l).1 + 1) fun _ ↦ Nat.zero_le _
      rw [sum_insert (by simp)] at this
      omega)
    rwa [hy.visit_eq j t ht] at this
  · obtain ⟨j, t, ht, hj⟩ := exists_eq_sum_Ioi_add (fun j ↦ (z j).1) (s := s - k) (by omega)
    obtain rfl : s = k + ∑ l ∈ Ioi j, (2 * (z l).1 + 1) + t := by omega
    rw [hy.visit_eq j t ht]
    exact h j t ht

end ExploresAfter

/-- **The trees explored after a time.** After any time `k ≤ 2 * n`, at which it is at a vertex of
depth `h`, the depth-first walk around a labelled tree with `n` edges explores exactly one family of
`h + 1` labelled trees. -/
theorem existsUnique_exploresAfter (y : LabelledTree n) (hk : k ≤ 2 * n) (hh : (y.visit k).1 = h) :
    ∃! z : Fin (h + 1) → Σ m, LabelledTree m, y.ExploresAfter k z := by
  have hk' : k < y.ancestralWalk.length := by simpa using Nat.lt_succ_of_le hk
  obtain ⟨z, hz⟩ := exists_eq_concatWalk (W := y.ancestorLabel k) (h := h)
    (y.isChain_ancestralWalk.drop k)
    (by rw [List.head?_drop, List.getElem?_eq_getElem hk', ancestralWalk_getElem, hh])
    (by rw [List.getLast?_drop, ite_eq_right (by omega), getLast?_ancestralWalk,
      ancestorLabel_zero])
  have hy : y.ExploresAfter k z := exploresAfter_iff.2 ⟨hk, hh, hz⟩
  exact ⟨z, hy, fun z' hz' ↦ hz'.unique hy⟩

/-- At a time `k` the number of remaining steps exceeds the depth by twice the number of edges that
have not been visited. -/
theorem exists_add_visit_fst_add_two_mul_eq (y : LabelledTree n) (hk : k ≤ 2 * n) :
    ∃ r, k + (y.visit k).1 + 2 * r = 2 * n :=
  have ⟨_, hz, _⟩ := existsUnique_exploresAfter y hk rfl
  ⟨_, hz.add_eq⟩

/-- **Completions of the walk up to a time.** Let the depth-first walk around `x` be at a vertex of
depth `h` at the time `k`. For every family of `h + 1` labelled trees with the right total number of
edges, there is exactly one labelled tree whose walk agrees with that of `x` up to the time `k` and
explores this family after the time `k`. -/
theorem existsUnique_mem_visitAtom_exploresAfter (x : LabelledTree n)
    (hh : (x.visit k).1 = h) (z : Fin (h + 1) → Σ m, LabelledTree m)
    (hz : k + h + 2 * ∑ j, (z j).1 = 2 * n) :
    ∃! y : LabelledTree n, y ∈ visitAtom 0 k x ∧ y.ExploresAfter k z := by
  have hk : k ≤ 2 * n := by omega
  have hk' : k < x.ancestralWalk.length := by simpa using Nat.lt_succ_of_le hk
  have hsum := sum_two_mul_add_one z
  -- The concatenated walk starts at the state of the walk around `x` at the time `k`.
  obtain ⟨C, hC⟩ := List.head?_eq_some_iff.1 (head?_concatWalk (W := x.ancestorLabel k) z)
  have hxk : x.ancestralWalk[k] = (List.range (h + 1)).map (x.ancestorLabel k) := by
    rw [ancestralWalk_getElem, hh]
  rw [← hxk] at hC
  have hlen := congrArg List.length hC
  rw [length_concatWalk, List.length_cons] at hlen
  have hne : x.ancestralWalk.take (k + 1) ≠ [] := by simp [List.ne_nil_of_length_pos (hk'.pos)]
  have htake : x.ancestralWalk.take (k + 1) ++ C =
      x.ancestralWalk.take k ++ concatWalk (x.ancestorLabel k) (h + 1) z := by
    rw [hC, List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some, List.append_assoc,
      List.singleton_append]
  obtain ⟨y, hy, -⟩ := existsUnique_ancestralWalk_eq (n := n)
    (L := x.ancestralWalk.take (k + 1) ++ C)
    (by
      have h₁ := x.isChain_ancestralWalk.take (k + 1)
      have h₂ := isChain_concatWalk (x.abs_ancestorLabel_add_one_sub_le_one k) z
      rw [List.take_add_one, List.getElem?_eq_getElem hk'] at h₁ ⊢
      rw [hC, ← List.singleton_append] at h₂
      exact h₁.append_overlap h₂ (by simp))
    (by rw [List.head?_append_of_ne_nil _ hne, List.head?_take, ite_eq_right (by omega),
      head?_ancestralWalk])
    (by rw [htake, List.getLast?_append, getLast?_concatWalk, ancestorLabel_zero, Option.some_or])
    (by simp; omega)
  have hyx : y ∈ visitAtom 0 k x :=
    mem_visitAtom_zero_iff.2 (by rw [hy, List.take_left' (by simp; omega)])
  have hyz : y.ExploresAfter k z := by
    refine exploresAfter_iff.2 ⟨hk, ?_, ?_⟩
    · rw [mem_visitAtom.1 hyx k ⟨k.zero_le, le_rfl⟩, hh]
    · rw [ancestorLabel_eq_of_mem_visitAtom (.inl hyx), hy, htake,
        List.drop_left' (by simp; omega)]
  exact ⟨y, ⟨hyx, hyz⟩, fun y' hy' ↦ hyz.eq_of_mem_visitAtom hy'.2 <| mem_visitAtom.2 fun j hj ↦
    (mem_visitAtom.1 hy'.1 j hj).trans (mem_visitAtom.1 hyx j hj).symm⟩

/-- If the labels of a labelled tree are positive when started at the label `i`, then so are the
labels of the ancestors of the visited vertices. -/
theorem add_ancestorLabel_pos {x : LabelledTree n} (hx : x ∈ positive n i) (k j : ℕ) :
    0 < (i : ℤ) + x.ancestorLabel k j := by
  rw [ancestorLabel_def]
  exact mem_positive_iff.1 hx _ (take_mem_vertices (contourAddr_mem_vertices _ k) j)

/-- A completion of the walk up to the time `k` around a labelled tree with positive labels has
positive labels iff every tree explored after this time has positive labels, when started at the
label of the ancestor to which it is attached. -/
theorem ExploresAfter.mem_positive_iff {x y : LabelledTree n}
    {z : Fin (h + 1) → Σ m, LabelledTree m}
    (hy : y.ExploresAfter k z) (hx : x ∈ positive n i) (hyx : y ∈ visitAtom 0 k x) :
    y ∈ positive n i ↔
      ∀ j, (z j).2 ∈ positive (z j).1 ((i : ℤ) + x.ancestorLabel k j).toNat := by
  have hk := (exploresAfter_iff.1 hy).1
  have key := hy.forall_visit_iff (0 < (i : ℤ) + ·)
  rw [ancestorLabel_eq_of_mem_visitAtom (.inl hyx)] at key
  have hpos := add_ancestorLabel_pos hx k
  rw [LabelledTree.mem_positive_iff, forall_mem_vertices_iff_forall_visit y (0 < (i : ℤ) + ·)]
  rw [LabelledTree.mem_positive_iff, forall_mem_vertices_iff_forall_visit x (0 < (i : ℤ) + ·)] at hx
  simp only [LabelledTree.mem_positive_iff, Int.toNat_of_nonneg (hpos _).le, add_assoc, ← key]
  refine ⟨fun h s _ hs ↦ h s hs, fun h s hs ↦ ?_⟩
  rcases le_or_gt s k with hsk | hsk
  · rw [mem_visitAtom.1 hyx s ⟨s.zero_le, hsk⟩]
    exact hx s hs
  · exact h s hsk.le hs

end TauCeti.LabelledTree
