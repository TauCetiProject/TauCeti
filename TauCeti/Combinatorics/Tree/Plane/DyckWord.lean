/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import TauCeti.Combinatorics.Tree.Plane.Contour
import Mathlib.Data.Int.Order.Units
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Plane trees and Dyck words

The depth-first walk around a plane tree crosses every edge twice. Writing an up step `U` for each
crossing away from the root and a down step `D` for each crossing back gives a Dyck word,
`TauCeti.PlaneTree.toDyckWord`, whose semilength is the number of edges of the tree. The contour
of the tree is the walk with these steps. The word of a tree depends only on the forest of the
subtrees at the children of the root: a forest with trees `t₁, …, tᵣ` has the word
`U w₁ D ⋯ U wᵣ D`, where `wᵢ` is the word of `tᵢ`. This is `TauCeti.PlaneForest.toDyckWord`.

When there is only one label, both maps are bijective. The inverse map `DyckWord.toPlaneForest` is
the first-return decomposition: a nonempty Dyck word is `U p D q` for unique Dyck words `p` and
`q`, and its forest is the tree with the forest of `p` above its root, followed by the forest of
`q`. The recursion, and the proof that it is a right inverse, follow Mathlib's `DyckWord.toTree`
and `DyckWord.ofTree_toTree`, which treat binary trees.

## Main definitions

* `TauCeti.PlaneTree.dyckSteps` and `TauCeti.PlaneForest.dyckSteps`: the lists of steps.
* `TauCeti.PlaneTree.toDyckWord` and `TauCeti.PlaneForest.toDyckWord`: the same steps as a Dyck
  word.
* `DyckWord.toPlaneForest`: the plane forest of a Dyck word.
* `TauCeti.PlaneForest.equivDyckWord` and `TauCeti.PlaneTree.equivDyckWord`: unlabelled plane
  forests, and unlabelled plane trees, are in bijection with Dyck words.

## Main results

* `TauCeti.PlaneTree.semilength_toDyckWord_add_one` and
  `TauCeti.PlaneForest.semilength_toDyckWord`: the word of a tree with `n + 1` vertices, or of a
  forest with `n` vertices, has semilength `n`.
* `TauCeti.PlaneTree.contour_getD_add_count_D`: after `i` steps the contour is at the height given
  by the number of steps `U` minus the number of steps `D`.
* `TauCeti.PlaneTree.contour_getD_mod_two`: for `i ≤ 2 * (t.size - 1)`, after `i` steps the contour
  is at a height of the parity of `i`.
* `TauCeti.PlaneTree.exists_contour_getD_eq_iff`: the contours of the trees with `n + 1` vertices
  are the nonnegative walks of length `2 * n` with steps `1` and `-1` that start and end at `0`.
* `TauCeti.PlaneTree.bijOn_sum_image_contour`: partial sums map the vectors of `2 * n + 1` signs
  whose partial sums are nonnegative, except for the last one, which is `-1`, bijectively onto these
  contours.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249, for the
  contour of a plane tree and its steps.
* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Mathematics
  Proceedings 15 (2012), 155–211, arXiv:1101.4856v2, Proposition 2.2, p. 6: the contour is a
  bijection from plane trees onto Dyck paths.
-/

public section

open DyckStep

namespace TauCeti

variable {α : Type*}

/-! ### The steps of the walk -/

mutual
/-- The steps of the depth-first walk around a plane tree: `U` along an edge away from the root,
and `D` along an edge back towards it. -/
def PlaneTree.dyckSteps : PlaneTree α → List DyckStep
  | .node _ ts => PlaneForest.dyckSteps ts
/-- The steps of the depth-first walk around the tree whose root has the trees of the forest as
subtrees at its children: for each tree, a step `U` to its root, the steps around it, and a step
`D` back. -/
def PlaneForest.dyckSteps : PlaneForest α → List DyckStep
  | [] => []
  | t :: ts => U :: t.dyckSteps ++ D :: PlaneForest.dyckSteps ts
end

@[simp] theorem PlaneTree.dyckSteps_node (a : α) (ts : PlaneForest α) :
    (node a ts).dyckSteps = PlaneForest.dyckSteps ts := by
  rw [PlaneTree.dyckSteps]

namespace PlaneForest

@[simp] theorem dyckSteps_nil : dyckSteps ([] : PlaneForest α) = [] := by
  rw [dyckSteps]

@[simp] theorem dyckSteps_cons (t : PlaneTree α) (f : PlaneForest α) :
    dyckSteps (t :: f) = U :: t.dyckSteps ++ D :: dyckSteps f := by
  rw [dyckSteps]

/-- The steps of a concatenation of forests are those of the first forest followed by those of the
second. -/
@[simp] theorem dyckSteps_append (f g : PlaneForest α) :
    dyckSteps (f ++ g) = dyckSteps f ++ dyckSteps g := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

end PlaneForest

/-- The walk around a tree with one vertex has no steps. -/
@[simp] theorem PlaneTree.dyckSteps_leaf (a : α) : (leaf a).dyckSteps = [] := by
  simp [leaf_def]

/-! ### The Dyck word of a tree or forest -/

mutual
/-- The Dyck word of a plane tree: the steps of the depth-first walk around it. -/
def PlaneTree.toDyckWord : PlaneTree α → DyckWord
  | .node _ ts => PlaneForest.toDyckWord ts
/-- The Dyck word of a plane forest: the steps of the depth-first walk around the tree whose root
has the trees of the forest as subtrees at its children. -/
def PlaneForest.toDyckWord : PlaneForest α → DyckWord
  | [] => 0
  | t :: ts => t.toDyckWord.nest + PlaneForest.toDyckWord ts
end

/-- The Dyck word of a tree is that of the forest of the subtrees at the children of its root. -/
@[simp] theorem PlaneTree.toDyckWord_node (a : α) (ts : PlaneForest α) :
    (node a ts).toDyckWord = PlaneForest.toDyckWord ts := by
  rw [PlaneTree.toDyckWord]

namespace PlaneForest

@[simp] theorem toDyckWord_nil : toDyckWord ([] : PlaneForest α) = 0 := by
  rw [toDyckWord]

/-- The Dyck word of a nonempty forest is `U w D` followed by the word of the remaining trees,
where `w` is the word of the first tree. -/
@[simp] theorem toDyckWord_cons (t : PlaneTree α) (f : PlaneForest α) :
    toDyckWord (t :: f) = t.toDyckWord.nest + toDyckWord f := by
  rw [toDyckWord]

/-- The Dyck word of a concatenation of forests is the sum of their Dyck words. -/
@[simp] theorem toDyckWord_append (f g : PlaneForest α) :
    toDyckWord (f ++ g) = toDyckWord f + toDyckWord g := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih, add_assoc]

end PlaneForest

/-- The Dyck word of a tree with one vertex is empty. -/
@[simp] theorem PlaneTree.toDyckWord_leaf (a : α) : (leaf a).toDyckWord = 0 := by
  simp [leaf_def]

mutual
/-- The letters of the Dyck word of a tree are the steps of the walk around it. -/
@[simp] theorem PlaneTree.toList_toDyckWord :
    ∀ t : PlaneTree α, t.toDyckWord.toList = t.dyckSteps
  | .node _ ts => by simpa using PlaneForest.toList_toDyckWord ts
/-- The letters of the Dyck word of a forest are its steps. -/
@[simp] theorem PlaneForest.toList_toDyckWord :
    ∀ f : PlaneForest α, f.toDyckWord.toList = f.dyckSteps
  | [] => by simp [DyckWord.toList_eq_nil]
  | t :: ts => by simp [PlaneTree.toList_toDyckWord t, PlaneForest.toList_toDyckWord ts]
end

mutual
/-- The semilength of the Dyck word of a tree, its number of edges, is one less than its number of
vertices. -/
@[simp] theorem PlaneTree.semilength_toDyckWord_add_one :
    ∀ t : PlaneTree α, t.toDyckWord.semilength + 1 = t.size
  | .node a ts => by
    rw [PlaneTree.toDyckWord_node, PlaneForest.semilength_toDyckWord ts, PlaneTree.size_node,
      PlaneForest.size_def, Nat.add_comm]
/-- The semilength of the Dyck word of a forest is its number of vertices. -/
@[simp] theorem PlaneForest.semilength_toDyckWord :
    ∀ f : PlaneForest α, f.toDyckWord.semilength = f.size
  | [] => by simp
  | t :: ts => by
    simp [PlaneTree.semilength_toDyckWord_add_one t, PlaneForest.semilength_toDyckWord ts]
end

/-- The walk around a tree with `n` vertices has `2 * (n - 1)` steps. -/
@[simp] theorem PlaneTree.length_dyckSteps (t : PlaneTree α) :
    t.dyckSteps.length = 2 * (t.size - 1) := by
  rw [← toList_toDyckWord, ← DyckWord.two_mul_semilength_eq_length,
    ← semilength_toDyckWord_add_one, Nat.add_sub_cancel]

/-- A forest with `n` vertices has `2 * n` steps: two for the edge below each vertex, when a root is
added below its trees. -/
@[simp] theorem PlaneForest.length_dyckSteps (f : PlaneForest α) :
    f.dyckSteps.length = 2 * f.size := by
  rw [← toList_toDyckWord, ← DyckWord.two_mul_semilength_eq_length, semilength_toDyckWord]

/-! ### The contour as the walk of the steps -/

mutual
/-- **The contour is the walk of the steps**: after `i` steps it is at the height given by the
number of steps `U` minus the number of steps `D`. Past the end of the contour, which is at height
zero, the height is read as zero. -/
theorem PlaneTree.contour_getD_add_count_D : ∀ (t : PlaneTree α) (i : ℕ),
    t.contour.getD i 0 + (t.dyckSteps.take i).count D = (t.dyckSteps.take i).count U
  | .node _ ts, i => by
    simpa using PlaneForest.zero_cons_flatMap_contour_getD_add_count_D ts i
private theorem PlaneForest.zero_cons_flatMap_contour_getD_add_count_D :
    ∀ (f : PlaneForest α) (i : ℕ),
      (0 :: f.flatMap fun t ↦ t.contour.map Nat.succ ++ [0]).getD i 0 +
        (f.dyckSteps.take i).count D = (f.dyckSteps.take i).count U
  | [], i => by cases i <;> simp
  | t :: ts, 0 => by simp
  | t :: ts, i + 1 => by
    have hlen : t.contour.length = t.dyckSteps.length + 1 := by
      have := t.size_pos
      rw [PlaneTree.length_contour, PlaneTree.length_dyckSteps]
      omega
    rw [List.getD_cons_succ, List.flatMap_cons, List.append_assoc, List.singleton_append,
      PlaneForest.dyckSteps_cons]
    rcases Nat.lt_or_ge i t.contour.length with hi | hi
    · -- The walk is around the first tree, at one more than the height in that tree.
      have ht := PlaneTree.contour_getD_add_count_D t i
      have hget : (t.contour.map Nat.succ ++
          0 :: ts.flatMap fun s : PlaneTree α ↦ s.contour.map Nat.succ ++ [0]).getD i 0 =
            t.contour.getD i 0 + 1 := by
        rw [List.getD_append _ _ _ _ (by simpa using hi),
          List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
          List.getD_eq_getElem _ _ hi]
      rw [hget, List.cons_append, List.take_succ_cons, List.take_append_of_le_length (by omega)]
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : U ≠ D)]
      omega
    · -- The walk has returned from the first tree, whose steps `U` and `D` balance.
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      have hts := PlaneForest.zero_cons_flatMap_contour_getD_add_count_D ts k
      have ht : t.dyckSteps.count U = t.dyckSteps.count D := by
        rw [← PlaneTree.toList_toDyckWord, t.toDyckWord.count_U_eq_count_D]
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.add_sub_cancel_left,
        show t.contour.length + k + 1 = (U :: t.dyckSteps).length + (k + 1) by
          rw [List.length_cons]; omega,
        List.take_length_add_append, List.take_succ_cons]
      simp only [List.count_append, List.count_cons_self, List.count_cons_of_ne (by decide : U ≠ D),
        List.count_cons_of_ne (by decide : D ≠ U)]
      omega
end

/-- After `i` steps, the contour of a plane tree is at a height of the same parity as `i`, for each
of the times `i ≤ 2 * (t.size - 1)` of the walk. -/
theorem PlaneTree.contour_getD_mod_two (t : PlaneTree α) {i : ℕ} (hi : i ≤ 2 * (t.size - 1)) :
    t.contour.getD i 0 % 2 = i % 2 := by
  have hlen : (t.dyckSteps.take i).count U + (t.dyckSteps.take i).count D = i := by
    rw [List.count_U_add_count_D, List.length_take, length_dyckSteps, min_eq_left hi]
  have := t.contour_getD_add_count_D i
  omega

/-! ### The inverse map -/

end TauCeti

namespace DyckWord

open TauCeti

variable {α : Type*}

/-- The plane forest of a Dyck word, with every label equal to `default`. The empty word gives the
empty forest. A nonempty word is `U v D w` for unique Dyck words `v` and `w`; it gives the tree
with the forest of `v` above its root, followed by the forest of `w`. -/
def toPlaneForest [Inhabited α] (p : DyckWord) : PlaneForest α :=
  if p = 0 then [] else .node default p.insidePart.toPlaneForest :: p.outsidePart.toPlaneForest
termination_by p.semilength
decreasing_by exacts [semilength_insidePart_lt ‹_›, semilength_outsidePart_lt ‹_›]

@[simp] theorem toPlaneForest_zero [Inhabited α] :
    (0 : DyckWord).toPlaneForest = ([] : PlaneForest α) := by
  rw [toPlaneForest, ite_eq_left rfl]

/-- The first-return equation for the forest of a nonempty Dyck word. -/
theorem toPlaneForest_of_ne_zero [Inhabited α] {p : DyckWord} (h : p ≠ 0) :
    p.toPlaneForest = (.node default p.insidePart.toPlaneForest :: p.outsidePart.toPlaneForest :
      PlaneForest α) := by
  rw [toPlaneForest, ite_eq_right h]

/-- The forest of `U p D` has one tree, with the forest of `p` above its root. -/
@[simp] theorem toPlaneForest_nest [Inhabited α] (p : DyckWord) :
    p.nest.toPlaneForest = ([.node default p.toPlaneForest] : PlaneForest α) := by
  rw [toPlaneForest_of_ne_zero nest_ne_zero]
  simp

/-- The forest of a sum of Dyck words is the concatenation of their forests. -/
@[simp] theorem toPlaneForest_add [Inhabited α] (p q : DyckWord) :
    (p + q).toPlaneForest = (p.toPlaneForest ++ q.toPlaneForest : PlaneForest α) := by
  by_cases h : p = 0
  · simp [h]
  · rw [toPlaneForest_of_ne_zero (p := p + q) (by simp [h]), insidePart_add h, outsidePart_add h,
      toPlaneForest_add p.outsidePart q, toPlaneForest_of_ne_zero h, List.cons_append]
termination_by p.semilength
decreasing_by exact semilength_outsidePart_lt h

/-- The forest of a Dyck word has that word. -/
@[simp] theorem toDyckWord_toPlaneForest [Inhabited α] (p : DyckWord) :
    (p.toPlaneForest : PlaneForest α).toDyckWord = p := by
  by_cases h : p = 0
  · simp [h]
  · rw [toPlaneForest_of_ne_zero h, PlaneForest.toDyckWord_cons, PlaneTree.toDyckWord_node,
      toDyckWord_toPlaneForest p.insidePart, toDyckWord_toPlaneForest p.outsidePart,
      nest_insidePart_add_outsidePart h]
termination_by p.semilength
decreasing_by exacts [semilength_insidePart_lt h, semilength_outsidePart_lt h]

end DyckWord

namespace TauCeti

variable {α : Type*}

mutual
/-- An unlabelled tree is recovered from its Dyck word. -/
@[simp] theorem PlaneTree.node_toPlaneForest_toDyckWord [Unique α] :
    ∀ t : PlaneTree α, .node default t.toDyckWord.toPlaneForest = t
  | .node a ts => by
    rw [PlaneTree.toDyckWord_node, PlaneForest.toPlaneForest_toDyckWord ts, Unique.default_eq a]
/-- An unlabelled forest is recovered from its Dyck word. -/
@[simp] theorem PlaneForest.toPlaneForest_toDyckWord [Unique α] :
    ∀ f : PlaneForest α, f.toDyckWord.toPlaneForest = f
  | [] => by simp
  | t :: ts => by
    rw [PlaneForest.toDyckWord_cons, DyckWord.toPlaneForest_add, DyckWord.toPlaneForest_nest,
      PlaneTree.node_toPlaneForest_toDyckWord t, PlaneForest.toPlaneForest_toDyckWord ts,
      List.singleton_append]
end

/-- **Unlabelled plane forests are in bijection with Dyck words.** Concatenation of forests is
addition of Dyck words (`TauCeti.PlaneForest.toDyckWord_append`). -/
def PlaneForest.equivDyckWord [Unique α] : PlaneForest α ≃ DyckWord where
  toFun f := f.toDyckWord
  invFun p := p.toPlaneForest
  left_inv f := f.toPlaneForest_toDyckWord
  right_inv p := p.toDyckWord_toPlaneForest

@[simp] theorem PlaneForest.equivDyckWord_apply [Unique α] (f : PlaneForest α) :
    PlaneForest.equivDyckWord f = f.toDyckWord := (rfl)

@[simp] theorem PlaneForest.equivDyckWord_symm_apply [Unique α] (p : DyckWord) :
    PlaneForest.equivDyckWord.symm p = (p.toPlaneForest : PlaneForest α) := (rfl)

/-- **Unlabelled plane trees are in bijection with Dyck words**: a tree is sent to the steps of
the depth-first walk around it. -/
def PlaneTree.equivDyckWord [Unique α] : PlaneTree α ≃ DyckWord where
  toFun t := t.toDyckWord
  invFun p := .node default p.toPlaneForest
  left_inv t := t.node_toPlaneForest_toDyckWord
  right_inv p := by simp

@[simp] theorem PlaneTree.equivDyckWord_apply [Unique α] (t : PlaneTree α) :
    PlaneTree.equivDyckWord t = t.toDyckWord := (rfl)

@[simp] theorem PlaneTree.equivDyckWord_symm_apply [Unique α] (p : DyckWord) :
    PlaneTree.equivDyckWord.symm p = (node default p.toPlaneForest : PlaneTree α) := (rfl)

/-- **The contours of plane trees are the Dyck paths.** The numbers `S 0, …, S (2 * n)` are the
contour of a plane tree with `n + 1` vertices exactly when they start and end at `0`, have
increments `1` and `-1`, and are nonnegative. The labels play no role, but there must be one. -/
theorem PlaneTree.exists_contour_getD_eq_iff [Nonempty α] {n : ℕ} {S : ℕ → ℤ} :
    (∃ t : PlaneTree α, t.size = n + 1 ∧ ∀ k ≤ 2 * n, (t.contour.getD k 0 : ℤ) = S k) ↔
      S 0 = 0 ∧ (∀ k < 2 * n, |S (k + 1) - S k| = 1) ∧ (∀ k ≤ 2 * n, 0 ≤ S k) ∧
        S (2 * n) = 0 := by
  inhabit α
  have hcontour (t : PlaneTree α) (k : ℕ) : (t.contour.getD k 0 : ℤ) =
      (t.toDyckWord.toList.take k).count U - (t.toDyckWord.toList.take k).count D := by
    rw [toList_toDyckWord, ← t.contour_getD_add_count_D k, Nat.cast_add, add_sub_cancel_right]
  rw [← DyckWord.exists_count_sub_count_eq_iff]
  constructor
  · rintro ⟨t, ht, hS⟩
    exact ⟨t.toDyckWord, Nat.succ_injective (t.semilength_toDyckWord_add_one.trans ht),
      fun k hk ↦ (hcontour t k).symm.trans (hS k hk)⟩
  · rintro ⟨p, rfl, hS⟩
    have hp : (node default p.toPlaneForest : PlaneTree α).toDyckWord = p := by simp
    refine ⟨node default p.toPlaneForest, by rw [← semilength_toDyckWord_add_one, hp],
      fun k hk ↦ ?_⟩
    rw [hcontour, hp, hS k hk]

/-- A walk with steps `1` and `-1` that is nonnegative before the time `2 * n + 1` and at `-1` at
this time is at `0` at the time `2 * n`, and its last step is `-1`. -/
private theorem sum_filter_val_lt_eq_zero_and_last {n : ℕ} {v : Fin (2 * n + 1) → ℤ}
    (hunit : ∀ i, IsUnit (v i)) (hnonneg : ∀ k < 2 * n + 1, 0 ≤ ∑ i with i.val < k, v i)
    (hend : ∑ i, v i = -1) : ∑ i with i.val < 2 * n, v i = 0 ∧ v (Fin.last _) = -1 := by
  have h0 := hnonneg (2 * n) (Nat.lt_succ_self _)
  have h1 := Int.isUnit_iff.1 (hunit (Fin.last _))
  rw [Fin.sum_univ_eq_sum_filter_val_lt_add_last] at hend
  omega

/-- **Contours of plane trees and their steps.** Send a vector of `2 * n + 1` steps to its partial
sums at the times `0, …, 2 * n`. This is a bijection from the vectors of steps `1` and `-1` whose
partial sums are nonnegative before the time `2 * n + 1` and equal to `-1` at that time, onto the
contours of the plane trees with `n + 1` vertices. The last step of such a vector is `-1`. -/
theorem PlaneTree.bijOn_sum_image_contour [Nonempty α] (n : ℕ) :
    Set.BijOn (fun (v : Fin (2 * n + 1) → ℤ) (j : Fin (2 * n + 1)) ↦ ∑ i with i.val < j.val, v i)
      {v | (∀ i, IsUnit (v i)) ∧
        (∀ k < 2 * n + 1, 0 ≤ ∑ i with i.val < k, v i) ∧ ∑ i, v i = -1}
      ((fun (t : PlaneTree α) (j : Fin (2 * n + 1)) ↦ (t.contour.getD j 0 : ℤ)) ''
        {t | t.size = n + 1}) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hunit, hnonneg, hend⟩
    obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ k, S k = ∑ i with i.val < k, v i := ⟨_, fun _ ↦ rfl⟩
    have hstep (k : ℕ) (hk : k < 2 * n) : |S (k + 1) - S k| = 1 := by
      rw [hS, hS, Fin.sum_filter_val_lt_succ v (hk.trans (Nat.lt_succ_self _)),
        add_sub_cancel_left, Int.isUnit_iff_abs_eq.1 (hunit _)]
    obtain ⟨t, ht, htS⟩ := (exists_contour_getD_eq_iff (α := α)).2 ⟨by simp [hS], hstep,
      fun k hk ↦ (hnonneg k (Nat.lt_succ_of_le hk)).trans_eq (hS k).symm,
      (hS _).trans (sum_filter_val_lt_eq_zero_and_last hunit hnonneg hend).1⟩
    exact ⟨t, ht, funext fun j ↦ (htS j (Nat.le_of_lt_succ j.isLt)).trans (hS j)⟩
  · rintro v ⟨hv, hv', hv''⟩ w ⟨hw, hw', hw''⟩ hvw
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [(sum_filter_val_lt_eq_zero_and_last hv hv' hv'').2,
        (sum_filter_val_lt_eq_zero_and_last hw hw' hw'').2]
    · have h := congrFun hvw i.succ
      have h' := congrFun hvw i.castSucc
      simp only [Fin.val_succ, Fin.val_castSucc] at h h'
      have hi : i.val < 2 * n + 1 := i.castSucc.isLt
      rw [Fin.sum_filter_val_lt_succ v hi, Fin.sum_filter_val_lt_succ w hi, h'] at h
      exact add_left_cancel h
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S : ℕ → ℤ, ∀ k, (t.contour.getD k 0 : ℤ) = S k := ⟨_, fun _ ↦ rfl⟩
    obtain ⟨h0, hstep, hnonneg, hend⟩ := exists_contour_getD_eq_iff.1 ⟨t, ht, fun k _ ↦ hS k⟩
    set v : Fin (2 * n + 1) → ℤ := fun i ↦ if i.val < 2 * n then S (i + 1) - S i else -1 with hv
    have hpath (k : ℕ) (hk : k ≤ 2 * n) : ∑ i with i.val < k, v i = S k := by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        rw [Fin.sum_filter_val_lt_succ v (by omega), ih (by omega), hv]
        simp [Nat.lt_of_succ_le hk]
    refine ⟨v, ⟨fun i ↦ ?_, fun k hk ↦ ?_, ?_⟩, funext fun j ↦
      (hpath j (Nat.le_of_lt_succ j.isLt)).trans (hS j).symm⟩
    · by_cases hi : i.val < 2 * n
      · simpa [hv, hi, Int.isUnit_iff_abs_eq] using hstep i hi
      · simp [hv, hi]
    · rw [hpath k (Nat.le_of_lt_succ hk)]
      exact hnonneg k (Nat.le_of_lt_succ hk)
    · rw [Fin.sum_univ_eq_sum_filter_val_lt_add_last, hpath _ le_rfl, hend]
      simp [hv]

end TauCeti
