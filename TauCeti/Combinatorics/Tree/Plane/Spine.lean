/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Cutset
public import TauCeti.MeasureTheory.MeasurableSpace.List
import Mathlib.Data.Fin.Tuple.Take
import TauCeti.MeasureTheory.MeasurableSpace.Eval

/-!
# Degree functions with a distinguished spine

A sequence `s : ℕ → ℕ × ℕ` of *spine steps* `s n = (k, j)` describes an infinite line of descent
from the root: the spine vertex at depth `n` has `k` children, and the next spine vertex is the
`j`-th of them. Its vertices have the Ulam–Harris addresses `TauCeti.spineAddress s n`. Replacing
the values of a degree function `f : List ℕ → ℕ` along this line by the numbers of children
prescribed by `s` gives the degree function `TauCeti.spinalDegrees s f`. With random size-biased
steps and an independent offspring field `f`, the tree `prune (spinalDegrees s f)` is Kesten's
tree.

Every address `u` either belongs to the spine or leaves it once: `u = spineAddress s n ++ j :: v`,
where the letter `j` is not the position `(s n).2` of the next spine vertex. The tree
`TauCeti.spineGraft s B` is the spine with the tree `B (n, j)` attached at each child
`j ≠ (s n).2`, `1 ≤ j ≤ (s n).1`, of the spine vertices that are reached from the root.

## Main definitions

* `TauCeti.spineAddress s n`: the address `[j₀, …, jₙ₋₁]` of the spine vertex at depth `n`.
* `TauCeti.spinalDegrees s f`: the degree function equal to `(s n).1` at the spine vertex at
  depth `n` and to `f` at every other address.
* `TauCeti.spineExit s u`: the place where the address `u` leaves the spine.
* `TauCeti.spineGraft s B`: the tree with the spine `s` in which the subtree at the child `j` of the
  spine vertex at depth `n` is `B (n, j)`, unless this child is the next spine vertex.

## Main statements

* `TauCeti.isAddress_spinalDegrees_spineAddress_iff`: the spine vertex at depth `n` is reached from
  the root exactly when each of the first `n` steps `(k, j)` satisfies `1 ≤ j ≤ k`.
* `TauCeti.forall_spinalDegrees_eq_and_spineAddress_eq_iff`: let `S` be a finite set of addresses
  that contains the proper prefixes of `v` and no address extending `v`. The event that
  `spinalDegrees s f` has prescribed values on `S` and that the spine passes through `v` is a
  cylinder: it prescribes the first `v.length` spine steps, and the values of `f` at the members of
  `S` that are not prefixes of `v`.
* `TauCeti.LocallyFiniteTree.foldl_child_prune_spinalDegrees`: at an address off the spine that is
  reached from the root, the subtree of the tree of `spinalDegrees s f` is the tree of the values of
  `f` below this address.
* `TauCeti.eq_spineGraft_iff`: when every step `(k, j)` satisfies `1 ≤ j ≤ k`, the tree
  `spineGraft s B` is characterized by its degrees along the spine and its subtrees off the spine.
* `TauCeti.spineGraft_prune`: when the trees `B (n, j)` are prunings of degree functions,
  `spineGraft s B` is the tree of `spinalDegrees s f` for the field `f` that reads them at the
  place where an address leaves the spine.
* `TauCeti.measurable_spineAddress`, `TauCeti.measurable_spinalDegrees` and
  `TauCeti.measurable_spineGraft`: `spineAddress s n` depends measurably on `s`,
  `spinalDegrees s f` on `(s, f)`, and `spineGraft s B` on `(s, B)`.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, Definition 2.10 and Lemma 2.11, p. 11.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), §5.
-/

public section

namespace TauCeti

variable {s : ℕ → ℕ × ℕ} {f : List ℕ → ℕ} {n : ℕ}

/-! ### The spine -/

/-- The address `[j₀, …, jₙ₋₁]` of the spine vertex at depth `n`, where `jᵢ = (s i).2` is the
position of the spine vertex at depth `i + 1` among the children of the one at depth `i`. -/
def spineAddress (s : ℕ → ℕ × ℕ) (n : ℕ) : List ℕ := List.ofFn fun i : Fin n ↦ (s i).2

/-- Unfolding `TauCeti.spineAddress`. -/
theorem spineAddress_def (s : ℕ → ℕ × ℕ) (n : ℕ) :
    spineAddress s n = List.ofFn fun i : Fin n ↦ (s i).2 :=
  (rfl)

/-- The spine starts at the root. -/
@[simp] theorem spineAddress_zero (s : ℕ → ℕ × ℕ) : spineAddress s 0 = [] := by
  simp [spineAddress_def]

/-- The spine vertex at depth `n + 1` is the child number `(s n).2` of the one at depth `n`. -/
theorem spineAddress_succ (s : ℕ → ℕ × ℕ) (n : ℕ) :
    spineAddress s (n + 1) = spineAddress s n ++ [(s n).2] := by
  simp [spineAddress_def, List.ofFn_succ_last, -List.ofFn_succ]

/-- The spine vertex at depth `n + 1` is reached through the child number `(s 0).2` of the root, and
then along the spine of the remaining steps. -/
theorem spineAddress_succ_eq_cons (s : ℕ → ℕ × ℕ) (n : ℕ) :
    spineAddress s (n + 1) = (s 0).2 :: spineAddress (fun i ↦ s (i + 1)) n := by
  simp [spineAddress_def, List.ofFn_succ]

/-- The spine vertex at depth `n` depends only on the positions prescribed by the first `n`
steps. -/
theorem spineAddress_congr {s' : ℕ → ℕ × ℕ} (h : ∀ i < n, (s i).2 = (s' i).2) :
    spineAddress s n = spineAddress s' n := by
  simp only [spineAddress_def]
  exact congrArg List.ofFn (funext fun i ↦ h i i.isLt)

/-- The spine vertex `spineAddress s n` has depth `n`. -/
@[simp] theorem length_spineAddress (s : ℕ → ℕ × ℕ) (n : ℕ) : (spineAddress s n).length = n := by
  simp [spineAddress_def]

/-- The ancestor at depth `i ≤ n` of the spine vertex at depth `n` is the spine vertex at
depth `i`. -/
@[simp] theorem take_spineAddress (s : ℕ → ℕ × ℕ) {i n : ℕ} (hi : i ≤ n) :
    (spineAddress s n).take i = spineAddress s i := by
  rw [spineAddress_def, spineAddress_def]
  exact (Fin.ofFn_take_eq_take_ofFn hi fun j : Fin n ↦ (s j).2).symm

/-- The spine passes through `v` at depth `n` exactly when `v` has length `n` and its letters are
the positions prescribed by the first `n` steps. -/
theorem spineAddress_eq_iff {v : List ℕ} :
    spineAddress s n = v ↔ v.length = n ∧ ∀ i < n, (s i).2 = v.getD i 0 := by
  constructor
  · rintro rfl
    refine ⟨length_spineAddress s n, fun i hi ↦ ?_⟩
    simp [spineAddress_def, hi]
  · rintro ⟨rfl, hv⟩
    refine List.ext_getElem (length_spineAddress s _) fun i hi hi' ↦ ?_
    simpa [spineAddress_def, hi'] using hv i hi'

/-! ### Degrees along the spine -/

/-- The degree function `f` with its values along the spine replaced by the numbers of children
prescribed by the spine steps: the spine vertex at depth `n` gets the value `(s n).1`, and every
other address `u` keeps the value `f u`. -/
def spinalDegrees (s : ℕ → ℕ × ℕ) (f : List ℕ → ℕ) (u : List ℕ) : ℕ :=
  if u = spineAddress s u.length then (s u.length).1 else f u

/-- Unfolding `TauCeti.spinalDegrees`. -/
theorem spinalDegrees_apply (s : ℕ → ℕ × ℕ) (f : List ℕ → ℕ) (u : List ℕ) :
    spinalDegrees s f u = if u = spineAddress s u.length then (s u.length).1 else f u :=
  (rfl)

/-- The spine vertex at depth `n` has the number of children prescribed by the step `s n`. -/
@[simp] theorem spinalDegrees_spineAddress (s : ℕ → ℕ × ℕ) (f : List ℕ → ℕ) (n : ℕ) :
    spinalDegrees s f (spineAddress s n) = (s n).1 := by
  simp [spinalDegrees_apply]

/-- Off the spine, `spinalDegrees s f` is `f`. -/
@[simp] theorem spinalDegrees_of_ne {u : List ℕ} (hu : u ≠ spineAddress s u.length) :
    spinalDegrees s f u = f u := by
  simp [spinalDegrees_apply, hu]

/-- The root is the first spine vertex: it has the number of children prescribed by `s 0`. -/
@[simp] theorem spinalDegrees_nil (s : ℕ → ℕ × ℕ) (f : List ℕ → ℕ) :
    spinalDegrees s f [] = (s 0).1 := by
  simp [spinalDegrees_apply]

/-- The spine vertex at depth `n` is reached from the root exactly when, at each earlier step
`(k, j)`, the position `j` of the next spine vertex is one of `1, …, k`. -/
theorem isAddress_spinalDegrees_spineAddress_iff :
    IsAddress (spinalDegrees s f) (spineAddress s n) ↔
      ∀ i < n, 1 ≤ (s i).2 ∧ (s i).2 ≤ (s i).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [spineAddress_succ, isAddress_append_singleton, ih, spinalDegrees_spineAddress,
      Nat.forall_lt_succ_right]

/-- Let `S` be a set of addresses that contains the proper prefixes of `v` and no address extending
`v`. The degree function `spinalDegrees s f` agrees with `d` on `S` and the spine passes through `v`
exactly when each of the first `v.length` spine steps gives the value of `d` at the corresponding
prefix of `v` and the next letter of `v`, and `f` agrees with `d` at the members of `S` that are not
prefixes of `v`. For finite `S` this event is therefore a cylinder. -/
theorem forall_spinalDegrees_eq_and_spineAddress_eq_iff {S : Set (List ℕ)} {d : List ℕ → ℕ}
    {v : List ℕ} (hv : ∀ i < v.length, v.take i ∈ S) (hS : ∀ u ∈ S, ¬v <+: u) :
    (∀ u ∈ S, spinalDegrees s f u = d u) ∧ spineAddress s v.length = v ↔
      (∀ i < v.length, s i = (d (v.take i), v.getD i 0)) ∧ ∀ u ∈ S, ¬u <+: v → f u = d u := by
  -- if the spine passes through `v`, its members in `S` are the prefixes of `v` in `S`
  have hspine (h : spineAddress s v.length = v) {u : List ℕ} (hu : u ∈ S) :
      u = spineAddress s u.length ↔ u <+: v := by
    rcases le_or_gt u.length v.length with hlen | hlen
    · rw [List.prefix_iff_eq_take, ← h, take_spineAddress s (by simpa using hlen)]
    · refine iff_of_false (fun hus ↦ hS u hu ?_) fun huv ↦ hlen.not_ge huv.length_le
      rw [← h, hus, ← take_spineAddress s hlen.le]
      exact List.take_prefix _ _
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨fun i hi ↦ Prod.ext ?_ ((spineAddress_eq_iff.1 h).2 i hi), fun u hu huv ↦ ?_⟩
    · rw [← hd _ (hv i hi), ← h, take_spineAddress s (by simpa using hi.le),
        spinalDegrees_spineAddress]
    · rw [← hd u hu, spinalDegrees_of_ne (mt (hspine h hu).1 huv)]
  · rintro ⟨hs, hf⟩
    have h : spineAddress s v.length = v := spineAddress_eq_iff.2 ⟨rfl, fun i hi ↦ by rw [hs i hi]⟩
    refine ⟨fun u hu ↦ ?_, h⟩
    by_cases huv : u <+: v
    · have hlen : u.length < v.length := huv.length_le.lt_of_ne fun hl ↦
        hS u hu (huv.eq_of_length hl ▸ List.prefix_rfl)
      rw [spinalDegrees_apply, ite_eq_left ((hspine h hu).2 huv), hs _ hlen,
        ← List.prefix_iff_eq_take.1 huv]
    · rw [spinalDegrees_of_ne (mt (hspine h hu).1 huv), hf u hu huv]

namespace LocallyFiniteTree

/-- The spine is a ray of a tree exactly when all its terms are vertices of the tree. -/
theorem isRay_spineAddress_iff {T : LocallyFiniteTree} :
    T.IsRay (spineAddress s) ↔ ∀ n, T.IsVertex (spineAddress s n) :=
  ⟨fun h ↦ h.isVertex, fun h ↦ isRay_iff.2
    ⟨spineAddress_zero s, fun n ↦ ⟨h (n + 1), _, spineAddress_succ s n⟩⟩⟩

/-- Off the spine, the subtree of the tree of `spinalDegrees s f` at an address `u` that is reached
from the root is the tree of the values of `f` below `u`. -/
theorem foldl_child_prune_spinalDegrees {u : List ℕ} (hu : IsAddress (spinalDegrees s f) u)
    (hus : u ≠ spineAddress s u.length) :
    u.foldl child (prune (spinalDegrees s f)) = prune fun v ↦ f (u ++ v) := by
  rw [foldl_child_prune hu]
  congr 1
  funext v
  refine spinalDegrees_of_ne fun h ↦ hus ?_
  -- the prefix of length `u.length` of a spine vertex is a spine vertex
  simpa [take_spineAddress s (Nat.le_add_right u.length v.length)]
    using congrArg (List.take u.length) h

end LocallyFiniteTree

/-! ### Leaving the spine -/

/-- An address belongs to the spine or leaves it: in the second case it starts with a spine vertex
followed by a letter that is not the position of the next spine vertex. -/
theorem exists_eq_spineAddress_or_exists_eq_append_cons (s : ℕ → ℕ × ℕ) (u : List ℕ) :
    (∃ n, u = spineAddress s n) ∨
      ∃ n j v, j ≠ (s n).2 ∧ u = spineAddress s n ++ j :: v := by
  induction u using List.reverseRecOn with
  | nil => exact .inl ⟨0, by simp⟩
  | append_singleton u i ih =>
    rcases ih with ⟨n, rfl⟩ | ⟨n, j, v, hj, rfl⟩
    · by_cases hi : i = (s n).2
      · exact .inl ⟨n + 1, by rw [spineAddress_succ, hi]⟩
      · exact .inr ⟨n, i, [], hi, rfl⟩
    · exact .inr ⟨n, j, v ++ [i], hj, by simp⟩

/-- The place where an address leaves the spine. For `u = spineAddress s n ++ j :: v`, where `j` is
not the position of the next spine vertex, it is `((n, j), v)`: the address `u` leaves the spine at
depth `n`, through the child `j`, and continues with `v`. For the spine vertex at depth `n` it is
`((n, (s n).2), [])`, a value that no address off the spine takes. -/
def spineExit (s : ℕ → ℕ × ℕ) : List ℕ → (ℕ × ℕ) × List ℕ
  | [] => ((0, (s 0).2), [])
  | j :: u =>
    if j = (s 0).2 then
      let q := spineExit (fun n ↦ s (n + 1)) u
      ((q.1.1 + 1, q.1.2), q.2)
    else ((0, j), u)

/-- The root is the spine vertex at depth `0`. -/
@[simp] theorem spineExit_nil (s : ℕ → ℕ × ℕ) : spineExit s [] = ((0, (s 0).2), []) := by
  rw [spineExit]

/-- The address `j :: u` leaves the spine at the root if `j` is not the position of the next spine
vertex, and otherwise one level below the place where `u` leaves the spine of the remaining
steps. -/
theorem spineExit_cons (s : ℕ → ℕ × ℕ) (j : ℕ) (u : List ℕ) :
    spineExit s (j :: u) =
      if j = (s 0).2 then
        (((spineExit (fun n ↦ s (n + 1)) u).1.1 + 1, (spineExit (fun n ↦ s (n + 1)) u).1.2),
          (spineExit (fun n ↦ s (n + 1)) u).2)
      else ((0, j), u) := by
  rw [spineExit]

/-- The value of `spineExit s` at the spine vertex at depth `n`. -/
@[simp] theorem spineExit_spineAddress (s : ℕ → ℕ × ℕ) (n : ℕ) :
    spineExit s (spineAddress s n) = ((n, (s n).2), []) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => simp [spineAddress_succ_eq_cons, spineExit_cons, ih]

/-- An address that leaves the spine at depth `n` through the child `j` has the exit `(n, j)`,
followed by the rest of the address. -/
@[simp] theorem spineExit_spineAddress_append_cons {j : ℕ} (hj : j ≠ (s n).2) (u : List ℕ) :
    spineExit s (spineAddress s n ++ j :: u) = ((n, j), u) := by
  induction n generalizing s with
  | zero => simp [spineExit_cons, hj]
  | succ n ih => simp [spineAddress_succ_eq_cons, spineExit_cons, ih (s := fun i ↦ s (i + 1)) hj]

/-- An address is determined by the place where it leaves the spine. -/
theorem spineExit_injective (s : ℕ → ℕ × ℕ) : Function.Injective (spineExit s) := by
  -- The address is recovered from its exit `p`.
  refine Function.LeftInverse.injective (g := fun p ↦ if p.1.2 = (s p.1.1).2
    then spineAddress s p.1.1 else spineAddress s p.1.1 ++ p.1.2 :: p.2) fun u ↦ ?_
  rcases exists_eq_spineAddress_or_exists_eq_append_cons s u with ⟨n, rfl⟩ | ⟨n, j, v, hj, rfl⟩
  · simp
  · simp [hj]

/-- At an address that leaves the spine, `spinalDegrees s f` is `f`. -/
@[simp] theorem spinalDegrees_spineAddress_append_cons {j : ℕ} (hj : j ≠ (s n).2) (u : List ℕ) :
    spinalDegrees s f (spineAddress s n ++ j :: u) = f (spineAddress s n ++ j :: u) := by
  refine spinalDegrees_of_ne fun h ↦ ?_
  -- Such an address leaves the spine at depth `n`, and a spine vertex at its own depth.
  simpa [hj] using congrArg (fun v ↦ (spineExit s v).1.1) h

/-! ### Grafting trees along a spine -/

/-- The tree with the spine `s` and the trees `B` attached to it: the spine vertex at depth `n` has
`(s n).1` children, and the subtree at its child `j ≠ (s n).2` is `B (n, j)`, for
`1 ≤ j ≤ (s n).1`. The other trees `B (n, j)` are not used. If the step at depth `n` does not
satisfy `1 ≤ (s n).2 ≤ (s n).1`, the spine stops there. -/
def spineGraft (s : ℕ → ℕ × ℕ) (B : ℕ × ℕ → LocallyFiniteTree) : LocallyFiniteTree :=
  prune (spinalDegrees s fun u ↦ (B (spineExit s u).1).val (spineExit s u).2)

variable {B : ℕ × ℕ → LocallyFiniteTree}

/-- Unfolding `TauCeti.spineGraft`. -/
theorem spineGraft_def (s : ℕ → ℕ × ℕ) (B : ℕ × ℕ → LocallyFiniteTree) :
    spineGraft s B =
      prune (spinalDegrees s fun u ↦ (B (spineExit s u).1).val (spineExit s u).2) :=
  (rfl)

/-- Grafting the prunings of the degree functions `g (p, ·)` along the spine gives the tree of the
degree function that reads `g` at the place where an address leaves the spine. -/
theorem spineGraft_prune (s : ℕ → ℕ × ℕ) (g : (ℕ × ℕ) × List ℕ → ℕ) :
    spineGraft s (fun p ↦ prune fun u ↦ g (p, u)) =
      prune (spinalDegrees s fun u ↦ g (spineExit s u)) := by
  rw [spineGraft_def, eq_comm, prune_eq_prune_iff]
  intro u hu
  rcases exists_eq_spineAddress_or_exists_eq_append_cons s u with ⟨n, rfl⟩ | ⟨n, j, v, hj, rfl⟩
  · simp
  · rw [List.append_cons, isAddress_append] at hu
    have hv : IsAddress (fun w ↦ g ((n, j), w)) v := by simpa [hj] using hu.2
    simp [hj, hv]

namespace LocallyFiniteTree

/-- The spine vertex at depth `n` is a vertex of `spineGraft s B` exactly when each earlier step
`(k, j)` satisfies `1 ≤ j ≤ k`. -/
@[simp] theorem isVertex_spineGraft_spineAddress_iff :
    (spineGraft s B).IsVertex (spineAddress s n) ↔ ∀ i < n, 1 ≤ (s i).2 ∧ (s i).2 ≤ (s i).1 := by
  rw [spineGraft_def, isVertex_prune, isAddress_spinalDegrees_spineAddress_iff]

/-- The root of `spineGraft s B` has the number of children prescribed by the first step. -/
@[simp] theorem rootDegree_spineGraft (s : ℕ → ℕ × ℕ) (B : ℕ × ℕ → LocallyFiniteTree) :
    (spineGraft s B).rootDegree = (s 0).1 := by
  simp [spineGraft_def]

end LocallyFiniteTree

open LocallyFiniteTree

/-- In `spineGraft s B`, a spine vertex that is reached from the root has the number of children
prescribed by its step. -/
@[simp] theorem val_spineGraft_spineAddress (hs : ∀ i < n, 1 ≤ (s i).2 ∧ (s i).2 ≤ (s i).1) :
    (spineGraft s B).val (spineAddress s n) = (s n).1 := by
  rw [spineGraft_def, val_prune_apply, ite_eq_left (isAddress_spinalDegrees_spineAddress_iff.2 hs),
    spinalDegrees_spineAddress]

/-- In `spineGraft s B`, the subtree at a child `j` of a spine vertex is the attached tree
`B (n, j)`, when the spine vertex is reached from the root and `j` is not the next spine vertex. -/
theorem foldl_child_spineGraft (hs : ∀ i < n, 1 ≤ (s i).2 ∧ (s i).2 ≤ (s i).1) {j : ℕ}
    (hj : 1 ≤ j ∧ j ≤ (s n).1) (hjs : j ≠ (s n).2) :
    (spineAddress s n ++ [j]).foldl child (spineGraft s B) = B (n, j) := by
  rw [spineGraft_def, foldl_child_prune]
  · simp [hjs]
  · simpa [isAddress_spinalDegrees_spineAddress_iff, hj] using hs

/-- `TauCeti.foldl_child_spineGraft` with the hypotheses and the address expressed through steps `q`
that agree with those of `s` up to depth `n`. -/
theorem foldl_child_spineGraft_of_forall_eq {q : ℕ → ℕ × ℕ} (hsq : ∀ i ≤ n, s i = q i)
    (hq : ∀ i < n, 1 ≤ (q i).2 ∧ (q i).2 ≤ (q i).1) {j : ℕ} (hj : 1 ≤ j ∧ j ≤ (q n).1)
    (hjq : j ≠ (q n).2) :
    (spineAddress q n ++ [j]).foldl child (spineGraft s B) = B (n, j) := by
  have hn := hsq n le_rfl
  rw [← spineAddress_congr fun i hi ↦ congrArg Prod.snd (hsq i hi.le)]
  exact foldl_child_spineGraft (fun i hi ↦ by simpa only [hsq i hi.le] using hq i hi)
    (by simpa only [hn] using hj) (by simpa only [hn] using hjq)

/-- **Decomposition along a spine.** Let every step `(k, j)` satisfy `1 ≤ j ≤ k`. A tree is
`spineGraft s B` exactly when, for every `n`, its spine vertex at depth `n` has `(s n).1` children
and its subtree at every child `j ≠ (s n).2` of this vertex is `B (n, j)`. -/
theorem eq_spineGraft_iff (hs : ∀ n, 1 ≤ (s n).2 ∧ (s n).2 ≤ (s n).1) {T : LocallyFiniteTree} :
    T = spineGraft s B ↔ (∀ n, T.val (spineAddress s n) = (s n).1) ∧
      ∀ n j, 1 ≤ j → j ≤ (s n).1 → j ≠ (s n).2 →
        (spineAddress s n ++ [j]).foldl child T = B (n, j) := by
  constructor
  · rintro rfl
    exact ⟨fun n ↦ val_spineGraft_spineAddress fun i _ ↦ hs i,
      fun n j h1 h2 hj ↦ foldl_child_spineGraft (fun i _ ↦ hs i) ⟨h1, h2⟩ hj⟩
  · rintro ⟨hT, hB⟩
    ext u
    -- It suffices to compare the degrees at the vertices of `T`.
    refine (val_eq_of_forall_prefix_val_eq fun w _ hw ↦ ?_).symm
    rcases exists_eq_spineAddress_or_exists_eq_append_cons s w with ⟨n, rfl⟩ | ⟨n, j, v, hj, rfl⟩
    · rw [hT, val_spineGraft_spineAddress fun i _ ↦ hs i]
    · rw [List.append_cons] at hw ⊢
      have h : 1 ≤ j ∧ j ≤ (s n).1 := by
        simpa only [hT] using (isVertex_append_singleton.1 hw.of_append).2
      rw [← val_foldl_child_apply, ← val_foldl_child_apply, hB n j h.1 h.2 hj,
        foldl_child_spineGraft (fun i _ ↦ hs i) h hj]

/-! ### Measurability -/

/-- The address of the spine vertex at depth `n` depends measurably on the spine steps. -/
@[fun_prop]
theorem measurable_spineAddress (n : ℕ) :
    Measurable fun s : ℕ → ℕ × ℕ ↦ spineAddress s n := by
  simp only [spineAddress_def]
  exact measurable_list_ofFn.comp (by fun_prop)

/-- The event that the spine passes through `v` at depth `n` is measurable. -/
theorem measurableSet_setOf_spineAddress_eq (n : ℕ) (v : List ℕ) :
    MeasurableSet {s : ℕ → ℕ × ℕ | spineAddress s n = v} :=
  measurable_spineAddress n (measurableSet_singleton v)

/-- The degree function with a distinguished spine depends measurably on the spine steps and on the
degree function off the spine. -/
@[fun_prop]
theorem measurable_spinalDegrees :
    Measurable fun x : (ℕ → ℕ × ℕ) × (List ℕ → ℕ) ↦ spinalDegrees x.1 x.2 := by
  refine measurable_pi_iff.2 fun u ↦ ?_
  simp only [spinalDegrees_apply, eq_comm (a := u)]
  exact Measurable.ite (measurable_fst (measurableSet_setOf_spineAddress_eq u.length u))
    (by fun_prop) (by fun_prop)

/-- The place where a fixed address leaves the spine depends measurably on the spine steps. -/
@[fun_prop]
theorem measurable_spineExit (u : List ℕ) :
    Measurable fun s : ℕ → ℕ × ℕ ↦ spineExit s u := by
  induction u with
  | nil => simp only [spineExit_nil]; fun_prop
  | cons j u ih =>
    simp only [spineExit_cons]
    have hj : MeasurableSet {s : ℕ → ℕ × ℕ | j = (s 0).2} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have h : Measurable fun s : ℕ → ℕ × ℕ ↦ spineExit (fun n ↦ s (n + 1)) u :=
      ih.comp (g := fun s ↦ spineExit s u) (by fun_prop)
    exact Measurable.ite hj (by fun_prop) (by fun_prop)

/-- Reading a family `g`, with values in any measurable space, at the place where an address leaves
the spine depends measurably on the spine steps and on the family. -/
theorem measurable_apply_spineExit {α : Type*} [MeasurableSpace α] :
    Measurable fun (x : (ℕ → ℕ × ℕ) × ((ℕ × ℕ) × List ℕ → α)) (u : List ℕ) ↦
      x.2 (spineExit x.1 u) :=
  measurable_pi_iff.2 fun u ↦
    measurable_snd.eval_index ((measurable_spineExit u).comp measurable_fst)

/-- The tree `spineGraft s B` depends measurably on the spine steps and on the attached trees. -/
@[fun_prop]
theorem measurable_spineGraft :
    Measurable fun x : (ℕ → ℕ × ℕ) × (ℕ × ℕ → LocallyFiniteTree) ↦ spineGraft x.1 x.2 := by
  simp only [spineGraft_def]
  have hval : Measurable fun (B : ℕ × ℕ → LocallyFiniteTree) (q : (ℕ × ℕ) × List ℕ) ↦
      (B q.1).val q.2 :=
    measurable_pi_iff.2 fun q ↦
      (measurable_pi_apply q.2).comp (measurable_subtypeVal.comp (measurable_pi_apply q.1))
  exact measurable_prune.comp (measurable_spinalDegrees.comp (measurable_fst.prodMk
    (measurable_apply_spineExit.comp (measurable_fst.prodMk (hval.comp measurable_snd)))))

end TauCeti
