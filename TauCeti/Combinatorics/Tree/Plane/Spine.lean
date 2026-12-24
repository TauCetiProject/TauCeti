/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Cutset
public import TauCeti.MeasureTheory.MeasurableSpace.List
import Mathlib.Data.Fin.Tuple.Take

/-!
# Degree functions with a distinguished spine

A sequence `s : ℕ → ℕ × ℕ` of *spine steps* `s n = (k, j)` describes an infinite line of descent
from the root: the spine vertex at depth `n` has `k` children, and the next spine vertex is the
`j`-th of them. Its vertices have the Ulam–Harris addresses `TauCeti.spineAddress s n`. Replacing
the values of a degree function `f : List ℕ → ℕ` along this line by the numbers of children
prescribed by `s` gives the degree function `TauCeti.spinalDegrees s f`. With random size-biased
steps and an independent offspring field `f`, the tree `prune (spinalDegrees s f)` is Kesten's
tree.

## Main definitions

* `TauCeti.spineAddress s n`: the address `[j₀, …, jₙ₋₁]` of the spine vertex at depth `n`.
* `TauCeti.spinalDegrees s f`: the degree function equal to `(s n).1` at the spine vertex at
  depth `n` and to `f` at every other address.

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
* `TauCeti.measurable_spineAddress` and `TauCeti.measurable_spinalDegrees`: `spineAddress s n`
  depends measurably on `s`, and `spinalDegrees s f` on `(s, f)`.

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

end TauCeti
