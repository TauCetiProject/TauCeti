/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Stabilizer.Sift

/-!
# The sorted transversal check on numbered points

`TauCeti.sortedTransversalCheck` applies every group element of the lists `T i` to points. When the
elements are long words in some generators, evaluating it is expensive for the kernel, which
unfolds the product and the action of a generator at every letter. This file has the same check on
numbers: the points are numbered, the elements are given by codes, for instance by numbers that
encode words, and a function computes the number of the image of a point from the code and the
number of the point. For words this function can be `Nat.binaryWordImage` or
`Nat.digitsWordImage`.

## Main declarations

* `TauCeti.numberedTransversalCheck`: the sorted transversal check on numbers.
* `TauCeti.sortedTransversalCheck_of_numberedTransversalCheck`: it implies
  `TauCeti.sortedTransversalCheck` for the group elements with the given codes.
-/

public section

namespace TauCeti

variable {ω : Type*}

/-- The checks of `sortedTransversalCheck` on numbers: `W i` lists the codes of the elements of
level `i`, the number `ev w x` is the image of the number `x` under the element with code `w`, and
`b` gives the numbers of the points of the sequence. The body is exposed so that `decide` can run
the check in an importing module. -/
@[expose] def numberedTransversalCheck (ev : ω → ℕ → ℕ) (b : ℕ → ℕ) (W : ℕ → List ω) (k : ℕ) :
    Bool :=
  (List.range k).all fun i ↦ !(W i).isEmpty &&
    ((W i).all fun w ↦ (List.range i).all fun j ↦ Nat.beq (ev w (b j)) (b j)) &&
    decide ((W i).map (ev · (b i))).SortedLT

/-- The check on numbers succeeds exactly when every list is nonempty, its codes fix the numbers of
all earlier points, and the images of the number of the current point are strictly increasing. -/
@[simp]
theorem numberedTransversalCheck_eq_true_iff {ev : ω → ℕ → ℕ} {b : ℕ → ℕ} {W : ℕ → List ω}
    {k : ℕ} : numberedTransversalCheck ev b W k = true ↔ ∀ i < k, W i ≠ [] ∧
      (∀ w ∈ W i, ∀ j < i, ev w (b j) = b j) ∧ ((W i).map (ev · (b i))).SortedLT := by
  simp only [numberedTransversalCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, Nat.beq_eq, decide_eq_true_eq, and_assoc]

/-- **The sorted transversal check from the check on numbers.** Let `φ` number the points of a
group action in increasing order, and let `g w` be the group element with code `w`. If `ev w` is
the action of `g w` on the numbers, for the listed codes `w`, and the codes pass
`numberedTransversalCheck`, then the lists of group elements pass `sortedTransversalCheck`. -/
theorem sortedTransversalCheck_of_numberedTransversalCheck {G α : Type*} [Group G] [MulAction G α]
    [DecidableEq α] [Preorder α] [DecidableLT α] (φ : α ↪o ℕ) {g : ω → G} {ev : ω → ℕ → ℕ}
    {b : ℕ → α} {W : ℕ → List ω} {k : ℕ}
    (hev : ∀ i < k, ∀ w ∈ W i, ∀ x, φ (g w • x) = ev w (φ x))
    (h : numberedTransversalCheck ev (fun i ↦ φ (b i)) W k = true) :
    sortedTransversalCheck b (fun i ↦ (W i).map g) k = true := by
  refine sortedTransversalCheck_eq_true_iff.2 fun i hi ↦ ?_
  obtain ⟨hne, hfix, hsorted⟩ := numberedTransversalCheck_eq_true_iff.1 h i hi
  refine ⟨by simpa using hne, List.forall_mem_map.2 fun w hw j hj ↦ ?_, ?_⟩
  · exact φ.injective ((hev i hi w hw _).trans (hfix w hw j hj))
  · rw [List.sortedLT_iff_pairwise, List.pairwise_map] at hsorted
    rw [List.sortedLT_iff_pairwise, List.map_map, List.pairwise_map]
    refine hsorted.imp_of_mem fun {v w} hv hw hlt ↦ φ.lt_iff_lt.1 ?_
    rwa [Function.comp_apply, Function.comp_apply, hev i hi v hv, hev i hi w hw]

end TauCeti
