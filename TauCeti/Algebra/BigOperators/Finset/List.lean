/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Preimage
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Sums over finite sets of words

A sum over a finite set of nonempty words splits according to the first letter of the words.

## Main results

* `TauCeti.sum_eq_sum_sum_preimage_cons`: a sum over a finite set `P` of nonempty words is the
  sum, over each letter `i`, of the sum over the words `v` with `i :: v ∈ P`.
-/

public section

open Finset

namespace TauCeti

variable {ι M : Type*}

/-- A sum over a finite set of nonempty words splits according to the first letter of the words:
the words beginning with `i` are the words `i :: v` with `v` in the preimage of the set under
`List.cons i`. -/
theorem sum_eq_sum_sum_preimage_cons [Fintype ι] [AddCommMonoid M]
    {P : Finset (List ι)} (hnil : [] ∉ P) (g : List ι → M) :
    ∑ w ∈ P, g w = ∑ i, ∑ v ∈ P.preimage (List.cons i) List.cons_injective.injOn, g (i :: v) := by
  rw [← sum_sigma univ _ fun x : (_ : ι) × List ι ↦ g (x.1 :: x.2)]
  refine (sum_bij (fun x _ ↦ x.1 :: x.2) (fun x hx ↦ by simpa using hx) (fun x _ y _ h ↦ ?_)
    (fun w hw ↦ ?_) fun _ _ ↦ rfl).symm
  · simpa [Sigma.ext_iff] using h
  · obtain ⟨i, v, rfl⟩ := List.exists_cons_of_ne_nil (ne_of_mem_of_not_mem hw hnil)
    exact ⟨⟨i, v⟩, by simpa using hw, rfl⟩

end TauCeti
