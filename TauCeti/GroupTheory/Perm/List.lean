/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.List.FinRange
import TauCeti.Data.List.OfFn

/-!
# Permutations as lists

A permutation of `Fin n` can be written in one-line notation as a list containing every element
of `Fin n` exactly once. This file packages that correspondence as an equivalence, and records
that the natural-valued one-line notation is a rearrangement of `[0, …, n - 1]` and that
composition with `Fin.revPerm` reverses the one-line notation.

## Main declarations

* `TauCeti.permutationWordEquiv`: permutations of `Fin n` correspond to the rearrangements of
  `List.finRange n`.
* `Equiv.Perm.ofFn_val_perm_range`: the list `[σ 0, …, σ (n - 1)]` of natural numbers is a
  permutation of `List.range n`.
* `Equiv.Perm.ofFn_mul_revPerm`: the one-line notation of `σ * Fin.revPerm` is that of `σ` read
  backwards.
-/

public section

/-- The one-line notation of a permutation of `Fin n`, read as a list of natural numbers, is a
permutation of `[0, …, n - 1]`. -/
theorem Equiv.Perm.ofFn_val_perm_range {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun i => (σ i : ℕ)).Perm (List.range n) := by
  simpa [List.ofFn_eq_map, Function.comp_def] using σ.map_finRange_perm.map Fin.val

/-- The one-line notation of `σ * Fin.revPerm` is that of `σ` read backwards. -/
theorem Equiv.Perm.ofFn_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    List.ofFn (σ * Fin.revPerm : Equiv.Perm (Fin n)) = (List.ofFn σ).reverse := by
  simp [List.reverse_ofFn, Function.comp_def]

namespace TauCeti

open List

/-- Permutations of `Fin n` correspond to lists containing every element of `Fin n` exactly
once, by writing a permutation in one-line notation. The inverse sends a list to the permutation
whose value at `i` is the `i`-th entry of the list. -/
def permutationWordEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {w : List (Fin n) // w.Perm (finRange n)} where
  toFun σ := ⟨ofFn σ, by simpa [List.ofFn_eq_map] using σ.map_finRange_perm⟩
  invFun w := (finCongr (w.property.length_eq.trans length_finRange).symm).trans
    ((w.property.nodup_iff.mpr (nodup_finRange n)).getEquivOfForallMemList w.val
      fun x => w.property.symm.subset (mem_finRange x))
  left_inv σ := by ext i; simp
  right_inv w := Subtype.ext <| List.ext_getElem (by simp [w.property.length_eq]) (by simp)

/-- The forward permutation-to-word equivalence is `List.ofFn`. -/
@[simp]
theorem permutationWordEquiv_apply_coe (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((permutationWordEquiv n σ : {w : List (Fin n) // w.Perm (finRange n)}) : List (Fin n)) =
      List.ofFn σ :=
  (rfl)

/-- The inverse word-to-permutation equivalence reads off the entries of the word. -/
@[simp]
theorem permutationWordEquiv_symm_apply (n : ℕ) (w : {w : List (Fin n) // w.Perm (finRange n)})
    (i : Fin n) :
    (permutationWordEquiv n).symm w i =
      w.val[i.val]'(by simp [w.property.length_eq]) :=
  (rfl)

end TauCeti
