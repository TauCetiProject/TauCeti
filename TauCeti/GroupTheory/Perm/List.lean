/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.NodupEquivFin

/-!
# Permutations as lists

A permutation of `Fin n` can be written in one-line notation as a list containing every element
of `Fin n` exactly once. This file packages that correspondence as an equivalence. It also
characterizes chains in a list without repetitions using predecessors in the cyclic permutation
`List.formPerm`.
-/

public section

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

namespace List

variable {α : Type*} [DecidableEq α] {r : α → α → Prop} {a : α} {l : List α}

/-- In a list without repetitions, consecutive entries are related exactly when the
predecessor of each nonfirst entry in the associated cyclic permutation is related to that entry
by `r`. -/
theorem Nodup.isChain_iff_forall_formPerm_inv (hl : (a :: l).Nodup) :
    (a :: l).IsChain r ↔ ∀ x ∈ a :: l, x ≠ a → r ((a :: l).formPerm⁻¹ x) x := by
  rw [isChain_iff_getElem]
  constructor
  · intro h x hx hxa
    obtain ⟨i, hi, rfl⟩ := getElem_of_mem hx
    cases i with
    | zero => simp at hxa
    | succ i =>
      have hp := formPerm_apply_lt_getElem (a :: l) hl i hi
      simpa only [← hp, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h i hi
  · intro h i hi
    have hne : (a :: l)[i + 1] ≠ a := by
      intro heq
      have := hl.getElem_inj_iff.mp (heq.trans (getElem_cons_zero a l (by simp)).symm)
      omega
    have hp := formPerm_apply_lt_getElem (a :: l) hl i hi
    simpa only [← hp, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using
      h (a :: l)[i + 1] (getElem_mem _) hne

end List

namespace Equiv.Perm

/-- For a permutation cyclic on the whole type, forming a permutation from its cycle list
recovers the original permutation. This also holds on a singleton, where the list is empty. -/
theorem IsCycleOn.formPerm_toList {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    (hσ : σ.IsCycleOn _root_.Set.univ) (k : α) : (σ.toList k).formPerm = σ := by
  rw [Perm.formPerm_toList]
  exact Equiv.ext fun x => (hσ.2 (_root_.Set.mem_univ k) (_root_.Set.mem_univ x)).cycleOf_apply

end Equiv.Perm
