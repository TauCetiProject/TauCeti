/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.OfFn
public import TauCeti.Logic.Equiv.Fin.Basic

/-!
# The two blocks of `finSumFinRevEquiv` in a word

The equivalence `TauCeti.finSumFinRevEquiv` numbers a first block of `p` indices in order and a
second block of `q` indices in reverse order. The list of a tuple is the list of its first block,
followed by the reversed list of its second block (`List.ofFn_eq_append_finSumFinRevEquiv`).
-/

public section

namespace List

variable {α : Type*} {n : ℕ}

/-- Split a word of length `n = p + q` into the two blocks of `TauCeti.finSumFinRevEquiv`: the first
`p` letters in order, and then the last `q` letters, which the equivalence numbers in reverse
order. -/
theorem ofFn_eq_append_finSumFinRevEquiv {p q : ℕ} (hpq : p + q = n) (w : Fin n → α) :
    ofFn w = ofFn (fun i ↦ w (TauCeti.finSumFinRevEquiv p q n hpq (.inl i))) ++
      ofFn fun i : Fin q ↦ w (TauCeti.finSumFinRevEquiv p q n hpq (.inr i.rev)) := by
  subst hpq
  rw [ofFn_add]
  refine congrArg₂ _ (congrArg _ (funext fun i ↦ congrArg w (Fin.ext ?_)))
    (congrArg _ (funext fun i ↦ congrArg w (Fin.ext ?_)))
  · rw [TauCeti.finSumFinRevEquiv_inl_val, Fin.val_castLE]
  · rw [TauCeti.finSumFinRevEquiv_inr_val, Fin.val_natAdd, Fin.val_rev]
    omega

end List
