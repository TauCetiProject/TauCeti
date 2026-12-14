/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Interval

/-!
# Counting nonempty proper subsets

`Fintype.card_finset_nonempty_ne_univ`: a finite type with `n` elements has `2 ^ n - 2`
nonempty proper subsets. These form the open interval `Finset.Ioo ∅ univ`, counted by
Mathlib's `Finset.card_Ioo_finset`.
-/

public section

namespace Fintype

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A finite type with `n` elements has `2 ^ n - 2` nonempty proper subsets. -/
theorem card_finset_nonempty_ne_univ :
    card {J : Finset α // J.Nonempty ∧ J ≠ Finset.univ} = 2 ^ card α - 2 := by
  have h := Finset.card_Ioo_finset (Finset.empty_subset (Finset.univ : Finset α))
  rw [Finset.card_empty, Nat.sub_zero, Finset.card_univ] at h
  rw [card_subtype, ← h]
  congr 1
  ext J
  simp [Finset.empty_ssubset, Finset.ssubset_univ_iff]

end Fintype
