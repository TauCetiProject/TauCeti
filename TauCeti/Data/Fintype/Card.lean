/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Powers of the cardinality of a finite type

For a finite type `α` with `q` elements, `q ^ d ≠ 0` when `α` is nonempty, and `q - 1 ≠ 0` and
`q ^ d - 1 ≠ 0` (for `d ≠ 0`) when `α` is nontrivial, as for the order `q` of a finite field.

## Main results

* `Fintype.card_pow_ne_zero`: `q ^ d ≠ 0` for a nonempty finite type with `q` elements.
* `Fintype.card_sub_one_ne_zero`, `Fintype.card_pow_sub_one_ne_zero`: `q - 1 ≠ 0`, and
  `q ^ d - 1 ≠ 0` for `d ≠ 0`, for a nontrivial finite type with `q` elements.
-/

public section

namespace Fintype

variable (α : Type*) [Fintype α]

/-- A nonempty finite type `α` with `q` elements has `q ^ d ≠ 0`. -/
theorem card_pow_ne_zero [Nonempty α] (d : ℕ) : card α ^ d ≠ 0 :=
  (Nat.pow_pos card_pos).ne'

/-- A nontrivial finite type `α` with `q` elements, such as a finite field, has `q - 1 ≠ 0`. -/
theorem card_sub_one_ne_zero [Nontrivial α] : card α - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt one_lt_card

/-- A nontrivial finite type `α` with `q` elements, such as a finite field, has `q ^ d - 1 ≠ 0`
for `d ≠ 0`. -/
theorem card_pow_sub_one_ne_zero [Nontrivial α] {d : ℕ} (hd : d ≠ 0) : card α ^ d - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hd one_lt_card)

end Fintype
