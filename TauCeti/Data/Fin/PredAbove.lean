/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
import TauCeti.Data.Fin.SuccAbove

/-!
# The collapsed fibre of `Fin.predAbove`

The map `p.predAbove : Fin (n + 1) → Fin n` identifies the adjacent indices `p.castSucc` and
`p.succ` with each other and nothing else. `Fin.predAbove_eq_iff_of_lt` and
`Fin.predAbove_eq_iff_of_gt` give its fibres away from `p`; this file gives the fibre over `p`.

## Main results

* `Fin.predAbove_eq_self_iff`: the preimages of `p` under `p.predAbove` are `p.castSucc` and
  `p.succ`.
-/

public section

namespace Fin

/-- The index `p` has exactly the two preimages `p.castSucc` and `p.succ` under `p.predAbove`. -/
theorem predAbove_eq_self_iff {n : ℕ} {p : Fin n} {x : Fin (n + 1)} :
    p.predAbove x = p ↔ x = p.castSucc ∨ x = p.succ := by
  simp only [Fin.ext_iff, val_predAbove, val_castSucc, val_succ]
  split_ifs <;> omega

end Fin
