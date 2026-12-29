/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic

/-!
# Residues of an interval of natural numbers in `ZMod p`

## Main results

* `ZMod.card_image_natCast_Icc`: for `b < p`, the residues of `a, …, b` in `ZMod p` are
  `b + 1 - a` distinct elements.
-/

public section

open Finset

namespace ZMod

/-- For `b < p`, the residues of `a, …, b` in `ZMod p` are `b + 1 - a` distinct elements. -/
theorem card_image_natCast_Icc {p a b : ℕ} (hb : b < p) :
    #((Icc a b).image ((↑) : ℕ → ZMod p)) = b + 1 - a := by
  rw [card_image_of_injOn ((CharP.natCast_injOn_Iio (ZMod p) p).mono fun u hu ↦
    Set.mem_Iio.2 ((mem_Icc.1 (mem_coe.1 hu)).2.trans_lt hb)), Nat.card_Icc]

end ZMod
