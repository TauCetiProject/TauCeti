/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas

/-!
# Common denominators

Finitely many rationals have a common positive denominator: some `D > 0` makes every `D * w i`
an integer (`Rat.exists_pos_forall_mul_eq_intCast`). The product of the denominators works.
-/

public section

open Finset

namespace Rat

/-- A common denominator: for finitely many rationals `w i` there is `D > 0` with every `D * w i`
an integer. -/
theorem exists_pos_forall_mul_eq_intCast {ι : Type*} [Finite ι] (w : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = D * w i := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (w i).den, prod_pos fun i _ ↦ (w i).den_pos, fun i ↦
    ⟨(∏ j ∈ univ.erase i, ((w j).den : ℤ)) * (w i).num, ?_⟩⟩
  rw [← mul_prod_erase univ (fun j ↦ (w j).den) (mem_univ i)]
  push_cast
  rw [mul_comm ((w i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

end Rat
