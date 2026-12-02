/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import TauCeti.Algebra.Ring.NegOnePow

/-!
# Signs in characteristic two

Over a ring of characteristic two, `-1 = 1`, so every ground-ring sign `(-1) ^ e`
(`TauCeti.negOnePowCast`) acts trivially on modules
(`TauCeti.negOnePowCast_smul_eq_self_of_charTwo`). This removes the Koszul signs of graded
equations when they are read in characteristic two.

## Main results

* `TauCeti.negOnePowCast_smul_eq_self_of_charTwo`: in characteristic two, the signs act trivially.
-/

public section

namespace TauCeti

variable {R A : Type*} [Ring R] [CharP R 2] [AddCommGroup A] [Module R A]

/-- Over a ring of characteristic two, every ground-ring sign `(-1) ^ e` acts trivially on its
modules. -/
@[simp]
theorem negOnePowCast_smul_eq_self_of_charTwo (e : ℤ) (a : A) : negOnePowCast R e • a = a := by
  rw [← negOnePow_smul_eq_negOnePowCast_smul,
    negOnePow_smul_eq_self_of_neg_one_eq_one (CharTwo.neg_eq (1 : R))]

end TauCeti
