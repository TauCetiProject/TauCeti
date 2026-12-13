/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Ring.Subsemiring.Pointwise

/-!
# Pointwise conjugation actions on subsemirings

Conjugation by integer powers of a unit normalizing a subsemiring preserves membership in the
subsemiring.
-/

public section

open scoped Pointwise
open ConjAct

namespace Subsemiring

variable {B : Type*} [Semiring B] (C : Subsemiring B) {x : Bˣ}

/-- Conjugation by any integer power of a normalizing unit preserves the subsemiring. -/
theorem zpow_mul_mul_zpow_neg_mem_of_toConjAct_smul_eq (hx : toConjAct x • C = C) (i : ℤ)
    {b : B} (hb : b ∈ C) : (↑(x ^ i) : B) * b * ↑(x ^ (-i)) ∈ C := by
  have h := (MulAction.stabilizer (ConjAct Bˣ) C).zpow_mem hx i
  have hi : toConjAct (x ^ i) • C = C := by
    simpa only [← map_zpow, MulAction.mem_stabilizer_iff] using h
  simpa only [hi, units_smul_def, ofConjAct_toConjAct, zpow_neg] using
    smul_mem_pointwise_smul (toConjAct (x ^ i)) b C hb

end Subsemiring
