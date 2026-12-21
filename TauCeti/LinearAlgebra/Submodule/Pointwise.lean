/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Pointwise scalar multiplication of submodules

The pointwise action of an integer on a submodule agrees with that of its absolute value.
-/

public section

open scoped Pointwise

namespace Submodule

/-- Taking the absolute value of a scalar does not change the scaled submodule. -/
theorem natAbs_smul_eq_smul {M : Type*} [AddCommGroup M] (a : ℤ) (P : Submodule ℤ M) :
    (a.natAbs : ℤ) • P = a • P := by
  obtain ⟨u, hu, habs⟩ := Int.exists_unit_of_abs a
  rw [habs, mul_smul, smul_eq_self_of_isUnit hu]

end Submodule
