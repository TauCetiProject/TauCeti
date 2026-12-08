/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Free action of units on nonzero vectors of a torsion-free module

The units of a ring without zero divisors act freely on the nonzero vectors of a torsion-free
module, Mathlib's `Units.nonZeroSubMul` (`Units.isCancelSMul_nonZero`): `a • v = b • v` with
`v ≠ 0` forces `a = b`. This covers the units of a division ring acting on the nonzero vectors of
any module, and requires only `[AddCommMonoid V]` since a module over a ring is canonically an
additive commutative group (`Module.addCommMonoidToAddCommGroup`).
-/

public section

namespace Units

variable {R V : Type*} [Ring R] [IsCancelMulZero R] [AddCommMonoid V] [Module R V]
  [Module.IsTorsionFree R V]

/-- The units of a ring without zero divisors act freely on the nonzero vectors of a torsion-free
module, for instance the units of a division ring on the nonzero vectors of any module. This
adapts Mathlib's `smul_left_injective` to `[AddCommMonoid V]` via
`Module.addCommMonoidToAddCommGroup`. -/
instance isCancelSMul_nonZero : IsCancelSMul Rˣ {v : V // v ≠ 0} where
  right_cancel' a b v h := by
    let := Module.addCommMonoidToAddCommGroup R (M := V)
    exact Units.ext <| smul_left_injective R v.property <| by
      simpa only [Units.smul_coe, Units.smul_def] using congrArg Subtype.val h

end Units
