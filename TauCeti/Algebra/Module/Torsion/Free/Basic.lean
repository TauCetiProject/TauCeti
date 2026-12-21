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
any module, and assumes only `[AddCommMonoid V]` since any module over a ring is canonically an
additive commutative group. In the same way, when such a ring acts on a nontrivial semiring `K`
through scalars commuting with multiplication, its units act freely on the units of `K`
(`Units.isCancelSMul_units`), for instance the units of the ring of integers of a number field on
its nonzero elements.
-/

public section

namespace Units

variable {R V : Type*} [Ring R] [IsCancelMulZero R] [AddCommMonoid V] [Module R V]
  [Module.IsTorsionFree R V]

/-- The units of a ring without zero divisors act freely on the nonzero vectors of a torsion-free
module, for instance the units of a division ring on the nonzero vectors of any module. -/
instance isCancelSMul_nonZero : IsCancelSMul Rˣ {v : V // v ≠ 0} where
  right_cancel' a b v h := by
    let := Module.addCommMonoidToAddCommGroup R (M := V)
    exact Units.ext <| smul_left_injective R v.property <| by
      simpa only [Units.smul_coe, Units.smul_def] using congrArg Subtype.val h

/-- The units of a ring without zero divisors act freely on the units of a torsion-free nontrivial
semiring `K` on which they act through scalars commuting with multiplication, for instance the
units of the ring of integers of a number field on its nonzero elements. -/
instance isCancelSMul_units {K : Type*} [Semiring K] [Nontrivial K] [Module R K]
    [SMulCommClass R K K] [IsScalarTower R K K] [Module.IsTorsionFree R K] :
    IsCancelSMul Rˣ Kˣ where
  right_cancel' a b x h := by
    let := Module.addCommMonoidToAddCommGroup R (M := K)
    exact Units.ext <| smul_left_injective R x.ne_zero <| by
      simpa only [Units.val_smul, Units.smul_def] using congrArg Units.val h

end Units
