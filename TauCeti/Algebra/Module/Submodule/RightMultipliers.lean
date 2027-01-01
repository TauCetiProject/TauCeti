/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.RightOrder

/-!
# Right multipliers between submodules

The elements `q` carrying `U` into `V` by right multiplication form a submodule.
It is the largest `W` with `U * W ≤ V`. In particular taking the same submodule
twice recovers its right order. Mathlib's `V / U` assumes commutative
multiplication and tests `q * x` for `x ∈ U`. Here we need `x * q` in a
possibly noncommutative algebra.
-/

public section

namespace Submodule

variable {R D : Type*} [CommSemiring R]

section Bilinear

variable [NonUnitalNonAssocSemiring D] [Module R D] [SMulCommClass R D D] [IsScalarTower R D D]

/-- The submodule of right multipliers carrying `U` into `V`. -/
def rightMultipliers (U V : Submodule R D) : Submodule R D :=
  (U.compatibleMaps V).comap (LinearMap.mul R D).flip

@[simp]
theorem mem_rightMultipliers_iff {U V : Submodule R D} {q : D} :
    q ∈ U.rightMultipliers V ↔ ∀ x ∈ U, x * q ∈ V := by
  simp only [rightMultipliers, mem_comap, mem_compatibleMaps, IsMemLE.le_iff_mem_imp_mem,
    LinearMap.flip_apply, LinearMap.mul_apply']

end Bilinear

/-- The right residual of multiplication by `U`. -/
theorem le_rightMultipliers_iff [Semiring D] [Module R D] [SMulCommClass R D D]
    [IsScalarTower R D D] {U V W : Submodule R D} :
    W ≤ U.rightMultipliers V ↔ U * W ≤ V := by
  rw [mul_le]
  exact ⟨fun h x hx y hy ↦ mem_rightMultipliers_iff.mp (h hy) x hx,
    fun h y hy ↦ mem_rightMultipliers_iff.mpr fun x hx ↦ h x hx y hy⟩

@[simp]
theorem rightMultipliers_self [Semiring D] [Algebra R D] (U : Submodule R D) :
    U.rightMultipliers U = U.rightOrder.toSubmodule := by
  ext
  simp

end Submodule
