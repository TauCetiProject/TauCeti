/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSemifield.WithZero
public import TauCeti.Algebra.Cluster.CoefficientSemifield.Tropical

/-!
# Adjoining zero to min-tropical coefficients

The zero adjoined to min-tropical coefficients is the infinite exponent in the
min-tropical semiring. The comparison allows semifield evaluation to be read as a
least-exponent calculation, with the empty support assigned infinity.
-/

public section

namespace MinTropical

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Adjoining zero to min-tropical coefficients is the same as adding an infinite exponent. -/
def withZeroEquiv : WithZero (MinTropical Γ) ≃+* MinTropical (WithTop Γ) :=
  let e : WithZero (MinTropical Γ) ≃ MinTropical (WithTop Γ) :=
    (Equiv.optionCongr tropEquiv.symm).trans tropEquiv
  have hzero : e 0 = 0 := rfl
  have hcoe (a : MinTropical Γ) : e a = trop (↑(untrop a) : WithTop Γ) := rfl
  { e with
    map_mul' := by
      intro a b
      induction a using WithZero.recZeroCoe <;> induction b using WithZero.recZeroCoe <;>
        simp [hzero, hcoe, ← WithZero.coe_mul]
    map_add' := by
      intro a b
      induction a using WithZero.recZeroCoe <;> induction b using WithZero.recZeroCoe <;>
        simp [hzero, hcoe, ← WithZero.coe_add, ← trop_min] }

/-- The comparison retains every finite exponent. -/
@[simp]
theorem withZeroEquiv_coe (a : MinTropical Γ) :
    withZeroEquiv (a : WithZero (MinTropical Γ)) = trop (↑(untrop a) : WithTop Γ) :=
  (rfl)

/-- The inverse comparison sends a finite exponent to the corresponding tropical coefficient. -/
@[simp]
theorem withZeroEquiv_symm_trop (a : Γ) :
    withZeroEquiv.symm (trop (a : WithTop Γ)) = (trop a : WithZero (MinTropical Γ)) :=
  (rfl)

end MinTropical
