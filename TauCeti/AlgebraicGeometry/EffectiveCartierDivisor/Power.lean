/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Power

/-!
# Powers of the ideal sheaf of an effective Cartier divisor

The powers of the ideal sheaf of a nonempty effective Cartier divisor are strictly decreasing
(`AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.pow_right_strictAnti`).
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- The powers of the ideal sheaf of a nonempty effective Cartier divisor are strictly decreasing,
as for proper nonzero ideals of a Dedekind domain (`Ideal.pow_right_strictAnti`). -/
theorem IsEffectiveCartier.pow_right_strictAnti (hI : I.IsEffectiveCartier) (hne : I ≠ ⊤) :
    StrictAnti (I ^ · : ℕ → X.IdealSheafData) := by
  refine strictAnti_nat_of_succ_lt fun n ↦
    lt_of_le_of_ne (I.pow_le_pow_right n.le_succ) fun h ↦ hne ?_
  exact ((TauCeti.isEffectiveCartier_pow hI n).mul_left_cancel
    (by rw [← pow_succ, h, mul_one])).trans one_eq_top

end AlgebraicGeometry.Scheme.IdealSheafData
