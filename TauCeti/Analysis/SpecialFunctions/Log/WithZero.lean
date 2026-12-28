/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.NNReal.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.NNRealUnits

/-!
# The exponential with an adjoined zero

`Real.expOrderMonoidIsoWithZero` extends `Real.expOrderIso` to an ordered multiplicative
isomorphism from `WithZero (Multiplicative ℝ)` to the nonnegative reals.
-/

public section

open scoped NNReal WithZero

namespace Real

/-- `NNReal.expUnits` as an isomorphism of ordered groups. -/
private noncomputable def expOrderMonoidIsoUnits : Multiplicative ℝ ≃*o ℝ≥0ˣ where
  toMulEquiv := NNReal.expUnits.toMulEquiv
  map_le_map_iff' {x y} := by
    simp only [ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, MulEquiv.coe_toMulEquiv]
    rw [← Units.val_le_val, ← NNReal.coe_le_coe, NNReal.coe_expUnits, NNReal.coe_expUnits,
      Real.exp_le_exp, Multiplicative.toAdd_le]

private theorem expOrderMonoidIsoUnits_apply (x : Multiplicative ℝ) :
    expOrderMonoidIsoUnits x = NNReal.expUnits x :=
  rfl

/-- On finite exponents the map is the exponential, and the adjoined zero maps to zero. -/
noncomputable def expOrderMonoidIsoWithZero : WithZero (Multiplicative ℝ) ≃*o ℝ≥0 :=
  expOrderMonoidIsoUnits.withZero.trans OrderMonoidIso.withZeroUnits

private theorem expOrderMonoidIsoWithZero_coe (x : Multiplicative ℝ) :
    expOrderMonoidIsoWithZero (x : WithZero (Multiplicative ℝ)) = NNReal.expUnits x := by
  have h : expOrderMonoidIsoUnits.withZero (x : WithZero (Multiplicative ℝ)) =
      (NNReal.expUnits x : WithZero ℝ≥0ˣ) := by
    simp only [OrderMonoidIso.withZero_apply_apply, WithZero.map'_coe, MonoidHom.coe_ofClass,
      OrderMonoidIso.coe_mulEquiv, expOrderMonoidIsoUnits_apply]
  rw [expOrderMonoidIsoWithZero, OrderMonoidIso.trans_apply, h, OrderMonoidIso.withZeroUnits_apply,
    WithZero.recZeroCoe_coe]

/-- The scalar evaluation rule for the extended exponential on finite exponents. This projection
lets callers compute with the isomorphism without unfolding its construction. -/
@[simp]
theorem expOrderMonoidIsoWithZero_apply_exp (x : ℝ) :
    (expOrderMonoidIsoWithZero (WithZero.exp x) : ℝ) = exp x := by
  rw [WithZero.exp_eq_coe_ofAdd, expOrderMonoidIsoWithZero_coe, NNReal.coe_expUnits, toAdd_ofAdd]

/-- The inverse extended exponential is the real logarithm at positive arguments. -/
theorem expOrderMonoidIsoWithZero_symm_apply_of_ne_zero {r : ℝ≥0} (hr : r ≠ 0) :
    expOrderMonoidIsoWithZero.symm r = WithZero.exp (log (r : ℝ)) := by
  rw [OrderMonoidIso.symm_apply_eq]
  apply NNReal.eq
  rw [expOrderMonoidIsoWithZero_apply_exp]
  exact (Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr))).symm

end Real
