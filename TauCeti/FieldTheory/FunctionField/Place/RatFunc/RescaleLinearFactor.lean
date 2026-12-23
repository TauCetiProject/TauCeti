/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Orders of rescaled linear factors
-/

public section

namespace TauCeti.RatFunc

variable {K : Type*} [Field K] (q : Kˣ) (a : K) (m : ℤ)

/-- Dilation moves the divisor of the integer power of a linear factor. -/
theorem ord_rescaleUnits_XSubCUnit_zpow (P : Place K (RatFunc K)) :
    P.ord (rescaleUnits q (XSubCUnit a ^ m) : RatFunc K) =
      m * P.ord (_root_.RatFunc.X - _root_.RatFunc.C (a / q)) := by
  have he : (rescaleUnits q (XSubCUnit a) : RatFunc K) =
      algebraMap K (RatFunc K) q * (_root_.RatFunc.X - _root_.RatFunc.C (a / q)) := by
    rw [val_rescaleUnits_XSubCUnit, mul_sub, _root_.RatFunc.algebraMap_eq_C,
      ← map_mul, mul_div_cancel₀ _ q.ne_zero]
  rw [map_zpow, Units.val_zpow_eq_zpow_val, P.ord_zpow, he, P.ord_mul
    ((_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr q.ne_zero)
    (X_sub_C_ne_zero _), P.ord_algebraMap, zero_add]

end TauCeti.RatFunc
