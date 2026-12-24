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

Dilation sends `X - a` to `q (X - a/q)`. The nonzero constant `q` has order zero at every
place, so the shifted factor has the same orders as `X - a/q`. This locates the zeros
and poles of the left diagonal factor in an elementary gauge transformation.
-/

public section

namespace TauCeti.RatFunc

variable {K : Type*} [Field K] (q : Kˣ) (a : K) (m : ℤ)

local notation "U" => polyUnit (_root_.Polynomial.X - _root_.Polynomial.C a)
  (_root_.Polynomial.X_sub_C_ne_zero a)

/-- At every place, the order of `(qX - a)^m` is `m` times the order of `X - a/q`. -/
theorem ord_rescale_polyUnit_X_sub_C_zpow (P : Place K (RatFunc K)) :
    P.ord (Units.map (rescale q : RatFunc K →* RatFunc K) (U ^ m) : RatFunc K) =
      m * P.ord (_root_.RatFunc.X - _root_.RatFunc.C (a / q)) := by
  have he : (Units.map (rescale q : RatFunc K →* RatFunc K) (U) : RatFunc K) =
      algebraMap K (RatFunc K) q * (_root_.RatFunc.X - _root_.RatFunc.C (a / q)) := by
    rw [val_rescale_polyUnit_X_sub_C, mul_sub, _root_.RatFunc.algebraMap_eq_C,
      ← map_mul, mul_div_cancel₀ _ q.ne_zero]
  rw [map_zpow, Units.val_zpow_eq_zpow_val, P.ord_zpow, he, P.ord_mul
    ((_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr q.ne_zero)
    (X_sub_C_ne_zero _), P.ord_algebraMap, zero_add]

end TauCeti.RatFunc
