/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Transport of rational places under dilation

Substituting `qX` for `X` in a rational function sends its order at `q * a` to its
order at `a`. In particular, the orders of the rescaled linear factor are those of
`X - a / q`, since the scalar `q` is a unit at every place.
-/

public section

open TauCeti Polynomial

namespace TauCeti.Place

variable {K : Type*} [Field K]

local notation "P" a => adicOfIrreducible (irreducible_X_sub_C a)

/-- The inverse dilation transports the place at `a` to the place at `q * a`. -/
@[simp]
theorem map_adicOfIrreducible_X_sub_C_rescale_symm (q : Kˣ) (a : K) :
    (P a).map (RatFunc.rescale q).symm = P (q * a) := by
  refine ord_X_sub_C_pos_iff.mp ?_
  rw [ord_map, AlgEquiv.symm_symm, map_sub, RatFunc.rescale_X, RatFunc.rescale_C,
    map_mul, ← mul_sub]
  rw [ord_mul _ (by simp) (RatFunc.X_sub_C_ne_zero a), ord_C,
    ord_adicOfIrreducible_X_sub_C_self]
  norm_num

/-- Substitution by a dilation pulls back the order at a finite rational point. -/
@[simp]
theorem ord_adicOfIrreducible_X_sub_C_rescale (q : Kˣ) (a : K) (f : RatFunc K) :
    (P a).ord (RatFunc.rescale q f) = (P (q * a)).ord f := by
  rw [← map_adicOfIrreducible_X_sub_C_rescale_symm, ord_map, AlgEquiv.symm_symm]

end TauCeti.Place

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
    rw [Units.coe_map, coe_polyUnit, map_sub, _root_.RatFunc.algebraMap_X,
      _root_.RatFunc.algebraMap_C]
    change rescale q (_root_.RatFunc.X - _root_.RatFunc.C a) = _
    rw [map_sub, rescale_X, rescale_C]
    rw [mul_sub, _root_.RatFunc.algebraMap_eq_C,
      ← map_mul, mul_div_cancel₀ _ q.ne_zero]
  rw [map_zpow, Units.val_zpow_eq_zpow_val, P.ord_zpow, he, P.ord_mul
    ((_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr q.ne_zero)
    (X_sub_C_ne_zero _), P.ord_algebraMap, zero_add]

end TauCeti.RatFunc
