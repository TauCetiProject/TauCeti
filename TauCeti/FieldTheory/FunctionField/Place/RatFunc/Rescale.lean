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
order at `a`.
-/

public section

open TauCeti Polynomial

namespace TauCeti.Place

variable {K : Type*} [Field K]

/-- Constants have order zero, including zero by the convention for `Place.ord`. -/
@[simp] theorem ord_C (v : Place K (RatFunc K)) (c : K) : v.ord (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_eq_C, ord_algebraMap]

local notation "P" => fun a : K ↦ adicOfIrreducible (irreducible_X_sub_C a)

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
