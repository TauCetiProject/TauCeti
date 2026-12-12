/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.RingTheory.MilnorK.Transfer.WeilReciprocity
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Checks for Weil reciprocity on the projective line

Weil reciprocity on the projective line, `Σ_v N_v ∂_v(y) = 0` over the places `v` of `F(t) / F`
(`TauCeti.MilnorK.finsum_ratFuncTransferResidue`), is checked here as follows.

* For `a ∈ Fˣ` and `b ∈ F`, the class `{a, t - b}` of `K_2ᴹ(F(t))` has term `{a}` at the place of
  `t - b`, term `-{a} = {a⁻¹}` at infinity, and term zero at every other place: its term at `v` is
  `ord_v(t - b) deg(v) {a}` (`TauCeti.MilnorK.ratFuncTransferResidue_map_C_mul_ofUnit`). The
  residue `∂_v` used here sends `{u₁, …, uₙ, t}`, for units `uᵢ` of the valuation ring and a
  uniformizer `t`, to the symbol `{ū₁, …, ūₙ}` of the reductions
  (`Valuation.milnorResidue_symbol_append_singleton`), so `∂_{t-b}{a, t - b} = {a}`. With the
  residue of Weibel's *K-book* (the computation proving Weil Reciprocity Formula III.6.5.3) both
  terms are inverted: `{a⁻¹}` at `t - b` and `{a}` at infinity.
* The place at infinity is needed: over `ℚ` the terms of `{2, t}` at the finite places add up to
  `{2}`, which is not zero; the term `-{2}` at infinity cancels them.
* For a class `{f}` of degree one the term at `v` is `ord_v(f) deg(v)` in `K_0ᴹ(F) = ℤ`
  (`TauCeti.MilnorK.ratFuncTransferResidue_degreeOneEquiv`), so the formula says
  `Σ_v ord_v(f) deg(v) = 0`. This sum is the degree of the principal divisor of `f`
  (`TauCeti.Divisor.degree_principal_eq_finsum`), so this is the case `F(t)` of the product formula
  `TauCeti.Divisor.degree_principal` for function fields.
-/

public section

open Polynomial TauCeti.Place

namespace TauCeti.MilnorK.WeilReciprocityChecks

variable {F : Type*} [Field F]

/-! ### The class `{a, t - b}` -/

/-- The class `{a, t - b}` of `K_2ᴹ(F(t))`, for `a ∈ Fˣ` and `b ∈ F`, written `{a} {t - b}`. -/
noncomputable def symbolConstXSubC (a : Fˣ) (b : F) : degree (RatFunc F) (1 + 1) :=
  ⟨map RatFunc.C (ofUnit a) * ofUnit (RatFunc.polyUnit (X - C b) (X_sub_C_ne_zero b)),
    SetLike.mul_mem_graded (map_mem_degree _ (ofUnit_mem_degree_one a)) (ofUnit_mem_degree_one _)⟩

/-- The class `{a, t - b}` is `{a} {t - b}`. -/
theorem coe_symbolConstXSubC (a : Fˣ) (b : F) :
    (symbolConstXSubC a b : MilnorK (RatFunc F)) =
      map RatFunc.C (ofUnit a) * ofUnit (RatFunc.polyUnit (X - C b) (X_sub_C_ne_zero b)) :=
  (rfl)

/-- The unit `t - b` of `F(t)` is `RatFunc.X - RatFunc.C b`. -/
theorem coe_polyUnit_X_sub_C (b : F) :
    (RatFunc.polyUnit (X - C b) (X_sub_C_ne_zero b) : RatFunc F) = RatFunc.X - RatFunc.C b := by
  rw [RatFunc.coe_polyUnit, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

/-- The term of `{a, t - b}` at a place `v` is `ord_v(t - b) deg(v) {a}`. -/
theorem ratFuncTransferResidue_symbolConstXSubC (a : Fˣ) (b : F) (v : Place F (RatFunc F)) :
    ratFuncTransferResidue F 1 v (symbolConstXSubC a b) =
      (v.ord (RatFunc.X - RatFunc.C b) * v.degree) • degreeOneEquiv (Additive.ofMul a) := by
  rw [ratFuncTransferResidue_map_C_mul_ofUnit v (degreeOneEquiv (Additive.ofMul a))
    (RatFunc.polyUnit (X - C b) (X_sub_C_ne_zero b)) _ (by simp [coe_symbolConstXSubC]),
    coe_polyUnit_X_sub_C]

/-- **The term at `t - b`**: `N_{t-b} ∂_{t-b}{a, t - b} = {a}`. -/
theorem ratFuncTransferResidue_adicOfIrreducible_symbolConstXSubC (a : Fˣ) (b : F) :
    ratFuncTransferResidue F 1 (adicOfIrreducible (irreducible_X_sub_C b))
      (symbolConstXSubC a b) = degreeOneEquiv (Additive.ofMul a) := by
  rw [ratFuncTransferResidue_symbolConstXSubC]
  simp [ord_adicOfIrreducible_X_sub_C_self]

/-- **The term at infinity**: `∂_∞{a, t - b} = -{a}`, that is `{a⁻¹}`. -/
theorem ratFuncTransferResidue_infty_symbolConstXSubC (a : Fˣ) (b : F) :
    ratFuncTransferResidue F 1 (infty F) (symbolConstXSubC a b) =
      -degreeOneEquiv (Additive.ofMul a) := by
  -- `t - b` has degree one, so order `-1` at infinity.
  have h : (infty F).ord (RatFunc.X - RatFunc.C b) = -1 := by
    rw [← coe_polyUnit_X_sub_C, ord_infty, RatFunc.coe_polyUnit, RatFunc.intDegree_polynomial,
      natDegree_X_sub_C, Nat.cast_one]
  rw [ratFuncTransferResidue_symbolConstXSubC, h, degree_infty]
  simp

/-- **The other terms vanish**: at every place other than `t - b` and infinity, the term of
`{a, t - b}` is zero. -/
theorem ratFuncTransferResidue_symbolConstXSubC_eq_zero (a : Fˣ) (b : F)
    {v : Place F (RatFunc F)} (hv : v ≠ infty F)
    (hb : v ≠ adicOfIrreducible (irreducible_X_sub_C b)) :
    ratFuncTransferResidue F 1 v (symbolConstXSubC a b) = 0 := by
  rw [ratFuncTransferResidue_symbolConstXSubC, ord_X_sub_C_eq_zero_of_ne b hb hv, zero_mul,
    zero_smul]

/-! ### The place at infinity is needed -/

/-- **The place at infinity is needed**: over `ℚ` the terms of `{2, t}` at the finite places add
up to `{2}`; the term `-{2}` at infinity cancels them. -/
theorem finsum_ratFuncPlaceTransfer_symbolConstXSubC_two_zero :
    ∑ᶠ π : {π : ℚ[X] // π.Monic ∧ Irreducible π}, (ratFuncPlaceTransfer ℚ 1 π
      (ratFuncTotalResidue ℚ 1 (symbolConstXSubC (Units.mk0 2 two_ne_zero) 0) π) : MilnorK ℚ) =
      ofUnit (Units.mk0 2 two_ne_zero) := by
  -- Weil's formula turns the sum into `-∂_∞{2, t}`, the negative of the term at infinity.
  rw [← neg_ratFuncInftyResidue_eq_finsum, ← coe_degreeRatFuncInftyResidue_apply,
    ← ratFuncTransferResidue_infty, ratFuncTransferResidue_infty_symbolConstXSubC]
  simp

/-- The class `{2}` of `K_1ᴹ(ℚ)` is not zero, so the terms of `{2, t}` at the finite places do not
add up to zero on their own. -/
theorem ofUnit_two_ne_zero : ofUnit (Units.mk0 (2 : ℚ) two_ne_zero) ≠ 0 := by
  rw [ne_eq, ofUnit_eq_zero, ← Units.val_inj]
  norm_num

/-! ### Degree one: principal divisors have degree zero -/

/-- **Degree one**: Weil reciprocity for a class `{f}` says `Σ_v ord_v(f) deg(v) = 0`. -/
theorem finsum_ord_mul_degree (f : (RatFunc F)ˣ) :
    ∑ᶠ v : Place F (RatFunc F), v.ord (f : RatFunc F) * v.degree = 0 := by
  have h := congrArg (degreeZeroEquiv (R := F)).symm
    (finsum_ratFuncTransferResidue (n := 0) (degreeOneEquiv (Additive.ofMul f)))
  rw [map_zero, AddEquivClass.map_finsum] at h
  simpa [ratFuncTransferResidue_degreeOneEquiv] using h

-- The product formula on the projective line, derived from Weil reciprocity:
-- `TauCeti.Divisor.degree_principal` proves it for every function field.
example (f : (RatFunc F)ˣ) :
    Divisor.degree (Divisor.principal (IsFunctionField.ratFunc F) f) = 0 := by
  rw [Divisor.degree_principal_eq_finsum, finsum_ord_mul_degree]

end TauCeti.MilnorK.WeilReciprocityChecks
