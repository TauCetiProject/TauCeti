/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal

/-!
# Absolute values of Hecke characters on fractional ideals

The shift describes the absolute value of a Hecke character on the idele class group.
On ideals the exponent changes sign, since a uniformizer has local absolute value the
reciprocal of the ideal norm. This converts information about infinity types into
bounds for coefficients of Hecke series.
-/

open IsDedekindDomain NumberField
open scoped nonZeroDivisors ComplexConjugate

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- The absolute value of the ideal character on any fractional ideal prime to the
conductor is the absolute ideal norm raised to the negative of the shift. -/
@[simp]
public theorem norm_idealCharacter (χ : HeckeCharacter K) (I : idealsPrimeTo χ.conductorModulus) :
    ‖(χ.idealCharacter I : ℂ)‖ =
      (FractionalIdeal.absNorm (I.val : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ (-χ.shift) := by
  let f := (normHom (α := ℂ)).toMonoidHom.comp ((Units.coeHom ℂ).comp χ.idealCharacter)
  let g : idealsPrimeTo χ.conductorModulus →* ℝ :=
    { toFun := fun J ↦
        (FractionalIdeal.absNorm (J.val : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ^ (-χ.shift)
      map_one' := by simp
      map_mul' := fun A B ↦ by
        simp only [Subgroup.coe_mul, Units.val_mul, map_mul, Rat.cast_mul]
        exact Real.mul_rpow (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _))
          (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)) }
  suffices f = g from DFunLike.congr_fun this I
  refine NumberFieldArithmetic.idealsAway_hom_ext fun J v _ hJ ↦ ?_
  obtain ⟨u, hu⟩ := v.exists_unit_valued_eq_exp K (-1)
  dsimp only [f, g, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [χ.idealCharacter_apply_prime J v hJ u hu, hJ, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_natCast]
  exact χ.norm_finiteComponent_of_valued_eq_exp_neg_one v hu

/-- For shift `-1/2`, every ideal value has absolute value the square root of the absolute
ideal norm. -/
public theorem norm_idealCharacter_of_shift_eq_neg_half {φ : HeckeCharacter K}
    (h : φ.shift = -(1 / 2))
    (a : idealsPrimeTo φ.conductorModulus) :
    ‖(φ.idealCharacter a : ℂ)‖ =
      Real.sqrt (FractionalIdeal.absNorm (a.val : FractionalIdeal (𝓞 K)⁰ K) : ℝ) := by
  rw [norm_idealCharacter, h, neg_neg, Real.sqrt_eq_rpow]

/-- For shift `-1/2`, the product of an ideal value and its complex conjugate is the absolute
ideal norm. -/
public theorem idealCharacter_mul_conj_of_shift_eq_neg_half {φ : HeckeCharacter K}
    (h : φ.shift = -(1 / 2))
    (a : idealsPrimeTo φ.conductorModulus) :
    (φ.idealCharacter a : ℂ) * conj (φ.idealCharacter a : ℂ) =
      (FractionalIdeal.absNorm (a.val : FractionalIdeal (𝓞 K)⁰ K) : ℂ) := by
  rw [Complex.mul_conj', norm_idealCharacter_of_shift_eq_neg_half h, ← Complex.ofReal_pow,
    Real.sq_sqrt (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)), Complex.ofReal_ratCast]

end TauCeti.GlobalNumberFields.HeckeCharacter
