/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Transvection
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Ordinary consumers of the faithful projective transvection parameter

These consumers use public imports only. Positive characteristic and zero divisors demonstrate
why characteristic zero alone does not guarantee infinite order of a nonzero parameter.
-/

public noncomputable section
namespace Matrix.ProjGenLinGroup

/-- Recover an integer elementary-row parameter through the native range equivalence. -/
theorem integer_parameter_recovery (a : ℤ) :
    (transvectionEquivRange ℤ (show (1 : Fin 2) ≠ 0 by decide)).symm
      (transvectionEquivRange ℤ (show (1 : Fin 2) ≠ 0 by decide)
        (Multiplicative.ofAdd a)) = Multiplicative.ofAdd a :=
  (transvectionEquivRange ℤ (show (1 : Fin 2) ≠ 0 by decide)).symm_apply_apply _

/-- The lower transvection of parameter one in dimension two has distinct powers over `ℂ`. -/
theorem complex_lower_pow_injective :
    Function.Injective (fun m : ℕ =>
      transvectionHom ℂ (show (1 : Fin 2) ≠ 0 by decide) (Multiplicative.ofAdd 1) ^ m) :=
  transvectionHom_pow_injective ℂ _ _ one_ne_zero

/-- A nonzero upper transvection in dimension three also has infinite order. -/
theorem complex_upper_orderOf_zero (a : ℂ) (ha : a ≠ 0) :
    orderOf (transvectionHom ℂ (show (0 : Fin 3) ≠ 2 by decide)
      (Multiplicative.ofAdd a)) = 0 :=
  orderOf_eq_zero_iff.mpr (transvectionHom_not_isOfFinOrder ℂ _ _ ha)

/-- The nonidentity lower transvection over `𝔽₂` squares to the identity. -/
theorem characteristic_two_counterexample :
    transvectionHom (ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
        (Multiplicative.ofAdd 1) ≠ 1 ∧
      transvectionHom (ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
        (Multiplicative.ofAdd 1) ^ 2 = 1 := by
  constructor
  · intro h
    have he : (1 : ZMod 2) = 0 := mk_transvection_injective (ZMod 2)
      (show (1 : Fin 2) ≠ 0 by decide) (h.trans (map_one (transvectionHom (ZMod 2)
        (show (1 : Fin 2) ≠ 0 by decide))).symm)
    exact one_ne_zero he
  · rw [← map_pow]
    have he : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      change 2 • (1 : ZMod 2) = 0
      simpa only [nsmul_eq_mul, mul_one] using ZMod.natCast_self 2
    rw [he, map_one]

/-- Characteristic zero with zero divisors can still have nonidentity finite-order classes. -/
theorem characteristic_zero_zero_divisor_counterexample :
    transvectionHom (ℤ × ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
        (Multiplicative.ofAdd (0, 1)) ≠ 1 ∧
      transvectionHom (ℤ × ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
        (Multiplicative.ofAdd (0, 1)) ^ 2 = 1 := by
  constructor
  · intro h
    have he : ((0 : ℤ), (1 : ZMod 2)) = (0, 0) :=
      mk_transvection_injective (ℤ × ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
        (h.trans (map_one (transvectionHom (ℤ × ZMod 2)
          (show (1 : Fin 2) ≠ 0 by decide))).symm)
    have hz : (1 : ZMod 2) = 0 := congrArg Prod.snd he
    exact one_ne_zero hz
  · rw [← map_pow]
    have he : (Multiplicative.ofAdd (0, (1 : ZMod 2)) :
        Multiplicative (ℤ × ZMod 2)) ^ 2 = 1 := by
      change 2 • ((0 : ℤ), (1 : ZMod 2)) = (0, 0)
      apply Prod.ext
      · simp
      · change 2 • (1 : ZMod 2) = 0
        simpa only [nsmul_eq_mul, mul_one] using ZMod.natCast_self 2
    rw [he, map_one]

end Matrix.ProjGenLinGroup
