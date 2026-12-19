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

/-- The nonidentity lower transvection over `𝔽₂` squares to the identity. -/
theorem characteristic_two_counterexample :
    transvectionHom (ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
        (Multiplicative.ofAdd 1) ≠ 1 ∧
      transvectionHom (ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
        (Multiplicative.ofAdd 1) ^ 2 = 1 := by
  constructor
  · intro h
    have he : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd
      (transvectionHom_injective (ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
        (h.trans (map_one (transvectionHom (ZMod 2)
          (show (1 : Fin 2) ≠ 0 by decide))).symm))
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
      congrArg Multiplicative.toAdd
        (transvectionHom_injective (ℤ × ZMod 2) (show (1 : Fin 2) ≠ 0 by decide)
          (h.trans (map_one (transvectionHom (ℤ × ZMod 2)
            (show (1 : Fin 2) ≠ 0 by decide))).symm))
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
