/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FiniteIsocrystal.NewtonSlopes
import TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock
import Mathlib.Tactic.NormNum

/-!
# Slopes of tensor constructions of the block of slope `1/2`

The standard block `D(1, 2)` has rank two and slope `1/2`. These examples check that
`D(1, 2) ⊗ D(1, 2)` has four slopes `1` and that the dual has two slopes `-1/2`. The coefficient
field is `ℚ` with its identity automorphism, and `π = 2`.
-/

open TauCeti TauCeti.FiniteIsocrystal CategoryTheory
open scoped MonoidalCategory

-- `1/2 + 1/2 = 1`, with multiplicity four.
example :
    (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 1 2 ⊗
      standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 1 2).frobenius.HasNewtonSlopes 2
        (fun _ : Fin 2 × Fin 2 => 1) := by
  have hs := hasNewtonSlopes_standardBlockFrobenius (σ := (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv)
    (by norm_num : (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv (2 : ℚ) = 2) 1 2
  simp only [Int.cast_one, Nat.cast_ofNat] at hs
  have h := hasNewtonSlopes_tensorObj
    (D := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 1 2)
    (D' := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 1 2)
    two_ne_zero (by norm_num) hs hs
  simpa only [add_halves] using h

-- The dual has the slope `-1/2`, twice.
example :
    (standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 1 2).dual.frobenius.HasNewtonSlopes 2
      (fun _ : Fin 2 => -(1 / 2)) := by
  have hs := hasNewtonSlopes_standardBlockFrobenius (σ := (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv)
    (by norm_num : (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ).toRingEquiv (2 : ℚ) = 2) 1 2
  simp only [Int.cast_one, Nat.cast_ofNat] at hs
  exact hasNewtonSlopes_dual
    (D := standardBlock (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ) two_ne_zero 1 2) two_ne_zero hs
