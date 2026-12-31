/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Levi
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

/-!
# Examples of Levi polynomials and their duals

Concrete computations pinning down the normalizations of `TauCeti.glnLeviPolynomial` and
`Polynomial.normalizedReflect`:

* In ranks `0`, `1` and `2`, `P` is `1`, `1 - 6X` (for `q = 3`, `U₁ = 2`) and `1 - 6X + 40X²`
  (for `q = 2`, `U = (1, 3, 5)`). In rank one the reciprocal of the Hecke polynomial `X - 2` is
  `1 - 2X` instead: the root is multiplied by `q`.
* Over `ℚ` the dual of `1 - 6X` is `1 - X/6`, and the symplectic ambient polynomial of rank one is
  `(1 - X)(1 - 6X)(1 - X/6)`.
* Over `ZMod 4`, where `3` is a unit and `2` is nilpotent, the normalized reflection of
  `1 + 2X + 3X²` at `2` is `1 + 2X + 3X²` again.
-/

public section

open Polynomial TauCeti

-- Rank zero: `P = U₀`.
example : glnLeviPolynomial 0 (5 : ℤ) ![1] = 1 := by
  simp

-- Rank one: `q = 3`, `U₁ = 2` gives `1 - 6X`.
example : glnLeviPolynomial 1 (3 : ℤ) ![1, 2] = 1 - C 6 * X := by
  rw [glnLeviPolynomial_one]
  norm_num

-- The reciprocal of the Hecke polynomial `X - 2` is `1 - 2X`, not `1 - 6X`.
example : (glnHeckePolynomial 1 (3 : ℤ) ![1, 2]).reflect 1 = 1 - C 2 * X := by
  rw [reflect_glnHeckePolynomial, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

-- Rank two: `q = 2`, `U = (1, 3, 5)` gives `1 - 6X + 40X²`.
example : glnLeviPolynomial 2 (2 : ℤ) ![1, 3, 5] = 1 - C 6 * X + C 40 * X ^ 2 := by
  rw [glnLeviPolynomial_two]
  norm_num

-- The dual of `1 - 6X` over `ℚ` is `1 - X / 6`.
example : glnLeviDualPolynomial 1 (3 : ℚ) ![1, 2] = 1 - C (1 / 6) * X := by
  have h := normalizedReflect_one_sub_C_mul_X (Units.mk0 (6 : ℚ) (by norm_num))
  rw [glnLeviDualPolynomial_def, glnLeviPolynomial_one]
  norm_num at h ⊢
  exact h

-- The symplectic ambient polynomial of rank one over `ℚ`.
example : glnSymplecticAmbientPolynomial 1 (3 : ℚ) ![1, 2] =
    (1 - X) * (1 - C 6 * X) * (1 - C (1 / 6) * X) := by
  have h := normalizedReflect_one_sub_C_mul_X (Units.mk0 (6 : ℚ) (by norm_num))
  have hP : glnLeviPolynomial 1 (3 : ℚ) ![1, 2] = 1 - C 6 * X := by
    rw [glnLeviPolynomial_one]
    norm_num
  norm_num at h
  rw [glnSymplecticAmbientPolynomial_def, glnLeviDualPolynomial_def, hP, h]

-- Over `ZMod 4` the normalized reflection of `1 + 2X + 3X²` at `2` is itself: `3⁻¹ = 3`.
example : (1 + C 2 * X + C 3 * X ^ 2 : (ZMod 4)[X]).normalizedReflect 2 =
    1 + C 2 * X + C 3 * X ^ 2 := by
  have h3 : Ring.inverse (3 : ZMod 4) = 3 := by
    rw [show (3 : ZMod 4) = ((⟨3, 3, by decide, by decide⟩ : (ZMod 4)ˣ) : ZMod 4) from rfl,
      Ring.inverse_unit]
    rfl
  ext i
  rw [coeff_normalizedReflect, show (1 + C 2 * X + C 3 * X ^ 2 : (ZMod 4)[X]).coeff 2 = 3 by
    simp [coeff_one], h3]
  have h9 : (3 : ZMod 4) * 3 = 1 := by decide
  have h6 : (3 : ZMod 4) * 2 = 2 := by decide
  match i with
  | 0 => simp [coeff_one, h9]
  | 1 => simp [coeff_one, h6]
  | 2 => simp [coeff_one, coeff_X]
  | i + 3 => simp [coeff_one, revAt_eq_self_of_lt (show 2 < i + 3 by omega)]
