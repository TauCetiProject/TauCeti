/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Antidiagonal
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Examples of unitary similitudes of the split skew-hermitian form

These examples test `Matrix.similitudeGroupOf`, `Matrix.sesqTraceForm` and the antidiagonal
form `TauCeti.JAntidiag`:

* in characteristic two the rank-two antidiagonal form is `[[0, 1], [1, 0]]`;
* over a field `F` of characteristic zero with a `ℚ`-algebra endomorphism `σ`, the scalar `2` is a
  similitude with multiplier `4` for rational multipliers, so it is not a unitary element;
* for complex conjugation on `ℂ` over `ℝ` and `m = 1`, the trace form pairs `e₀` and `e₁` to
  `[ℂ : ℝ] = 2`, and exchanging the two vectors changes the sign.
-/

open Matrix TauCeti

/-- In characteristic two the rank-two antidiagonal form is symmetric. -/
example : JAntidiag 1 (ZMod 2) = !![0, 1; 1, 0] := by
  rw [JAntidiag_one]
  decide

/-- The scalar `2` has similitude factor `4`. -/
example {F : Type*} [Field F] [CharZero F] (σ : F →ₐ[ℚ] F) (m : ℕ) :
    (GeneralLinearGroup.scalar (Fin (m + m)) (Units.mk0 (2 : F) two_ne_zero),
      Units.mk0 (4 : ℚ) four_ne_zero) ∈ similitudeGroupOf ℚ (σ : F →+* F) (JAntidiag m F) :=
  mk_scalar_mem_similitudeGroupOf (by norm_num [map_ofNat])

/-- The similitude factor `4` of the scalar `2` is not `1`, so `2` is not a unitary element. -/
example : Units.mk0 (4 : ℚ) four_ne_zero ≠ 1 := by
  rw [Ne, Units.ext_iff]
  norm_num

/-- The trace form of complex conjugation pairs `e₀` with `e₁` to `[ℂ : ℝ] = 2`. -/
example : sesqTraceForm ℝ (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (JAntidiag 1 ℂ)
    (Pi.single 0 1) (Pi.single 1 1) = 2 := by
  have h : Algebra.trace ℝ ℂ 1 = 2 := by
    rw [← map_one (algebraMap ℝ ℂ), Algebra.trace_algebraMap, Complex.finrank_real_complex]
    norm_num
  simp [JAntidiag_one, h]

/-- Exchanging `e₀` and `e₁` changes the sign of the trace form. -/
example : sesqTraceForm ℝ (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) (JAntidiag 1 ℂ)
    (Pi.single 1 1) (Pi.single 0 1) = -2 := by
  have h : Algebra.trace ℝ ℂ 1 = 2 := by
    rw [← map_one (algebraMap ℝ ℂ), Algebra.trace_algebraMap, Complex.finrank_real_complex]
    norm_num
  simp [JAntidiag_one, h]
