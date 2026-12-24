/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Polynomial.Module.Laurent

/-!
# Laurent modules as localizations of polynomial modules: checks

The module `ℤ/2` over `ℤ` has `2`-torsion, yet `T ^ 2 - 1` and `T⁻¹ - 1` act injectively on its
Laurent module. The exponent `0` has to be excluded: `T ^ 0 - 1 = 0` does not act injectively.
-/

open LaurentPolynomial PolynomialModule TensorProduct

/-- `T ^ 2 - 1` acts injectively on the Laurent module of `ℤ/2`. -/
example : IsSMulRegular (ℤ[T;T⁻¹] ⊗[ℤ] ZMod 2) (T 2 - 1 : ℤ[T;T⁻¹]) :=
  TauCeti.isSMulRegular_T_sub_one two_ne_zero

/-- `T⁻¹ - 1` acts injectively on the Laurent module of `ℤ/2`. -/
example : IsSMulRegular (ℤ[T;T⁻¹] ⊗[ℤ] ZMod 2) (T (-1) - 1 : ℤ[T;T⁻¹]) :=
  TauCeti.isSMulRegular_T_sub_one (by decide)

/-- `T ^ 0 - 1` does not act injectively on the Laurent module of `ℤ/2`. -/
example : ¬IsSMulRegular (ℤ[T;T⁻¹] ⊗[ℤ] ZMod 2) (T 0 - 1 : ℤ[T;T⁻¹]) := by
  intro h
  have h1 : toLaurent ℤ (ZMod 2) (single ℤ 0 1) = 0 := h (by simp)
  have h2 := toLaurent_injective (h1.trans (map_zero _).symm)
  simpa using congrArg (fun v : PolynomialModule ℤ (ZMod 2) ↦ v.coeff 0) h2
