/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# The Dirichlet series of `Λ(n) (log n)^j`

Right of the line `Re s = 1`, the Dirichlet series of `Λ(n) (log n)^j` is, up to the sign
`(-1)^j`, the `j`th derivative of `−ζ′/ζ`. Writing `ζ(s) = ζ₁(s) / (s − 1)` with `ζ₁` entire
splits it into the pole part `j! / (s − 1)^(j + 1)` and `(−1)^j` times the `j`th derivative of
`−ζ₁′/ζ₁`, which is analytic near `s = 1`. This is the level-one case of the Taylor expansion of
`−L′/L` for Dirichlet characters,
`DirichletCharacter.negLogDerivTaylorCoeff_eq_pole_sub_iteratedDeriv_logDeriv_entireLFunction`.

## Main results

* `TauCeti.LSeriesSummable_logPowMul_vonMangoldt`: the Dirichlet series of `Λ(n) (log n)^j`
  converges absolutely for `Re s > 1`.
* `TauCeti.LSeries_logPowMul_vonMangoldt_eq`: for `Re s > 1`,
  `∑ Λ(n) (log n)^j n^(−s) = j! / (s − 1)^(j + 1) − (−1)^j (ζ₁′/ζ₁)^(j)(s)`.
-/

public section

open ArithmeticFunction
open scoped LSeries.notation

namespace TauCeti

/-- The Dirichlet series of `Λ(n) (log n)^j` converges absolutely for `Re s > 1`. -/
theorem LSeriesSummable_logPowMul_vonMangoldt (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (LSeries.logMul^[j] ↗Λ) s := by
  refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
  rw [LSeries.abscissaOfAbsConv_logPowMul]
  have hΛ : LSeries.abscissaOfAbsConv ↗Λ ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy ↦
      LSeriesSummable_vonMangoldt (by rw [Complex.ofReal_re]; exact_mod_cast hy)
  exact hΛ.trans_lt (by exact_mod_cast hs)

/-- For `Re s > 1`, the Dirichlet series of `Λ(n) (log n)^j` is `j! / (s - 1)^(j + 1)` minus
`(-1)^j` times the `j`th derivative of `ζ₁′/ζ₁` at `s`. This is the level-one case of the
Taylor expansion of `−L′/L` for Dirichlet characters. -/
theorem LSeries_logPowMul_vonMangoldt_eq (j : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (LSeries.logMul^[j] ↗Λ) s =
      j.factorial / (s - 1) ^ (j + 1) - (-1) ^ j * iteratedDeriv j (logDeriv riemannZeta₁) s := by
  have h := (1 : DirichletCharacter ℂ 1).negLogDerivTaylorCoeff_eq_LSeries j hs
  rw [DirichletCharacter.negLogDerivTaylorCoeff_eq_pole_sub_iteratedDeriv_logDeriv_entireLFunction
    _ hs j, DirichletCharacter.entireLFunction_one,
    DirichletCharacter.LFunctionTrivChar₁_one_eq_riemannZeta₁] at h
  simp only [↓reduceIte] at h
  have hχ : (↗(1 : DirichletCharacter ℂ 1) * ↗Λ : ℕ → ℂ) = ↗Λ := by
    funext n
    simp
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [hχ, eq_div_iff hj] at h
  rw [← h]
  field_simp

end TauCeti
