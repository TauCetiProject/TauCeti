/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Taylor series of logarithmic derivatives

An analytic germ `f` with `f a = 1` has a formal logarithm `PowerSeries.logOf` of its Taylor
series. Its formal logarithmic derivative is the Taylor series of the analytic logarithmic
derivative `f' / f`, so formal and analytic logarithms can be compared without choosing a branch
of the analytic logarithm. The values may lie in any complete normed field of characteristic
zero over the field of the variable.

## Main results

* `AnalyticAt.taylorSeries_logDeriv`: `taylorSeries (logDeriv f) a` is
  `PowerSeries.logDeriv (taylorSeries f a)` when `f a = 1`.

## Formalization source

Adapted from the Taylor-series comparison in TauCetiProject/TauCeti#50982 by sqrt-of-2.
-/

public section

open TauCeti

/-- The Taylor series of the logarithmic derivative of an analytic germ with value one is
the formal logarithmic derivative of its Taylor series. -/
@[simp]
theorem AnalyticAt.taylorSeries_logDeriv {𝕜 L : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField L] [NormedAlgebra 𝕜 L] [CompleteSpace L] [CharZero L]
    {f : 𝕜 → L} {a : 𝕜} (hf : AnalyticAt 𝕜 f a) (hfa : f a = 1) :
    taylorSeries (logDeriv f) a = PowerSeries.logDeriv (taylorSeries f a) := by
  have h₀ : f a ≠ 0 := by simp [hfa]
  rw [PowerSeries.logDeriv_eq_derivative_mul_inv _ (by simp [hfa]), derivative_taylorSeries hf,
    logDeriv, div_eq_mul_inv, taylorSeries_mul hf.deriv (hf.inv h₀), taylorSeries_inv hf h₀]
