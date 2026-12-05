/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.Analysis.Calculus.LogDeriv

/-!
# Taylor series of logarithmic derivatives

A germ with value one has a formal logarithm. Its formal derivative is the Taylor series
of the analytic logarithmic derivative, so the comparison requires no choice of analytic
logarithm.
-/

public section

open TauCeti

/-- The Taylor series of the logarithmic derivative of an analytic germ with value one is
its formal logarithmic derivative. -/
theorem AnalyticAt.taylorSeries_logDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} {a : 𝕜}
    (hf : AnalyticAt 𝕜 f a) (hfa : f a = 1) :
    taylorSeries (logDeriv f) a = PowerSeries.logDeriv (taylorSeries f a) := by
  have h₀ : PowerSeries.constantCoeff (taylorSeries f a) = 1 := by simp [hfa]
  rw [PowerSeries.logDeriv_eq_derivative_mul_inv _ h₀, derivative_taylorSeries hf]
  simp only [logDeriv, div_eq_mul_inv]
  rw [taylorSeries_mul hf.deriv (hf.inv (by simp [hfa])), taylorSeries_inv hf (by simp [hfa])]
