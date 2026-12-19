/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Loop.Infinity

/-!
# Euler's integral over the half-line

The substitution `t = s / (1 + s)` carries Euler's integral over `[0, 1]` (DLMF 15.6.1) to an
integral over `(0, ∞)` of the real-ray kernel `Complex.hypergeometricLoopInfinityRay`,

`s^{b - 1} (1 + s)^{a - c} (1 + s - z s)^{-a}`,

with principal powers. The identity of the two integrals is
`Complex.integral_hypergeometricLoopInfinityRay_eq` at radius zero; it holds for all complex
`a`, `b`, `c` and `z` as an identity of totalized integrals. Normalized by `Γ(b) Γ(c - b)`, it
expresses `Complex.eulerIntegral` as the half-line integral of DLMF 15.6.2_5. For
`0 < re b < re c` and `1 - z ∈ slitPlane` the half-line integrand is integrable
(`Complex.integrableOn_Ioi_zero_hypergeometricLoopInfinityRay`); there Euler's integral
represents the regularized Gauss function `𝐅(a, b; c; z)`, which on the unit disk is
`Complex.regularizedGaussHGFun_eq_eulerIntegral`.

## Main results

* `Complex.eulerIntegral_eq_integral_Ioi`: `eulerIntegral a b c z` is
  `(Γ(b) Γ(c - b))⁻¹ ∫₀^∞ s^{b - 1} (1 + s)^{a - c} (1 + s - z s)^{-a} ds` (DLMF 15.6.2_5).

## References

* NIST Digital Library of Mathematical Functions, §15.6 (equations 15.6.1 and 15.6.2_5),
  <https://dlmf.nist.gov/15.6>.
-/

public section

open Set MeasureTheory

namespace Complex

/-- **Euler's integral as a half-line integral** (DLMF 15.6.2_5). For all complex `a`, `b`, `c`
and `z`,
`eulerIntegral a b c z = (Γ(b) Γ(c - b))⁻¹ ∫₀^∞ s^{b - 1} (1 + s)^{a - c} (1 + s - z s)^{-a} ds`,
the integrand being `hypergeometricLoopInfinityRay a b c z`. Where `0 < re b < re c` and
`1 - z ∈ slitPlane` the integral converges
(`Complex.integrableOn_Ioi_zero_hypergeometricLoopInfinityRay`). -/
theorem eulerIntegral_eq_integral_Ioi (a b c z : ℂ) :
    eulerIntegral a b c z = (Gamma b * Gamma (c - b))⁻¹ *
      ∫ s : ℝ in Ioi 0, hypergeometricLoopInfinityRay a b c z s := by
  have h := integral_hypergeometricLoopInfinityRay_eq a b c z zero_lt_one
  rw [sub_zero, div_one] at h
  rw [h, eulerIntegral_def]

end Complex
