/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Double integrals with a weight `g(t) - f(s)`

The double integral over a product of two segments of a product `F(s) G(t)` with a weight that is
the difference of a function of `t` and a function of `s` is a determinant of one-dimensional
integrals. The case `f(s) = s`, `g(t) = t` is `TauCeti.integral_integral_sub_mul_mul`.

## Main results

* `TauCeti.intervalIntegral.integral_integral_apply_sub_apply_mul_mul`: the double integral
  `∫_u^v ∫_{u'}^{v'} (g(t) - f(s)) F(s) G(t) dt ds` is `(∫ F) (∫ g G) - (∫ f F) (∫ G)`.
-/

public section

open MeasureTheory

namespace TauCeti.intervalIntegral

/-- The double integral `∫ᵤᵛ ∫ᵤ'ᵛ' (g(t) - f(s)) F(s) G(t) dt ds` is the determinant
`(∫ᵤᵛ F) (∫ᵤ'ᵛ' g G) - (∫ᵤᵛ f F) (∫ᵤ'ᵛ' G)`, if these four integrands are interval integrable. -/
theorem integral_integral_apply_sub_apply_mul_mul {𝕜 : Type*} [RCLike 𝕜] {μ ν : Measure ℝ}
    {f g F G : ℝ → 𝕜} {u v u' v' : ℝ} (hF : IntervalIntegrable F μ u v)
    (hfF : IntervalIntegrable (fun s ↦ f s * F s) μ u v) (hG : IntervalIntegrable G ν u' v')
    (hgG : IntervalIntegrable (fun t ↦ g t * G t) ν u' v') :
    ∫ s in u..v, ∫ t in u'..v', (g t - f s) * F s * G t ∂ν ∂μ =
      (∫ s in u..v, F s ∂μ) * (∫ t in u'..v', g t * G t ∂ν) -
        (∫ s in u..v, f s * F s ∂μ) * ∫ t in u'..v', G t ∂ν := by
  have hinner (s : ℝ) : ∫ t in u'..v', (g t - f s) * F s * G t ∂ν =
      F s * (∫ t in u'..v', g t * G t ∂ν) - f s * F s * ∫ t in u'..v', G t ∂ν := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hgG.const_mul _) (hG.const_mul _)]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub (hF.mul_const _) (hfF.mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

end TauCeti.intervalIntegral
