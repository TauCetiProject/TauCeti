/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.Hardy.Radial.LogProfile
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# The Laplacian in the logarithm of the radius

In the variable `t = log ‖x‖` the operator `‖x‖² Δ` acts on radial functions with constant
coefficients. On a real inner product space of dimension `n`,

`Δ (‖x‖ ^ (-a) φ(log ‖x‖)) = ‖x‖ ^ (-a - 2) (φ'' + (n - 2 - 2 a) φ' - a (n - 2 - a) φ)(log ‖x‖)`

away from the origin. The exponents `a = 0` and `a = n - 2`, where the coefficient of `φ` vanishes,
are those of the radial harmonic functions. At `a = (n - 4) / 2` the coefficients are `2` and
`-n (n - 4) / 4`, and the square of the latter is the constant in Rellich's inequality.

## Main results

* `TauCeti.laplacian_radialLogProfile_norm`: the formula above, for
  `TauCeti.radialLogProfile a φ`.
-/

public section

open Module
open scoped Laplacian Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Laplacian of a radial function in the logarithm of the radius.** Away from the origin,
the Laplacian of `‖x‖ ^ (-a) φ(log ‖x‖)` is
`‖x‖ ^ (-(a + 2)) (φ'' + (n - 2 - 2 a) φ' - a (n - 2 - a) φ)(log ‖x‖)`, where `n` is the
dimension. -/
theorem laplacian_radialLogProfile_norm (a : ℝ) {φ : ℝ → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ (Real.log ‖x‖)) (hx : x ≠ 0) :
    Δ (fun y : E ↦ radialLogProfile a φ ‖y‖) x =
      radialLogProfile (a + 2) (fun t ↦ deriv (deriv φ) t +
        (finrank ℝ E - 2 - 2 * a) * deriv φ t - a * (finrank ℝ E - 2 - a) * φ t) ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hd : DifferentiableAt ℝ φ (Real.log ‖x‖) := hφ.differentiableAt two_ne_zero
  have hψ : HasDerivAt (fun t ↦ deriv φ t - a * φ t)
      (deriv (deriv φ) (Real.log ‖x‖) - a * deriv φ (Real.log ‖x‖)) (Real.log ‖x‖) :=
    hφ.differentiableAt_deriv_two.hasDerivAt.sub (hd.hasDerivAt.const_mul a)
  -- near `‖x‖` the derivative of the profile is again a profile, with exponent `a + 1`
  have h₁ : deriv (radialLogProfile a φ) =ᶠ[𝓝 ‖x‖]
      radialLogProfile (a + 1) fun t ↦ deriv φ t - a * φ t := by
    filter_upwards [Ioi_mem_nhds hr,
      (Real.continuousAt_log hr.ne').eventually (hφ.eventually (by simp))] with r hr' hφr
    rw [(hasDerivAt_radialLogProfile hr' (hφr.differentiableAt two_ne_zero).hasDerivAt).deriv,
      radialLogProfile_of_pos _ _ hr', neg_add']
  rw [(hφ.radialLogProfile a hr).laplacian_comp_norm hx, h₁.deriv_eq, h₁.eq_of_nhds,
    (hasDerivAt_radialLogProfile hr hψ).deriv]
  simp only [radialLogProfile_of_pos _ _ hr]
  have h₂ : ‖x‖ ^ (-(a + 1)) = ‖x‖ ^ (-(a + 2)) * ‖x‖ := by
    rw [← Real.rpow_add_one hr.ne']
    ring_nf
  rw [h₂, show -(a + 1) - 1 = -(a + 2) by ring]
  field_simp
  ring

end TauCeti
