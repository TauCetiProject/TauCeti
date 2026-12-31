/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Bessel.Transformed

/-!
# Transformed Bessel functions of the first kind on the positive real axis

`Complex.differentiableAt_and_hasDerivAt_deriv_sqrt_mul_besselJ_two_div_mul_rpow`
restricts the transformed cylinder equation (DLMF [10.13.3](https://dlmf.nist.gov/10.13.E3))
to the positive real axis. For `m ≠ 0` and `ν = ±1/m`, the function
`K √x J_ν((2/m) x^{m/2})` solves `w′′ + x^{m−2} w = 0`. When `m < 0`, rotating the Bessel
argument to the positive axis avoids differentiating across the branch cut.
-/

public section

namespace Complex

open Filter Topology
open scoped Real

/-- Choose the sign of the Bessel argument so it stays on the positive real axis.
For negative `m`, absorb the rotation into the constant factor. -/
private theorem exists_pos_besselJ_factor {m : ℝ} (hm : m ≠ 0) (ν : ℂ) :
    ∃ (l : ℝ) (c : ℂ), l ^ 2 = 1 ∧ 0 < 2 * l / m ∧ ∀ u : ℝ, 0 < u →
      besselJ ν ((2 / m * u : ℝ) : ℂ) = c * besselJ ν ((2 * l / m * u : ℝ) : ℂ) := by
  rcases hm.lt_or_gt with h | h
  · have hp : 0 < 2 * (-1) / m := div_pos_of_neg_of_neg (by norm_num) h
    refine ⟨-1, exp (ν * π * I), by norm_num, hp, fun u hu => ?_⟩
    rw [← besselJ_neg_of_arg_nonpos ν (arg_ofReal_of_nonneg (mul_pos hp hu).le).le,
      ← ofReal_neg]
    ring_nf
  · exact ⟨1, 1, one_pow _, by positivity, fun u _ => by simp⟩

/-- For `m = α + 2 ≠ 0` and `ν = ±1/m`, any function `f` agreeing near `x` with
`K √t J_ν((2/m) t^(m/2))` is differentiable and satisfies `f′′(x) = −x^α f(x)` for `x > 0`
(DLMF 10.13.3).
This includes negative Bessel arguments when `m < 0`. At `m = 0` we require `K = 0`. -/
theorem differentiableAt_and_hasDerivAt_deriv_sqrt_mul_besselJ_two_div_mul_rpow
    {f : ℝ → ℂ} {α x : ℝ} (hx : 0 < x) (K ν : ℝ)
    (hν : ν ^ 2 = ((α + 2)⁻¹) ^ 2) (hK : α + 2 = 0 → K = 0)
    (hf : f =ᶠ[𝓝 x] fun t => ((K * √t : ℝ) : ℂ) *
      besselJ ν ((2 / (α + 2) * t ^ ((α + 2) / 2) : ℝ) : ℂ)) :
    DifferentiableAt ℝ f x ∧ HasDerivAt (deriv f) (-((x ^ α : ℝ) : ℂ) * f x) x := by
  rcases eq_or_ne (α + 2) 0 with hm | hm
  · have h0 : f =ᶠ[𝓝 x] (fun _ => 0) := by
      simpa only [hK hm, zero_mul, ofReal_zero] using hf
    rw [h0.eq_of_nhds, mul_zero]
    refine ⟨((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h0).differentiableAt, ?_⟩
    apply (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
    exact h0.deriv.trans (Eventually.of_forall fun t => deriv_const t (0 : ℂ))
  obtain ⟨l, c, hl, hp, hc⟩ := exists_pos_besselJ_factor hm ν
  let p : ℂ := ↑(α + 2 : ℝ)
  let g (z : ℂ) := 2 * l / p * z ^ (p / 2)
  let F (z : ℂ) := z ^ (1 / 2 : ℂ) * besselJ ν (g z)
  have hg (t : ℝ) (ht : 0 < t) :
      g t = ((2 * l / (α + 2) * t ^ ((α + 2) / 2) : ℝ) : ℂ) := by
    simp only [g, p, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_cpow ht.le]
  -- Identify the real solution locally so both derivatives transfer.
  have he : f =ᶠ[𝓝 x] fun t : ℝ => (K * c) * F t := by
    filter_upwards [Ioi_mem_nhds hx, hf] with t ht hft
    rw [hft, hc _ (Real.rpow_pos_of_pos ht _), ofReal_mul, ofReal_sqrt_eq_cpow (le_of_lt ht)]
    simp only [F, hg t ht]
    ring
  have hz := ofReal_mem_slitPlane.mpr hx
  have harg : g x ∈ slitPlane := by
    rw [hg x hx]
    exact ofReal_mem_slitPlane.mpr (mul_pos hp (Real.rpow_pos_of_pos hx _))
  have hF : AnalyticAt ℂ F x :=
    (analyticAt_id.cpow analyticAt_const hz).mul
      ((analyticAt_besselJ ν harg).comp
        (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hz)))
  -- Both signs of the order give the same squared coefficient in Bessel’s equation.
  have hode : deriv (deriv F) x + (l : ℂ) ^ 2 * (x : ℂ) ^ (p - 2) * F x = 0 := by
    refine cpow_one_half_mul_comp_mul_cpow_div_two_ode_of_bessel_ode isOpen_slitPlane
      (C := besselJ ν)
      (fun u hu => (analyticAt_besselJ ν hu).differentiableAt.differentiableWithinAt)
      (ofReal_ne_zero.mpr hm) ?_ l hz harg
    intro u hu
    rw [one_div, ← ofReal_inv, ← ofReal_pow, ← hν, ofReal_pow]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using besselJ_ode ν hu
  rw [← ofReal_pow, hl, ofReal_one, one_mul, show p - 2 = α by simp [p],
    ← ofReal_cpow hx.le] at hode
  obtain ⟨h₁, h₂⟩ := hF.hasDerivAt_and_hasDerivAt_deriv_comp_ofReal
  refine ⟨((h₁.const_mul _).congr_of_eventuallyEq he).differentiableAt, ?_⟩
  rw [he.eq_of_nhds, ← mul_left_comm, ← neg_mul_eq_neg_mul, ← eq_neg_of_add_eq_zero_left hode]
  apply (h₂.const_mul _).congr_of_eventuallyEq
  exact he.deriv.trans (Filter.EventuallyEq.of_eq (deriv_const_mul_field' _))

end Complex
