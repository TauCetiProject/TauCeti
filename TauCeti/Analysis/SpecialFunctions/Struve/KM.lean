/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Struve.Poisson
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.OneSubSq
import TauCeti.Analysis.SpecialFunctions.Bessel.PoissonI

/-!
# The Struve functions `𝐊_ν` and `𝐌_ν`

The Struve functions of the second kind are the differences

`𝐊_ν(z) = 𝐇_ν(z) − Y_ν(z)`,  `𝐌_ν(z) = 𝐋_ν(z) − I_ν(z)`

(DLMF 11.2.5–11.2.6). Since `Y_ν` and `I_ν` solve the homogeneous Bessel and modified Bessel
equations, `𝐊_ν` solves Struve's equation and `𝐌_ν` the modified Struve equation, with the same
right side `(z/2)^{ν−1}/(√π Γ(ν + ½))` as `𝐇_ν` and `𝐋_ν` (DLMF 11.2.7, 11.2.9). For
`Re ν > −1/2`, Poisson's integrals of `𝐋_ν` and `I_ν` combine to

`𝐌_ν(z) = −2(z/2)^ν/(√π Γ(ν + ½)) ∫₀¹ e^{−zt} (1 − t²)^{ν−1/2} dt`

for every `z`, with the principal power (DLMF 11.5.4), and at `ν = 0`, in the trigonometric
form, `𝐌₀(z) = −(2/π) ∫₀^{π/2} e^{−z cos θ} dθ` (DLMF 11.5.5).

## Main definitions and results

* `Complex.struveK`, `Complex.struveM`: the functions `𝐊_ν` and `𝐌_ν`.
* `Complex.analyticOnNhd_struveK`, `Complex.analyticOnNhd_struveM`: holomorphy on the slit plane.
* `Complex.differentiable_struveK_left`, `Complex.differentiable_struveM_left`: both functions are
  entire in the order `ν` for `z ≠ 0`.
* `Complex.struveK_ode`, `Complex.struveM_ode`: Struve's equation and the modified Struve
  equation on the slit plane.
* `Complex.struveM_sub_one_sub_struveM_add_one`: the recurrence of `𝐌_ν` in the order, on the slit
  plane.
* `Complex.struveM_eq_integral`, `Complex.struveM_zero_eq_integral`: the integrals DLMF 11.5.4
  and 11.5.5.

The definitions follow `struveK` and `struveM` in `DLMF/Struve/Basic/Functions.lean`, and the
integrals `struveM_integral` and `struveM_zero_integral` in
`DLMF/Struve/Representations/Poisson.lean`, of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>); the proofs are written for the Tau Ceti API, from
Poisson's integrals of `𝐋_ν` and `I_ν`, with AI assistance (Claude).

## References

* *NIST Digital Library of Mathematical Functions*, §§11.2 and 11.5, <https://dlmf.nist.gov/11.2>,
  <https://dlmf.nist.gov/11.5>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7 §§15.1–15.3.
-/

public section

noncomputable section

open MeasureTheory
open scoped Real

namespace Complex

/-- The Struve function of the second kind `𝐊_ν(z) = 𝐇_ν(z) − Y_ν(z)` (DLMF 11.2.5). -/
def struveK (ν z : ℂ) : ℂ := struveH ν z - besselY ν z

/-- The modified Struve function of the second kind `𝐌_ν(z) = 𝐋_ν(z) − I_ν(z)`
(DLMF 11.2.6). -/
def struveM (ν z : ℂ) : ℂ := struveL ν z - besselI ν z

/-- The defining formula of `struveK`. -/
theorem struveK_def (ν z : ℂ) : struveK ν z = struveH ν z - besselY ν z :=
  (rfl)

/-- The defining formula of `struveM`. -/
theorem struveM_def (ν z : ℂ) : struveM ν z = struveL ν z - besselI ν z :=
  (rfl)

/-- `𝐊_ν` is holomorphic at every point of the slit plane. -/
theorem analyticAt_struveK (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (struveK ν) z := by
  rw [show struveK ν = struveH ν - besselY ν from funext (struveK_def ν)]
  exact (analyticAt_struveH ν hz).sub (analyticOnNhd_besselY ν z hz)

/-- `𝐌_ν` is holomorphic at every point of the slit plane. -/
theorem analyticAt_struveM (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (struveM ν) z := by
  rw [show struveM ν = struveL ν - besselI ν from funext (struveM_def ν)]
  exact (analyticAt_struveL ν hz).sub (analyticAt_besselI ν hz)

/-- `𝐊_ν` is holomorphic on the slit plane. -/
theorem analyticOnNhd_struveK (ν : ℂ) : AnalyticOnNhd ℂ (struveK ν) slitPlane :=
  fun _ hz => analyticAt_struveK ν hz

/-- `𝐌_ν` is holomorphic on the slit plane. -/
theorem analyticOnNhd_struveM (ν : ℂ) : AnalyticOnNhd ℂ (struveM ν) slitPlane :=
  fun _ hz => analyticAt_struveM ν hz

/-- For `z ≠ 0`, `𝐊_ν(z)` is an entire function of the order `ν`. -/
theorem differentiable_struveK_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => struveK ν z := by
  simp only [struveK_def]
  exact (differentiable_struveH_left hz).sub (differentiable_besselY_left hz)

/-- For `z ≠ 0`, `𝐌_ν(z)` is an entire function of the order `ν`. -/
theorem differentiable_struveM_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => struveM ν z := by
  simp only [struveM_def]
  exact (differentiable_struveL_left hz).sub (differentiable_besselI_left hz)

/-- **Struve's equation for `𝐊_ν`** (DLMF 11.2.7): on the slit plane, for every order `ν`,
`w′′ + w′/z + (1 − ν²/z²) w = (z/2)^{ν−1} / (√π Γ(ν + ½))` for `w = 𝐊_ν`, since `Y_ν` solves the
homogeneous equation. -/
theorem struveK_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (struveK ν) z + deriv (struveK ν) z / z + (1 - ν ^ 2 / z ^ 2) * struveK ν z =
      (z / 2) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) := by
  have hH := analyticAt_struveH ν hz
  have hY := analyticOnNhd_besselY ν z hz
  rw [show struveK ν = struveH ν - besselY ν from funext (struveK_def ν),
    ← iteratedDeriv_eq_iterate, iteratedDeriv_sub hH.contDiffAt hY.contDiffAt,
    deriv_sub hH.differentiableAt hY.differentiableAt, Pi.sub_apply, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate]
  have hY0 := bessel_ode_div_sq (slitPlane_ne_zero hz) (besselY_ode ν hz)
  linear_combination struveH_ode ν hz - hY0

/-- **The modified Struve equation for `𝐌_ν`** (DLMF 11.2.9): on the slit plane, for every
order `ν`, `w′′ + w′/z − (1 + ν²/z²) w = (z/2)^{ν−1} / (√π Γ(ν + ½))` for `w = 𝐌_ν`, since
`I_ν` solves the homogeneous equation. -/
theorem struveM_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (struveM ν) z + deriv (struveM ν) z / z - (1 + ν ^ 2 / z ^ 2) * struveM ν z =
      (z / 2) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) := by
  have := slitPlane_ne_zero hz
  have hL := analyticAt_struveL ν hz
  have hI := analyticAt_besselI ν hz
  rw [show struveM ν = struveL ν - besselI ν from funext (struveM_def ν),
    ← iteratedDeriv_eq_iterate, iteratedDeriv_sub hL.contDiffAt hI.contDiffAt,
    deriv_sub hL.differentiableAt hI.differentiableAt, Pi.sub_apply, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate]
  have hI0 : deriv^[2] (besselI ν) z + deriv (besselI ν) z / z -
      (1 + ν ^ 2 / z ^ 2) * besselI ν z = 0 := by
    field_simp
    linear_combination besselI_ode ν hz
  linear_combination struveL_ode ν hz - hI0

/-- The three-term recurrence of `𝐌_ν` on the slit plane has the same inhomogeneous term
as that of `𝐋_ν` (DLMF 11.4.25), since `I_ν` satisfies the homogeneous recurrence (DLMF 10.29.1):
`𝐌_{ν−1}(z) − 𝐌_{ν+1}(z) = (2ν/z) 𝐌_ν(z) + (z/2)^ν / (√π Γ(ν + 3/2))`. -/
theorem struveM_sub_one_sub_struveM_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveM (ν - 1) z - struveM (ν + 1) z =
      2 * ν / z * struveM ν z + (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have hz0 := slitPlane_ne_zero hz
  have hI : besselI (ν - 1) z - besselI (ν + 1) z = 2 * ν / z * besselI ν z := by
    rw [div_mul_eq_mul_div, eq_div_iff hz0]
    linear_combination -two_mul_self_mul_besselI ν z
  simp only [struveM_def]
  linear_combination struveL_sub_one_sub_struveL_add_one ν hz - hI

/-- **The integral of `𝐌_ν`** (DLMF 11.5.4): for `Re ν > −1/2` and every `z`, with the
principal power, `𝐌_ν(z) = −2(z/2)^ν/(√π Γ(ν + ½)) ∫₀¹ e^{−zt} (1 − t²)^{ν−1/2} dt`. -/
theorem struveM_eq_integral {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    struveM ν z = -2 * (z / 2) ^ ν * ((√π : ℂ) * Gamma (ν + 1 / 2))⁻¹ *
      ∫ t in (0 : ℝ)..1, exp (-(z * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) := by
  have hs : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, div_ofNat_re, one_re]
    linarith
  have hw := intervalIntegrable_one_sub_sq_cpow hs
  have hint (f : ℂ → ℂ) (hf : Continuous f) :
      IntervalIntegrable (fun t : ℝ => (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * f (z * t)) volume 0 1 :=
    hw.mul_continuousOn (by fun_prop)
  rw [struveM_def, struveL_eq_integral hν, besselI_eq_integral hν, ← mul_sub,
    ← intervalIntegral.integral_sub (hint _ continuous_sinh) (hint _ continuous_cosh)]
  -- `sinh w − cosh w = −e^{−w}`
  have he (t : ℝ) : (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * sinh (z * t) -
      (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2) * cosh (z * t) =
        -(exp (-(z * t)) * (1 - (t : ℂ) ^ 2) ^ (ν - 1 / 2)) := by
    rw [← mul_sub, sinh_sub_cosh]
    ring
  simp_rw [he, intervalIntegral.integral_neg]
  ring

/-- **The integral of `𝐌₀`** (DLMF 11.5.5): for every `z`,
`𝐌₀(z) = −(2/π) ∫₀^{π/2} e^{−z cos θ} dθ`. -/
theorem struveM_zero_eq_integral (z : ℂ) :
    struveM 0 z = -(2 / π) * ∫ θ in (0 : ℝ)..π / 2, exp (-(z * Real.cos θ)) := by
  have h := integral_one_sub_sq_cpow_mul_eq_integral_sin (0 - 1 / 2) fun t => exp (-(z * t))
  rw [show 2 * ((0 : ℂ) - 1 / 2) + 1 = 0 by ring] at h
  simp only [cpow_zero, mul_one] at h
  have hπ : (√π : ℂ) * √π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [struveM_eq_integral (by norm_num), cpow_zero, zero_add, Gamma_one_half_eq_sqrt]
  simp_rw [mul_comm (exp _)]
  rw [h, ← hπ]
  field_simp

end Complex
