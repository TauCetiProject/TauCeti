/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Airy.RealIntegral
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The Gaussian integral of `Ai`

For `z` in the slit plane `|arg z| < π`, with `ζ = (2/3) z^(3/2)` and principal powers
(DLMF 9.5.7),
`Ai(z) = (e^(-ζ)/π) ∫₀^∞ exp(-z^(1/2) t²) cos(t³/3) dt`,
where the integral converges absolutely because `Re z^(1/2) > 0`.

## Main results

* `TauCeti.integrable_cexp_neg_mul_sq_mul_cos_cube_div_three`: for `Re s > 0`,
  `t ↦ exp(-s t²) cos(t³/3)` is integrable on `ℝ`.
* `TauCeti.analyticOnNhd_integral_gaussian_cos` gives holomorphy on the slit plane.
* `TauCeti.airyAi_eq_gaussian_cos_integral`: DLMF 9.5.7.

For `x = c²` with `c > 0`, `TauCeti.integral_cexp_I_mul_cube_div_three_add_mul_add_mul_I`
expresses `2π Ai(x)` as an integral on the line `Im v = c`. Pairing the values at `t + c i`
and `-t + c i` gives twice the Gaussian-cosine integrand times `exp(-2c³/3)`.
The identity theorem extends the formula from positive reals to the slit plane.

## References

* NIST Digital Library of Mathematical Functions, §9.5(ii), <https://dlmf.nist.gov/9.5.ii>.

The Gaussian reduction and continuation are adapted from B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file `DLMF/Airy/IntegralRepresentations.lean`
(`IntegralRepresentation.gauss_real`, `IntegralRepresentation.oscillatory_shift`,
`IntegralRepresentation.norm_gauss_cos_le`, `IntegralRepresentation.integrable_gauss_cos`,
`airyAi_gaussian_cos_integral`). The contour shift here comes from `Airy.RealIntegral`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The Gaussian-cosine integrand is bounded by the Gaussian. -/
private theorem norm_cexp_neg_mul_sq_mul_cos_le (s : ℂ) (t : ℝ) :
    ‖cexp (-s * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3)‖ ≤ Real.exp (-s.re * t ^ 2) := by
  have hc : ‖Complex.cos ((t : ℂ) ^ 3 / 3)‖ ≤ 1 := by
    rw [show (t : ℂ) ^ 3 / 3 = ((t ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
      norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  rw [norm_mul, norm_cexp_neg_mul_sq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le hc

/-- For `Re s > 0`, `t ↦ exp(-s t²) cos(t³/3)` is integrable on `ℝ`. -/
theorem integrable_cexp_neg_mul_sq_mul_cos_cube_div_three {s : ℂ} (hs : 0 < s.re) :
    Integrable fun t : ℝ ↦ cexp (-s * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3) :=
  (integrable_exp_neg_mul_sq hs).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall (norm_cexp_neg_mul_sq_mul_cos_le s))

/-- The entire integrand `exp(i(v³/3 + x v))` of the cosine integral of `Ai`. -/
private noncomputable def airyOsc (x : ℝ) (v : ℂ) : ℂ := cexp (I * (v ^ 3 / 3 + x * v))

/-- For `x = c²`, the values of the integrand at `t + c i` and `-t + c i` sum to
`2 exp(-2c³/3) exp(-c t²) cos(t³/3)`. -/
private theorem airyOsc_add_airyOsc_neg_shift (c t : ℝ) :
    airyOsc (c ^ 2) (t + c * I) + airyOsc (c ^ 2) ((-t : ℝ) + c * I) =
      2 * cexp (-(2 / 3 * (c : ℂ) ^ 3)) *
        (cexp (-(c : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3)) := by
  have e (u : ℝ) : airyOsc (c ^ 2) (u + c * I) =
      cexp (-(2 / 3 * (c : ℂ) ^ 3) + -(c : ℂ) * (u : ℂ) ^ 2 + (u : ℂ) ^ 3 / 3 * I) := by
    rw [airyOsc, I_mul_cube_div_three_add_mul_add_mul_I]
    congr 1
    push_cast
    ring
  rw [e t, e (-t), Complex.cos, exp_add, exp_add, exp_add, exp_add]
  push_cast
  ring_nf

/-- The Gaussian integral of `Ai` at `c²` from the horizontal line at height `c > 0`. -/
private theorem airyAi_ofReal_sq_eq {c : ℝ} (hc : 0 < c) :
    airyAi ((c ^ 2 : ℝ) : ℂ) = cexp (-(2 / 3 * (c : ℂ) ^ 3)) / π *
      ∫ t in Ioi (0 : ℝ), cexp (-(c : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3) := by
  have h := integral_cexp_I_mul_cube_div_three_add_mul_add_mul_I hc (c ^ 2)
  rw [integral_eq_setIntegral_Ioi_add_comp_neg
    (integrable_cexp_I_mul_cube_div_three_add_mul_add_mul_I hc (c ^ 2)),
    Real.ofReal_real_airyAi] at h
  -- Fold both exponentials into airyOsc so the paired shift lemma matches under the integral.
  change (∫ t in Ioi (0 : ℝ), airyOsc (c ^ 2) (t + c * I) +
    airyOsc (c ^ 2) ((-t : ℝ) + c * I)) = _ at h
  simp_rw [airyOsc_add_airyOsc_neg_shift] at h
  rw [integral_const_mul] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff hπ]
  linear_combination -h / 2

/-- The Gaussian-cosine integral is holomorphic in `z` on the slit plane. -/
theorem analyticOnNhd_integral_gaussian_cos : AnalyticOnNhd ℂ (fun w : ℂ ↦
    ∫ t in Ioi (0 : ℝ), cexp (-w ^ (1 / 2 : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3))
    slitPlane := by
  refine analyticOnNhd_integral_of_dominated isOpen_slitPlane
    (fun w _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (fun w hw ↦ ?_)
    (Eventually.of_forall fun t w hw ↦ ((((differentiableAt_id.cpow_const hw).neg.mul_const
      _).cexp).mul_const _).differentiableWithinAt)
  have hpos := (cpow_one_half_re_pos_iff w).mpr hw
  have hcont : ContinuousAt (fun v : ℂ ↦ (v ^ (1 / 2 : ℂ)).re) w :=
    continuous_re.continuousAt.comp (continuousAt_cpow_const hw)
  refine ⟨_, hcont.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hpos)),
    fun t ↦ Real.exp (-((w ^ (1 / 2 : ℂ)).re / 2) * t ^ 2),
    (integrable_exp_neg_mul_sq (half_pos hpos)).integrableOn,
    Eventually.of_forall fun t v hv ↦ (norm_cexp_neg_mul_sq_mul_cos_le _ t).trans ?_⟩
  simp only [mem_preimage, mem_Ioi] at hv
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])

/-- **The Gaussian integral of `Ai`** (DLMF 9.5.7). For `z` in the slit plane `|arg z| < π`,
writing `ζ = (2/3) z^(3/2)` with principal powers,
`Ai(z) = (e^(-ζ)/π) ∫₀^∞ exp(-z^(1/2) t²) cos(t³/3) dt`; the integral converges absolutely
(`TauCeti.integrable_cexp_neg_mul_sq_mul_cos_cube_div_three`, since `Re z^(1/2) > 0`). -/
theorem airyAi_eq_gaussian_cos_integral {z : ℂ} (hz : z ∈ slitPlane) :
    airyAi z = cexp (-((2 / 3 : ℂ) * z ^ (3 / 2 : ℂ))) / π *
      ∫ t in Ioi (0 : ℝ),
        cexp (-z ^ (1 / 2 : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3) := by
  have hG : AnalyticOnNhd ℂ (fun w : ℂ ↦ cexp (-((2 / 3 : ℂ) * w ^ (3 / 2 : ℂ))) / π *
      ∫ t in Ioi (0 : ℝ), cexp (-w ^ (1 / 2 : ℂ) * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3))
      slitPlane := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_slitPlane
    exact ((((differentiableAt_id.cpow_const hw).const_mul _).neg.cexp.div_const _).mul
      (analyticOnNhd_integral_gaussian_cos w hw).differentiableAt).differentiableWithinAt
  refine AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq (f := airyAi)
    (fun w _ ↦ differentiable_airyAi.analyticAt w) hG (fun x hx0 ↦ ?_) hz
  have h := airyAi_ofReal_sq_eq (Real.sqrt_pos.mpr hx0)
  rw [Real.sq_sqrt hx0.le] at h
  have h12 := (ofReal_sqrt_eq_cpow hx0.le).symm
  have h32 : (x : ℂ) ^ (3 / 2 : ℂ) = (√x : ℂ) ^ 3 := by
    rw [show (3 / 2 : ℂ) = 1 / 2 * ↑(3 : ℕ) by norm_num, cpow_mul_nat, h12]
  rw [h, h12, h32]

end TauCeti
