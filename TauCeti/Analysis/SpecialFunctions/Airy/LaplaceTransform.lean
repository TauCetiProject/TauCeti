/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.Airy.Basic
import TauCeti.Analysis.LaplaceTransform.TwoSided
import TauCeti.Analysis.SpecialFunctions.Airy.CubicIntegral
import TauCeti.Analysis.SpecialFunctions.Airy.Equation
import TauCeti.Analysis.SpecialFunctions.Airy.RealIntegral
import TauCeti.Analysis.SpecialFunctions.Airy.Recessive
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Laplace transforms of the Airy function `Ai`

For `Re p > 0` the function `t ↦ e^{pt} Ai(t)` is integrable on `ℝ`, and (DLMF 9.10.13)

`∫_ℝ e^{pt} Ai(t) dt = e^{p³/3}`.

For every complex `p` the function `t ↦ e^{−pt} Ai(t)` is integrable on `(0, ∞)`, and
(DLMF 9.10.14)

`∫₀^∞ e^{−pt} Ai(t) dt =
  e^{−p³/3} (1/3 − 3^{−4/3} p 𝐌(1/3, 4/3, p³/3) + 3^{−5/3} p² 𝐌(2/3, 5/3, p³/3))`,

where `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` is Olver's regularized Kummer function.

## Main results

* `TauCeti.integrable_cexp_mul_airyAi`, `TauCeti.integral_cexp_mul_airyAi`: the two-sided
  transform, DLMF 9.10.13.
* `TauCeti.hasLaplace_airyAi`: the one-sided transform, DLMF 9.10.14, with the two parts
  `TauCeti.integrableOn_cexp_neg_mul_airyAi_Ioi` and `TauCeti.integral_cexp_neg_mul_airyAi_Ioi`.

## Proof

On the line `Im w = κ > 0` the contour integral of `Ai` says that `x ↦ 2π e^{κx} Ai(x)` is the
Fourier transform `x ↦ ∫ e^{ixt} G(t) dt` of `G(t) = exp(i (t + iκ)³/3)`. Fourier inversion gives
`∫_ℝ e^{(κ − iθ)x} Ai(x) dx = G(θ)`, which is 9.10.13 at `p = κ − iθ`.

By Airy's equation and two integrations by parts, `L(p) = ∫₀^∞ e^{−pt} Ai(t) dt` satisfies
`L′(p) = −p² L(p) + p Ai(0) + Ai′(0)`, so `e^{p³/3} L(p)` is the primitive of
`e^{p³/3} (p Ai(0) + Ai′(0))` with value `L(0) = 1/3` at `0`. The primitive is read off from
`a 𝐌(a, a + 1, z) + z ∂𝐌(a, a + 1, z)/∂z = e^z/Γ(a)` at `a = 1/3` and `a = 2/3`.

## References

* NIST Digital Library of Mathematical Functions, §9.10(v), <https://dlmf.nist.gov/9.10.v>.

The statements, and the proof of the one-sided transform by the differential equation in `p`, are
adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Airy/Integrals/PrimitivesAndLaplace.lean` (`airyAi_bilateral_laplace`) and
`DLMF/Airy/Integrals/HalfLineLaplace/LaplaceTransforms.lean` (`airyAi_laplace`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-! ### The two-sided transform -/

/-- `t ↦ Ai(t)` on the real line, as a complex function, decays superexponentially. -/
private theorem superexponentialDecay_airyAi_ofReal :
    SuperexponentialDecay fun t : ℝ ↦ airyAi t := by
  simpa only [Real.ofReal_real_airyAi, RCLike.ofReal_eq_complex_ofReal] using
    superexponentialDecay_airyAi.ofReal ℂ

/-- For `Re p > 0` the function `t ↦ e^{pt} Ai(t)` is integrable on the real line. -/
theorem integrable_cexp_mul_airyAi {p : ℂ} (hp : 0 < p.re) :
    Integrable fun t : ℝ ↦ cexp (p * t) * airyAi t := by
  have hd := superexponentialDecay_airyAi_ofReal.cexp_smul p
  obtain ⟨C, hC⟩ := Real.exists_forall_abs_airyAi_le
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine .union ?_ (hd.integrableOn_Ioi 0)
  refine ((integrableOn_exp_mul_Iic hp 0).mul_const C).mono' hd.continuous.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_exp, re_mul_ofReal, ← Real.ofReal_real_airyAi, norm_real]
  exact mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le

/-- **The two-sided Laplace transform of `Ai`** (DLMF 9.10.13): `∫_ℝ e^{pt} Ai(t) dt = e^{p³/3}`
for `Re p > 0`. -/
theorem integral_cexp_mul_airyAi {p : ℂ} (hp : 0 < p.re) :
    ∫ t : ℝ, cexp (p * t) * airyAi t = cexp (p ^ 3 / 3) := by
  set G : ℝ → ℂ := fun t ↦ cexp (I * ((t + p.re * I) ^ 3 / 3)) with hG
  have hF (x : ℝ) : fourierLaplace G ((0 : ℝ) + x * I) =
      2 * π * (cexp (p.re * x) * airyAi x) := by
    rw [fourierLaplace_def, mul_left_comm, ← Real.ofReal_real_airyAi,
      ← integral_cexp_I_mul_cube_div_three_add_mul_add_mul_I hp x, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hG, ← exp_add]
    congr 1
    push_cast
    linear_combination (-(p.re : ℂ) * x) * I_sq
  have hint : Integrable fun x : ℝ ↦ fourierLaplace G ((0 : ℝ) + x * I) := by
    simp only [hF]
    exact (integrable_cexp_mul_airyAi (p := p.re) (by simpa using hp)).const_mul _
  have hGi : Integrable fun t : ℝ ↦ G t * cexp ((0 : ℝ) * t) := by
    simpa [hG] using integrable_cexp_I_mul_cube_div_three_add_mul_add_mul_I hp 0
  have h := fourierLaplace_inversion (θ := -p.im)
    (Continuous.continuousAt (by fun_prop : Continuous G)) hGi hint
  have hGp : G (-p.im) = cexp (p ^ 3 / 3) := by
    have hw : ((-p.im : ℝ) : ℂ) + p.re * I = I * p := by
      conv_rhs => rw [← re_add_im p]
      push_cast
      linear_combination (-(p.im : ℂ)) * I_sq
    simp only [hG, hw]
    congr 1
    linear_combination (p ^ 3 / 3 * (I ^ 2 - 1)) * I_sq
  rw [← hGp, ← h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hπ : ((2 * π)⁻¹ : ℝ) * (2 * π : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (by simp [Real.pi_ne_zero])
  have he : cexp (p * x) = cexp (p.re * x) * cexp (-((0 : ℝ) + x * I) * (-p.im : ℝ)) := by
    rw [← exp_add]
    congr 1
    conv_lhs => rw [← re_add_im p]
    push_cast
    ring
  simp only [hF, he]
  linear_combination (-(cexp (p.re * x) * cexp (-((0 : ℝ) + x * I) * (-p.im : ℝ)) * airyAi x)) * hπ

/-! ### The one-sided transform -/

/-- The derivative of the Kummer combination of DLMF 9.10.14 is `e^{q³/3} (q Ai(0) + Ai′(0))`. -/
private theorem hasDerivAt_kummer_combination (q : ℂ) :
    HasDerivAt (fun q ↦ 1 / 3 -
        (3 : ℂ) ^ (-4 / 3 : ℂ) * q * regularizedHGFun {1 / 3} {4 / 3} (q ^ 3 / 3) +
        (3 : ℂ) ^ (-5 / 3 : ℂ) * q ^ 2 * regularizedHGFun {2 / 3} {5 / 3} (q ^ 3 / 3))
      (cexp (q ^ 3 / 3) * (q * airyAi 0 + deriv airyAi 0)) q := by
  have hz : HasDerivAt (fun q : ℂ ↦ q ^ 3 / 3) (q ^ 2) q :=
    ((hasDerivAt_pow 3 q).div_const 3).congr_deriv (by push_cast; ring)
  have hM (a b : ℂ) := (hasDerivAt_regularizedHGFun_singleton a b (q ^ 3 / 3)).comp q hz
  -- `a 𝐌(a, a + 1, z) + z ∂𝐌(a, a + 1, z)/∂z = 𝐌(a, a, z) = e^z/Γ(a)`
  have h1 := regularizedHGFun_singleton_sub_mul (1 / 3) (1 / 3) (q ^ 3 / 3)
  have h2 := regularizedHGFun_singleton_sub_mul (2 / 3) (2 / 3) (q ^ 3 / 3)
  rw [regularizedHGFun_singleton_self, show (1 / 3 + 1 : ℂ) = 4 / 3 by norm_num,
    show (1 / 3 + 2 : ℂ) = 7 / 3 by norm_num] at h1
  rw [regularizedHGFun_singleton_self, show (2 / 3 + 1 : ℂ) = 5 / 3 by norm_num,
    show (2 / 3 + 2 : ℂ) = 8 / 3 by norm_num] at h2
  have e1 : (3 : ℂ) ^ (-1 / 3 : ℂ) = 3 * (3 : ℂ) ^ (-4 / 3 : ℂ) := by
    rw [show (-1 / 3 : ℂ) = 1 + -4 / 3 by norm_num, cpow_add _ _ three_ne_zero, cpow_one]
  have e2 : (3 : ℂ) ^ (-2 / 3 : ℂ) = 3 * (3 : ℂ) ^ (-5 / 3 : ℂ) := by
    rw [show (-2 / 3 : ℂ) = 1 + -5 / 3 by norm_num, cpow_add _ _ three_ne_zero, cpow_one]
  refine (((((hasDerivAt_id' q).const_mul _).mul (hM (1 / 3) (4 / 3))).const_sub _).add
    (((hasDerivAt_pow 2 q).const_mul _).mul (hM (2 / 3) (5 / 3)))).congr_deriv ?_
  rw [airyAi_zero, deriv_airyAi_zero, e1, e2, show (1 / 3 + 1 : ℂ) = 4 / 3 by norm_num,
    show (4 / 3 + 1 : ℂ) = 7 / 3 by norm_num, show (2 / 3 + 1 : ℂ) = 5 / 3 by norm_num,
    show (5 / 3 + 1 : ℂ) = 8 / 3 by norm_num]
  simp only [Function.comp_apply]
  push_cast
  linear_combination (3 * (3 : ℂ) ^ (-4 / 3 : ℂ)) * h1 -
    (3 * (3 : ℂ) ^ (-5 / 3 : ℂ) * q) * h2

/-- The transform `L(p) = ∫₀^∞ e^{−pt} Ai(t) dt` satisfies `L′ = −p² L + p Ai(0) + Ai′(0)`. -/
private theorem hasDerivAt_laplace_airyAi (p : ℂ) :
    HasDerivAt (fun p : ℂ ↦ ∫ t : ℝ in Ioi 0, cexp (-p * t) • airyAi t)
      (-p ^ 2 * (∫ t : ℝ in Ioi 0, cexp (-p * t) • airyAi t) + (p * airyAi 0 + deriv airyAi 0))
      p := by
  have hA := superexponentialDecay_airyAi_ofReal
  have hA' : SuperexponentialDecay fun t : ℝ ↦ deriv airyAi t := by
    simpa only [Real.ofReal_deriv_real_airyAi, RCLike.ofReal_eq_complex_ofReal] using
      superexponentialDecay_deriv_airyAi.ofReal ℂ
  have h1 := hasLaplace_deriv hA.continuous.continuousWithinAt
    (fun t _ ↦ (differentiable_airyAi t).hasDerivAt.comp_ofReal)
    ((hA.cexp_smul (-p)).integrableOn_Ioi 0).hasLaplace ((hA'.cexp_smul (-p)).integrableOn_Ioi 0)
  have h2 := hasLaplace_deriv hA'.continuous.continuousWithinAt
    (fun t _ ↦ (hasDerivAt_deriv_of_airy_ode differentiable_airyAi airyAi_ode t).comp_ofReal)
    h1 ((SuperexponentialDecay.cexp_smul (by simpa using hA.id_smul) (-p)).integrableOn_Ioi 0)
  have h3 := h2.neg.congr_ae (g := fun t : ℝ ↦ -(t : ℂ) • airyAi t) (.of_forall fun t ↦ by simp)
  refine (hasDerivAt_of_hasLaplace
    (.of_forall fun w ↦ ((hA.cexp_smul (-w)).integrableOn_Ioi 0).hasLaplace) h3).congr_deriv ?_
  simp only [smul_eq_mul, ofReal_zero]
  ring

/-- **The one-sided Laplace transform of `Ai`** (DLMF 9.10.14), for every complex `p`:
`∫₀^∞ e^{−pt} Ai(t) dt` converges absolutely and equals
`e^{−p³/3} (1/3 − 3^{−4/3} p 𝐌(1/3, 4/3, p³/3) + 3^{−5/3} p² 𝐌(2/3, 5/3, p³/3))`. -/
theorem hasLaplace_airyAi (p : ℂ) :
    HasLaplace (fun t : ℝ ↦ airyAi t) p (cexp (-(p ^ 3 / 3)) * (1 / 3 -
      (3 : ℂ) ^ (-4 / 3 : ℂ) * p * regularizedHGFun {1 / 3} {4 / 3} (p ^ 3 / 3) +
      (3 : ℂ) ^ (-5 / 3 : ℂ) * p ^ 2 * regularizedHGFun {2 / 3} {5 / 3} (p ^ 3 / 3))) := by
  refine .intro ((superexponentialDecay_airyAi_ofReal.cexp_smul (-p)).integrableOn_Ioi 0) ?_
  -- `e^{q³/3} L(q)` and the Kummer combination have the same derivative.
  have hE (q : ℂ) : HasDerivAt (fun q : ℂ ↦ cexp (q ^ 3 / 3)) (cexp (q ^ 3 / 3) * q ^ 2) q :=
    ((hasDerivAt_pow 3 q).div_const 3).cexp.congr_deriv (by push_cast; ring)
  have hD (q : ℂ) := ((hE q).mul (hasDerivAt_laplace_airyAi q)).sub
    (hasDerivAt_kummer_combination q)
  have h := is_const_of_deriv_eq_zero (fun q ↦ (hD q).differentiableAt)
    (fun q ↦ (hD q).deriv.trans (by ring)) p 0
  have h0 : ∫ t : ℝ in Ioi 0, airyAi t = 1 / 3 := by
    simp only [← Real.ofReal_real_airyAi]
    rw [integral_complex_ofReal, Real.integral_airyAi_Ioi]
    norm_num
  simp only [Pi.sub_apply, Pi.mul_apply, neg_zero, zero_mul, exp_zero, one_smul, h0, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero, one_mul, sub_zero,
    add_zero, sub_self] at h
  rw [exp_neg, eq_inv_mul_iff_mul_eq₀ (exp_ne_zero _)]
  exact sub_eq_zero.1 h

/-- For every complex `p` the function `t ↦ e^{−pt} Ai(t)` is integrable on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_airyAi_Ioi (p : ℂ) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(p * t)) * airyAi t) (Ioi 0) := by
  simpa only [neg_mul, smul_eq_mul] using (hasLaplace_airyAi p).integrableOn

/-- **The one-sided Laplace transform of `Ai`** (DLMF 9.10.14), as an integral. -/
theorem integral_cexp_neg_mul_airyAi_Ioi (p : ℂ) :
    ∫ t : ℝ in Ioi 0, cexp (-(p * t)) * airyAi t = cexp (-(p ^ 3 / 3)) * (1 / 3 -
      (3 : ℂ) ^ (-4 / 3 : ℂ) * p * regularizedHGFun {1 / 3} {4 / 3} (p ^ 3 / 3) +
      (3 : ℂ) ^ (-5 / 3 : ℂ) * p ^ 2 * regularizedHGFun {2 / 3} {5 / 3} (p ^ 3 / 3)) := by
  simpa only [neg_mul, smul_eq_mul] using (hasLaplace_airyAi p).integral_eq

end TauCeti
