/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Examples.Analysis.ODE.DiracSystem.HermiteBiehler

/-!
# Checks for the Weyl function: the free case

For the zero potential the fundamental matrix is `[[cos tz, -sin tz], [sin tz, cos tz]]`
(`TauCeti.diracFundamentalMatrix_zero_potential`), so `E(t, z) = e^{-itz}`,
`E~(t, z) = -i e^{-itz}` and `-E~/E = i` for every `t`. Explicit free-case (zero potential)
computations of the Weyl function and the Weyl disc:

* `diracFundamentalMatrix_zero_potential_mulVec_I`,
  `integrableOn_norm_sq_diracFundamentalMatrix_zero_potential_mulVec_I`:
  `Φ + iΘ = (i e^{itz}, e^{itz})`, which is square-integrable on `(0, ∞)` for `Im z > 0`, as
  `m = i` (`TauCeti.diracWeylFunction_zero_potential`);
* `diracFundamentalMatrix_zero_potential_mulVec_neg_I`,
  `not_integrableOn_norm_sq_diracFundamentalMatrix_zero_potential_mulVec_neg_I`:
  `Φ - iΘ = (-i e^{-itz}, e^{-itz})`, which is not square-integrable;
* `diracWeylDisc_zero_potential`: the Weyl disc is `|w - i| ≤ e^{-2t Im z} |w + i|`;
* `integral_norm_sq_diracFundamentalMatrix_zero_potential`,
  `inv_two_mul_im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential`,
  `tendsto_inv_two_mul_im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential`: the radius
  `1 / (2 Im z ∫₀ᵗ |Θ(s, z)|² ds)` of the Weyl disc (`TauCeti.diracWeylDisc_eq_closedBall`) is
  `1 / sinh(2t Im z)`, since `|cos w|² + |sin w|² = cosh(2 Im w)`
  (`Complex.sq_norm_cos_add_sq_norm_sin`), and it tends to `0` as `t → ∞`.
-/

public section

open MeasureTheory Set Matrix Complex ComplexConjugate Filter Topology

namespace TauCeti.Examples.DiracWeylFunction

variable {t : ℝ} {z : ℂ}

/-- In the free case, `Φ + iΘ = (i e^{itz}, e^{itz})`. -/
theorem diracFundamentalMatrix_zero_potential_mulVec_I (t : ℝ) (z : ℂ) :
    diracFundamentalMatrix 0 t z *ᵥ ![I, 1] = ![I * exp (I * (t * z)), exp (I * (t * z))] := by
  rw [diracFundamentalMatrix_zero_potential, show I * (t * z) = t * z * I by ring, exp_mul_I]
  ext i
  fin_cases i
  · simp [mulVec, dotProduct]
    linear_combination (-sin (t * z)) * I_sq
  · simp [mulVec, dotProduct]
    ring

/-- In the free case, `Φ - iΘ = (-i e^{-itz}, e^{-itz})`. -/
theorem diracFundamentalMatrix_zero_potential_mulVec_neg_I (t : ℝ) (z : ℂ) :
    diracFundamentalMatrix 0 t z *ᵥ ![-I, 1] =
      ![-I * exp (-I * (t * z)), exp (-I * (t * z))] := by
  rw [diracFundamentalMatrix_zero_potential, show -I * (t * z) = -(t * z) * I by ring, exp_mul_I,
    cos_neg, sin_neg]
  ext i
  fin_cases i
  · simp [mulVec, dotProduct]
    linear_combination (-sin (t * z)) * I_sq
  · simp [mulVec, dotProduct]
    ring

/-- In the free case, `Φ + iΘ` is square-integrable on `(0, ∞)` for `Im z > 0`. -/
theorem integrableOn_norm_sq_diracFundamentalMatrix_zero_potential_mulVec_I
    (hz : 0 < z.im) :
    IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix 0 s z *ᵥ ![I, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix 0 s z *ᵥ ![I, 1]) 1‖ ^ 2) (Ioi 0) := by
  have hq : LocallyIntegrableOn (0 : ℝ → ℂ) (Ici 0) := locallyIntegrableOn_zero
  rw [← diracWeylFunction_zero_potential hz]
  exact (integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff hq hz).2 rfl

/-- In the free case, `Φ - iΘ` is not square-integrable on `(0, ∞)` for `Im z > 0`. -/
theorem not_integrableOn_norm_sq_diracFundamentalMatrix_zero_potential_mulVec_neg_I
    (hz : 0 < z.im) :
    ¬ IntegrableOn (fun s ↦ ‖(diracFundamentalMatrix 0 s z *ᵥ ![-I, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix 0 s z *ᵥ ![-I, 1]) 1‖ ^ 2) (Ioi 0) := fun h ↦ by
  have hq : LocallyIntegrableOn (0 : ℝ → ℂ) (Ici 0) := locallyIntegrableOn_zero
  have := (integrableOn_norm_sq_diracFundamentalMatrix_mulVec_iff hq hz).1 h
  rw [diracWeylFunction_zero_potential hz] at this
  have h' := congrArg im this
  norm_num at h'

/-- In the free case, the Weyl disc is `D_t(z) = {w | |w - i| ≤ e^{-2t Im z} |w + i|}`. -/
theorem diracWeylDisc_zero_potential (ht : 0 ≤ t) (z : ℂ) :
    diracWeylDisc 0 t z = {w | ‖w - I‖ ≤ Real.exp (-2 * t * z.im) * ‖w + I‖} := by
  ext w
  have hq : IntegrableOn (0 : ℝ → ℂ) (Icc 0 t) := integrableOn_zero
  rw [mem_diracWeylDisc_iff_norm_le hq ht,
    Examples.DiracSystem.conj_diracHermiteBiehler_zero_potential_conj,
    Examples.DiracSystem.conj_diracHermiteBiehlerDirichlet_zero_potential_conj,
    diracHermiteBiehler_zero_potential, diracHermiteBiehlerDirichlet_zero_potential, mem_ofPred_eq]
  -- `E~ + wE = e^{-itz} (w - i)` and `E~# + wE# = e^{itz} (w + i)`.
  have h1 : -I * exp (-I * (t * z)) + w * exp (-I * (t * z)) =
      exp (-I * (t * z)) * (w - I) := by ring
  have h2 : I * exp (I * (t * z)) + w * exp (I * (t * z)) = exp (I * (t * z)) * (w + I) := by
    ring
  have hn1 : ‖exp (-I * (t * z))‖ = Real.exp (t * z.im) := by rw [norm_exp]; simp
  have hn2 : ‖exp (I * (t * z))‖ = Real.exp (-(t * z.im)) := by rw [norm_exp]; simp
  have he : Real.exp (t * z.im) * Real.exp (-2 * t * z.im) = Real.exp (-(t * z.im)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2, norm_mul, norm_mul, hn1, hn2,
    ← mul_le_mul_iff_of_pos_left (Real.exp_pos (t * z.im)) (b := ‖w - I‖), ← mul_assoc, he]

/-- In the free case, `∫₀ᵗ |Θ(s, z)|² ds = sinh(2t Im z) / (2 Im z)` for `Im z ≠ 0`. -/
theorem integral_norm_sq_diracFundamentalMatrix_zero_potential (z : ℂ) (hz : z.im ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix 0 s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix 0 s z 1 0‖ ^ 2) =
      Real.sinh (2 * t * z.im) / (2 * z.im) := by
  have h (s : ℝ) : ‖diracFundamentalMatrix 0 s z 0 0‖ ^ 2 +
      ‖diracFundamentalMatrix 0 s z 1 0‖ ^ 2 = Real.cosh (2 * s * z.im) := by
    rw [diracFundamentalMatrix_zero_potential]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    rw [Complex.sq_norm_cos_add_sq_norm_sin]
    simp [mul_assoc]
  simp_rw [h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ Real.sinh (2 * s * z.im) / (2 * z.im)) (fun s _ ↦ ?_)
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.cosh (2 * s * z.im)).intervalIntegrable 0 t)]
  · simp
  · have := (HasDerivAt.sinh (((hasDerivAt_id s).const_mul 2).mul_const z.im)).div_const
      (2 * z.im)
    refine this.congr_deriv ?_
    simp only [id, mul_one]
    field_simp

/-- In the free case the radius `1 / (2 Im z ∫₀ᵗ |Θ(s, z)|² ds)` of the Weyl disc
(`TauCeti.diracWeylDisc_eq_closedBall`) is `1 / sinh(2t Im z)`. -/
theorem inv_two_mul_im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential (z : ℂ)
    (hz : z.im ≠ 0) (t : ℝ) :
    (2 * z.im * ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix 0 s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix 0 s z 1 0‖ ^ 2))⁻¹ =
      (Real.sinh (2 * t * z.im))⁻¹ := by
  rw [integral_norm_sq_diracFundamentalMatrix_zero_potential z hz,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hz)]

/-- In the free case the radius `1 / (2 Im z ∫₀ᵗ |Θ(s, z)|² ds)` of the Weyl disc
(`TauCeti.diracWeylDisc_eq_closedBall`) tends to `0` as `t → ∞`, for `Im z > 0`. -/
theorem tendsto_inv_two_mul_im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential
    (hz : 0 < z.im) :
    Tendsto (fun t : ℝ ↦ (2 * z.im * ∫ s in (0 : ℝ)..t,
      (‖diracFundamentalMatrix 0 s z 0 0‖ ^ 2 + ‖diracFundamentalMatrix 0 s z 1 0‖ ^ 2))⁻¹)
      atTop (𝓝 0) := by
  simp_rw [inv_two_mul_im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential z hz.ne']
  have hsinh : Tendsto Real.sinh atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun x hx ↦ Real.self_le_sinh_iff.2 hx)
      tendsto_id
  refine tendsto_inv_atTop_zero.comp (hsinh.comp ?_)
  exact (tendsto_id.const_mul_atTop' two_pos).atTop_mul_const hz

end TauCeti.Examples.DiracWeylFunction
