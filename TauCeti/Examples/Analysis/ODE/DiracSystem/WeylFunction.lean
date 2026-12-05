/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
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
  (`Complex.sq_norm_cos_add_sq_norm_sin`), and it tends to `0` as `t → ∞`;
* `diracWeylDisc_zero_potential_eq_closedBall`: for `t > 0` and `Im z > 0` the Weyl disc is the
  closed disc with centre `i coth(2t Im z)` and radius `1 / sinh(2t Im z)`;
* `im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential_mulVec_I`: at `w = i = -E~/E`,
  `Im z ∫₀ᵗ |Φ + iΘ|² = 1 - e^{-2t Im z} < 1 = Im i`, so `i` satisfies the defining inequality of
  the disc strictly;
* `dist_I_lt_inv_sinh`, `zero_lt_dist_I`: `i` lies at distance `coth(2t Im z) - 1 > 0` from the
  centre, less than the radius, so it is an interior point and not the centre;
* `diracWeylDisc_free_check`: the instance `t = 1.7`, `z = 0.6 + 0.25i` of the roadmap, where
  `2t Im z = 0.85`.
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
  refine tendsto_inv_atTop_zero.comp (Real.tendsto_sinh_atTop.comp ?_)
  exact (tendsto_id.const_mul_atTop' two_pos).atTop_mul_const hz

/-! ### The free Weyl disc as a closed disc -/

/-- In the free case, `Im z ∫₀ᵗ |Φ + iΘ|² = 1 - e^{-2t Im z}`, the value of the defining
inequality of the Weyl disc at `w = i`. -/
theorem im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential_mulVec_I (z : ℂ) (t : ℝ) :
    z.im * ∫ s in (0 : ℝ)..t, (‖(diracFundamentalMatrix 0 s z *ᵥ ![I, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix 0 s z *ᵥ ![I, 1]) 1‖ ^ 2) = 1 - Real.exp (-2 * t * z.im) := by
  have h (s : ℝ) : ‖(diracFundamentalMatrix 0 s z *ᵥ ![I, 1]) 0‖ ^ 2 +
      ‖(diracFundamentalMatrix 0 s z *ᵥ ![I, 1]) 1‖ ^ 2 = 2 * Real.exp (-2 * s * z.im) := by
    have he : ‖exp (I * (s * z))‖ ^ 2 = Real.exp (-2 * s * z.im) := by
      rw [norm_exp, ← Real.exp_natCast_mul]
      simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, zero_mul, one_mul, zero_sub, mul_im,
        sub_zero, Nat.cast_ofNat]
      ring_nf
    rw [diracFundamentalMatrix_zero_potential_mulVec_I]
    simp only [cons_val_zero, cons_val_one, norm_mul, norm_I, one_mul, he]
    ring
  simp_rw [h]
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ -Real.exp (-2 * s * z.im)) (fun s _ ↦ ?_)
    ((by fun_prop : Continuous fun s : ℝ ↦ z.im * (2 * Real.exp (-2 * s * z.im))).intervalIntegrable
      0 t)]
  · simp only [mul_zero, zero_mul, Real.exp_zero]
    ring
  · have := ((((hasDerivAt_id s).const_mul (-2)).mul_const z.im).exp).neg
    refine this.congr_deriv ?_
    simp only [id, mul_one]
    ring

/-- In the free case, for `t > 0` and `Im z > 0`, the Weyl disc is the closed disc with centre
`i coth(2t Im z)` and radius `1 / sinh(2t Im z)`. -/
theorem diracWeylDisc_zero_potential_eq_closedBall (ht : 0 < t) (hz : 0 < z.im) :
    diracWeylDisc 0 t z = Metric.closedBall
      (I * (Real.cosh (2 * t * z.im) / Real.sinh (2 * t * z.im)))
      (Real.sinh (2 * t * z.im))⁻¹ := by
  rw [diracWeylDisc_eq_closedBall (q := 0) integrableOn_zero ht hz,
    inv_two_mul_im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential z hz.ne' t]
  congr 1
  simp only [diracHermiteBiehler_zero_potential, diracHermiteBiehlerDirichlet_zero_potential]
  set a := exp (-I * (t * z))
  set b := exp (-I * (t * conj z))
  have ha : ‖a‖ = Real.exp (t * z.im) := by simp [a, norm_exp]
  have hb : ‖b‖ = Real.exp (-(t * z.im)) := by simp [b, norm_exp]
  have hca : conj a * (-I * a) = -I * (‖a‖ ^ 2 : ℝ) := by
    rw [mul_left_comm, Complex.conj_mul']
    push_cast
    ring
  have hcb : b * conj (-I * b) = I * (‖b‖ ^ 2 : ℝ) := by
    rw [map_mul, map_neg, conj_I, neg_neg, mul_left_comm, Complex.mul_conj']
    push_cast
    ring
  have hs : 0 < Real.sinh (2 * t * z.im) := Real.sinh_pos_iff.2 (by positivity)
  have hcosh : Real.cosh (2 * t * z.im) = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
    rw [Real.cosh_eq, ha, hb, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    ring_nf
  have hsinh : Real.sinh (2 * t * z.im) = (‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 := by
    rw [Real.sinh_eq, ha, hb, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    ring_nf
  have : (‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) ≠ 0 := by
    intro h
    rw [hsinh, h, zero_div] at hs
    exact lt_irrefl 0 hs
  rw [hca, hcb, hcosh, hsinh]
  push_cast
  field_simp
  ring

/-- For `x > 0`, the point `i` lies at distance less than `1 / sinh x` from `i coth x`. -/
theorem dist_I_lt_inv_sinh {x : ℝ} (hx : 0 < x) :
    dist I (I * (Real.cosh x / Real.sinh x)) < (Real.sinh x)⁻¹ := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have hlt : Real.sinh x < Real.cosh x := Real.sinh_lt_cosh x
  have hdist : dist I (I * (Real.cosh x / Real.sinh x)) = Real.cosh x / Real.sinh x - 1 := by
    rw [dist_comm, dist_eq_norm, ← mul_sub_one, norm_mul, norm_I, one_mul,
      show (Real.cosh x : ℂ) / Real.sinh x - 1 = ((Real.cosh x / Real.sinh x - 1 : ℝ) : ℂ)
        by push_cast; ring, norm_real, Real.norm_of_nonneg]
    rw [sub_nonneg, le_div_iff₀ hs, one_mul]
    exact hlt.le
  have hce : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [hdist, div_sub_one hs.ne', div_lt_iff₀ hs, inv_mul_cancel₀ hs.ne', hce]
  exact Real.exp_lt_one_iff.2 (by linarith)

/-- For `x > 0`, `i` is not the centre `i coth x`: their distance `coth x - 1` is positive. -/
theorem zero_lt_dist_I {x : ℝ} (hx : 0 < x) :
    0 < dist I (I * (Real.cosh x / Real.sinh x)) := by
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  refine dist_pos.2 fun h ↦ (Real.sinh_lt_cosh x).ne ?_
  have h' : (1 : ℂ) = ((Real.cosh x / Real.sinh x : ℝ) : ℂ) := by
    have := congrArg (fun w ↦ w / I) h
    simpa [I_ne_zero] using this
  have h'' : Real.cosh x / Real.sinh x = 1 := by exact_mod_cast h'.symm
  rw [div_eq_one_iff_eq hs.ne'] at h''
  exact h''.symm

/-- **The roadmap's free-case Check at `t = 1.7`, `z = 0.6 + 0.25i`**: `2t Im z = 0.85`, the Weyl
disc is the closed disc with centre `i coth 0.85` and radius `1 / sinh 0.85`, the defining
inequality at `w = -E~/E = i` reads `1 - e^{-0.85} < 1 = Im i`, and `i` is an interior point of
the disc other than its centre. -/
theorem diracWeylDisc_free_check :
    diracWeylDisc 0 1.7 ⟨0.6, 0.25⟩ =
        Metric.closedBall (I * (Real.cosh 0.85 / Real.sinh 0.85)) (Real.sinh 0.85)⁻¹ ∧
      (⟨0.6, 0.25⟩ : ℂ).im * ∫ s in (0 : ℝ)..1.7,
        (‖(diracFundamentalMatrix 0 s ⟨0.6, 0.25⟩ *ᵥ ![I, 1]) 0‖ ^ 2 +
          ‖(diracFundamentalMatrix 0 s ⟨0.6, 0.25⟩ *ᵥ ![I, 1]) 1‖ ^ 2) = 1 - Real.exp (-0.85) ∧
      1 - Real.exp (-0.85) < I.im ∧
      0 < dist I (I * (Real.cosh 0.85 / Real.sinh 0.85)) ∧
      dist I (I * (Real.cosh 0.85 / Real.sinh 0.85)) < (Real.sinh 0.85)⁻¹ := by
  have h2 : (2 : ℝ) * 1.7 * (⟨0.6, 0.25⟩ : ℂ).im = 0.85 := by norm_num
  have hx : (0 : ℝ) < 0.85 := by norm_num
  refine ⟨?_, ?_, ?_, zero_lt_dist_I hx, dist_I_lt_inv_sinh hx⟩
  · rw [diracWeylDisc_zero_potential_eq_closedBall (by norm_num) (by norm_num), h2]
  · rw [im_mul_integral_norm_sq_diracFundamentalMatrix_zero_potential_mulVec_I, ← h2]
    ring_nf
  · rw [I_im]
    linarith [Real.exp_pos (-0.85)]

end TauCeti.Examples.DiracWeylFunction
