/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Distribution.SchwartzSpace.SingularWeight
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Fourier transform of the Riesz kernel

For `0 < α < n`, Gaussian subordination represents `‖x‖ ^ (α - n)` as a superposition of the
Gaussians `exp (-π t ‖x‖²)`. Their explicit Fourier transforms, together with Fubini's theorem and
the substitution `t ↦ t⁻¹`, give the weak Fourier identity

`∫ ‖x‖ ^ (α - n) φ(x) dx = A(n, α)⁻¹ ∫ ‖ξ‖ ^ (-α) 𝓕φ(ξ) dξ`

for every complex Schwartz function `φ`. Here
`A(n, α) = π ^ (α - n / 2) Γ((n - α) / 2) / Γ(α / 2)` is `rieszFourierConst n α`.
Both sides converge absolutely (`SchwartzMap.integrable_norm_rpow_mul_of_neg_finrank_lt`).

The argument follows N. S. Landkof, *Foundations of Modern Potential Theory*, (1.1.1)–(1.1.2),
using the Gaussian proof of the identity rather than Landkof's Bessel-function calculation.
-/

public section

open Complex Module MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Landkof's normalizing constant
`A(n, α) = π ^ (α - n / 2) Γ((n - α) / 2) / Γ(α / 2)`. Multiplication of the bare Riesz kernel
by this constant makes its Fourier transform `‖ξ‖ ^ (-α)`. -/
noncomputable def rieszFourierConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.pi ^ (α - (n : ℝ) / 2) * Real.Gamma (((n : ℝ) - α) / 2) / Real.Gamma (α / 2)

/-- The Riesz normalizing constant is positive in its potential-theoretic range. -/
theorem rieszFourierConst_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    0 < rieszFourierConst n α := by
  exact div_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))

/-- The Riesz normalizing constant is nonzero in its potential-theoretic range. -/
theorem rieszFourierConst_ne_zero {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    rieszFourierConst n α ≠ 0 :=
  (rieszFourierConst_pos hα hαn).ne'

/-- A Schwartz function is absolutely integrable against every power weight which is locally
integrable at the origin. -/
theorem _root_.SchwartzMap.integrable_norm_rpow_mul_of_neg_finrank_lt (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : -(finrank ℝ E : ℝ) < s) :
    Integrable (fun x : E ↦ ((‖x‖ ^ s : ℝ) : ℂ) * f x) := by
  refine (f.integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume hs).mono'
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_norm.pow_const s)).aestronglyMeasurable).mul
      f.continuous.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]
  exact le_rfl

section GaussianSubordination

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
  [BorelSpace E]

/-- The Gaussian `exp (-π t ‖x‖²)`, viewed as a complex function. -/
private noncomputable def gaussian (t : ℝ) (x : E) : ℂ :=
  Complex.exp (-(Real.pi * t : ℝ) * ‖x‖ ^ 2)

/-- The integrand in the Gaussian subordination formula for `‖x‖ ^ (-s)`. -/
private noncomputable def subordinationIntegrand (s : ℝ) (f : E → ℂ) (t : ℝ) (x : E) : ℂ :=
  (t ^ (s / 2 - 1) : ℝ) * gaussian t x * f x

private lemma gaussian_eq_ofReal (t : ℝ) (x : E) :
    gaussian t x = ((Real.exp (-(Real.pi * t) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [gaussian, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

private lemma gaussian_norm (t : ℝ) (x : E) :
    ‖gaussian t x‖ = Real.exp (-(Real.pi * t) * ‖x‖ ^ 2) := by
  rw [gaussian, Complex.norm_exp]
  norm_cast

private lemma subordinationIntegrand_norm {s : ℝ} {t : ℝ} (ht : 0 < t) (f : E → ℂ) (x : E) :
    ‖subordinationIntegrand s f t x‖ =
      t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2) * ‖f x‖ := by
  rw [subordinationIntegrand, norm_mul, norm_mul, Complex.norm_real, gaussian_norm,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _)]

/-- The one-dimensional Gamma integral underlying Gaussian subordination. -/
private lemma integral_rpow_mul_gaussian {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2) =
      (Real.pi * ‖x‖ ^ 2) ^ (-s / 2) * Real.Gamma (s / 2) := by
  have _hxnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
  simpa only [Real.rpow_one, mul_one, mul_neg, neg_mul, mul_assoc, mul_left_comm, mul_comm,
    div_one, sub_add_cancel, one_div, one_mul, neg_div] using
    integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := s / 2 - 1) (b := Real.pi * ‖x‖ ^ 2)
      one_pos (by linarith) (by positivity)

/-- Gaussian subordination of a negative power of the norm. -/
private lemma rpow_neg_norm_eq_integral_gaussian {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    (Real.pi ^ (s / 2) / Real.Gamma (s / 2)) *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2) =
      ‖x‖ ^ (-s) := by
  rw [integral_rpow_mul_gaussian hs hx, Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖x‖),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
  norm_num only [Nat.cast_ofNat]
  have hpow : (2 : ℝ) * (-s / 2) = -s := by ring
  rw [hpow]
  have hγ : Real.Gamma (s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hπ : Real.pi ^ (s / 2) * Real.pi ^ (-s / 2) = 1 := by
    rw [← Real.rpow_add Real.pi_pos, show s / 2 + -s / 2 = 0 by ring, Real.rpow_zero]
  calc
    _ = (Real.pi ^ (s / 2) * Real.pi ^ (-s / 2)) * ‖x‖ ^ (-s) := by
      field_simp [hγ]
    _ = _ := by rw [hπ, one_mul]

/-- The Gamma integral is absolutely convergent away from the origin. -/
private lemma integrableOn_rpow_mul_gaussian {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2))
      (Ioi 0) := by
  have _hxnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
  simpa only [Real.rpow_one, mul_one, mul_neg, neg_mul, mul_assoc, mul_left_comm, mul_comm] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s / 2 - 1)
      (b := Real.pi * ‖x‖ ^ 2) (by linarith) one_pos (by positivity)

end GaussianSubordination

private lemma integrable_subordinationIntegrand (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : 0 < s) (hsn : s < finrank ℝ E) :
    Integrable (Function.uncurry (subordinationIntegrand s (⇑f)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry (subordinationIntegrand s (⇑f)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    unfold Function.uncurry subordinationIntegrand gaussian
    fun_prop
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards [volume.ae_ne 0] with x hx
    refine ((integrableOn_rpow_mul_gaussian hs hx).ofReal.mul_const (f x)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
    simp [subordinationIntegrand, gaussian_eq_ofReal, mul_assoc]
  · have hw := f.integrable_norm_rpow_mul_norm_of_neg_finrank_lt volume
      (t := -s) (by linarith)
    refine (hw.const_mul (Real.pi ^ (-s / 2) * Real.Gamma (s / 2))).congr ?_
    filter_upwards [volume.ae_ne 0] with x hx
    symm
    calc
      ∫ t, ‖subordinationIntegrand s (⇑f) t x‖ ∂volume.restrict (Ioi 0) =
          ∫ t in Ioi (0 : ℝ),
            (t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2)) * ‖f x‖ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [subordinationIntegrand_norm ht]
      _ = (∫ t in Ioi (0 : ℝ),
            t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2)) * ‖f x‖ := by
        rw [integral_mul_const]
      _ = ((Real.pi * ‖x‖ ^ 2) ^ (-s / 2) * Real.Gamma (s / 2)) * ‖f x‖ := by
        rw [integral_rpow_mul_gaussian hs hx]
      _ = Real.pi ^ (-s / 2) * Real.Gamma (s / 2) * (‖x‖ ^ (-s) * ‖f x‖) := by
        rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖x‖), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg x)]
        norm_num only [Nat.cast_ofNat]
        rw [show (2 : ℝ) * (-s / 2) = -s by ring]
        ring

/-- The weak form of Gaussian subordination against a Schwartz function. -/
private lemma integral_rpow_mul_eq_integral_subordination (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : 0 < s) (hsn : s < finrank ℝ E) :
    ∫ x : E, ((‖x‖ ^ (-s) : ℝ) : ℂ) * f x =
      ((Real.pi ^ (s / 2) / Real.Gamma (s / 2) : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), (t ^ (s / 2 - 1) : ℝ) * ∫ x : E, gaussian t x * f x := by
  calc
    ∫ x : E, ((‖x‖ ^ (-s) : ℝ) : ℂ) * f x =
        ∫ x : E, ((Real.pi ^ (s / 2) / Real.Gamma (s / 2) : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), subordinationIntegrand s (⇑f) t x := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne 0] with x hx
      symm
      calc
        _ = ((Real.pi ^ (s / 2) / Real.Gamma (s / 2) : ℝ) : ℂ) *
            ∫ t in Ioi (0 : ℝ),
              (((t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2)) : ℝ) : ℂ) * f x := by
          congr 1
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
          simp [subordinationIntegrand, gaussian_eq_ofReal, mul_assoc]
        _ = ((Real.pi ^ (s / 2) / Real.Gamma (s / 2) : ℝ) : ℂ) *
            ((∫ t in Ioi (0 : ℝ),
              t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2) : ℝ) : ℂ) * f x := by
          rw [integral_mul_const]
          have hi :
              (∫ t in Ioi (0 : ℝ),
                (((t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2)) : ℝ) : ℂ)) =
                ((∫ t in Ioi (0 : ℝ),
                  t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2) : ℝ) : ℂ) := by
            simpa only [Complex.ofRealLI_apply] using
              (Complex.ofRealLI.integral_comp_comm (μ := volume.restrict (Ioi 0))
                (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-(Real.pi * t) * ‖x‖ ^ 2)))
          rw [hi, mul_assoc]
        _ = _ := by rw [← Complex.ofReal_mul, rpow_neg_norm_eq_integral_gaussian hs hx]
    _ = ((Real.pi ^ (s / 2) / Real.Gamma (s / 2) : ℝ) : ℂ) *
        ∫ x : E, ∫ t in Ioi (0 : ℝ), subordinationIntegrand s (⇑f) t x := by
      rw [integral_const_mul]
    _ = ((Real.pi ^ (s / 2) / Real.Gamma (s / 2) : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), ∫ x : E, subordinationIntegrand s (⇑f) t x := by
      rw [integral_integral_swap (integrable_subordinationIntegrand f hs hsn)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp [subordinationIntegrand, mul_assoc]

/-- The time-inverted subordination integrand, including the Jacobian of `t ↦ t⁻¹`. -/
private noncomputable def inverseSubordinationIntegrand (s : ℝ) (f : E → ℂ) (t : ℝ) (x : E) : ℂ :=
  (t ^ (-2 : ℝ) : ℝ) * subordinationIntegrand s f (t ^ (-1 : ℝ)) x

private lemma integrable_inverseSubordinationIntegrand (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : 0 < s) (hsn : s < finrank ℝ E) :
    Integrable (Function.uncurry (inverseSubordinationIntegrand s (⇑f)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hF := integrable_subordinationIntegrand f hs hsn
  have hmeas : AEStronglyMeasurable (Function.uncurry (inverseSubordinationIntegrand s (⇑f)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    unfold Function.uncurry inverseSubordinationIntegrand subordinationIntegrand gaussian
    exact ((Complex.continuous_ofReal.measurable.comp
      (measurable_fst.pow_const (-2))).aestronglyMeasurable).mul (by fun_prop)
  rw [integrable_prod_iff' hmeas]
  constructor
  · filter_upwards [hF.prod_left_ae] with x hx
    refine ((integrableOn_Ioi_comp_rpow_iff
      (fun t ↦ subordinationIntegrand s (⇑f) t x) (p := -1) (by norm_num)).2 hx).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
    simp only [abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num,
      Function.uncurry_apply_pair, inverseSubordinationIntegrand, Complex.real_smul]
  · refine hF.integral_norm_prod_right.congr (.of_forall fun x ↦ ?_)
    symm
    calc
      _ = ∫ t in Ioi (0 : ℝ),
          t ^ (-2 : ℝ) * ‖subordinationIntegrand s (⇑f) (t ^ (-1 : ℝ)) x‖ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Function.uncurry_apply_pair, inverseSubordinationIntegrand, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
      _ = _ := by
        simpa only [abs_neg, abs_one, neg_sub, sub_neg_eq_add, neg_add_cancel, one_mul,
          show (-1 : ℝ) - 1 = -2 by norm_num, smul_eq_mul,
          Function.uncurry_apply_pair] using
          integral_comp_rpow_Ioi (fun t ↦ ‖subordinationIntegrand s (⇑f) t x‖)
            (p := -1) (by norm_num)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma integral_inverseSubordinationIntegrand (s : ℝ) (f : E → ℂ) (x : E) :
    ∫ t in Ioi (0 : ℝ), inverseSubordinationIntegrand s f t x =
      ∫ t in Ioi (0 : ℝ), subordinationIntegrand s f t x := by
  simpa only [abs_neg, abs_one, neg_sub, sub_neg_eq_add, neg_add_cancel, one_mul,
    inverseSubordinationIntegrand, Complex.real_smul, show (-1 : ℝ) - 1 = -2 by norm_num] using
    integral_comp_rpow_Ioi (fun t ↦ subordinationIntegrand s f t x)
      (p := -1) (by norm_num)

private lemma integral_integral_inverseSubordinationIntegrand (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : 0 < s) (hsn : s < finrank ℝ E) :
    ∫ t in Ioi (0 : ℝ), ∫ x : E, inverseSubordinationIntegrand s (⇑f) t x =
      ∫ t in Ioi (0 : ℝ), ∫ x : E, subordinationIntegrand s (⇑f) t x := by
  calc
    _ = ∫ x : E, ∫ t in Ioi (0 : ℝ), inverseSubordinationIntegrand s (⇑f) t x :=
      integral_integral_swap (integrable_inverseSubordinationIntegrand f hs hsn)
    _ = ∫ x : E, ∫ t in Ioi (0 : ℝ), subordinationIntegrand s (⇑f) t x := by
      apply integral_congr_ae
      exact .of_forall fun x ↦ integral_inverseSubordinationIntegrand s (⇑f) x
    _ = _ := (integral_integral_swap (integrable_subordinationIntegrand f hs hsn)).symm

omit [Nontrivial E] in
private lemma integrable_gaussian {t : ℝ} (ht : 0 < t) : Integrable (gaussian (E := E) t) := by
  have hb : 0 < (((Real.pi * t : ℝ) : ℂ).re) := by
    simpa only [Complex.ofReal_re] using mul_pos Real.pi_pos ht
  unfold gaussian
  simpa only [SchwartzMap.coe_gaussian] using
    (SchwartzMap.gaussian (V := E) hb).integrable

omit [Nontrivial E] in
/-- The Fourier transform of `exp (-π t ‖x‖²)`, with a real power as its normalization. -/
private lemma fourier_gaussian {t : ℝ} (ht : 0 < t) (ξ : E) :
    𝓕 (gaussian (E := E) t) ξ =
      ((t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * gaussian t⁻¹ ξ := by
  have hb : 0 < (((Real.pi * t : ℝ) : ℂ).re) := by
    simpa only [Complex.ofReal_re] using mul_pos Real.pi_pos ht
  have hbase : (Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
    field_simp [Real.pi_ne_zero, ht.ne']
    simp [ht.ne']
  have hpow : ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ (finrank ℝ E / 2 : ℂ) =
      ((t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    have hexp : (finrank ℝ E / 2 : ℂ) = (((finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hbase, hexp, ← Complex.ofReal_cpow (inv_nonneg.2 ht.le)]
    congr 1
    rw [← Real.rpow_neg_one, ← Real.rpow_mul ht.le]
    congr 1
    ring
  unfold gaussian
  rw [fourier_gaussian_innerProductSpace hb, hpow]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero, ht.ne']

omit [Nontrivial E] in
/-- Fourier self-adjointness for a Gaussian and a Schwartz function. -/
private lemma integral_gaussian_mul_fourier (f : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    ∫ ξ : E, gaussian t ξ * 𝓕 (⇑f) ξ =
      ((t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ∫ x : E, gaussian t⁻¹ x * f x := by
  have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
    simp only [innerₗ_apply_apply]
    fun_prop
  have hg : Integrable (gaussian (E := E) t) volume := integrable_gaussian ht
  have hf : Integrable (⇑f) volume := f.integrable
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip Real.continuous_fourierChar hL
    hg hf
  rw [flip_innerₗ] at h
  simp only [smul_eq_mul] at h
  calc
    _ = ∫ ξ : E, 𝓕 (gaussian (E := E) t) ξ * f ξ := h.symm
    _ = ∫ ξ : E, ((t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * gaussian t⁻¹ ξ * f ξ := by
      apply integral_congr_ae
      exact .of_forall fun ξ ↦ by
        simpa only using congrArg (fun g : ℂ ↦ g * f ξ) (fourier_gaussian ht ξ)
    _ = _ := by simp_rw [mul_assoc]; rw [integral_const_mul]

private lemma integral_time_inversion_subordination (f : 𝓢(E, ℂ)) {s : ℝ}
    (hs : 0 < s) (hsn : s < finrank ℝ E) :
    ∫ t in Ioi (0 : ℝ), (t ^ (-s / 2 - 1) : ℝ) * ∫ x : E, gaussian t⁻¹ x * f x =
      ∫ t in Ioi (0 : ℝ), (t ^ (s / 2 - 1) : ℝ) * ∫ x : E, gaussian t x * f x := by
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∫ x : E, inverseSubordinationIntegrand s (⇑f) t x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun x ↦ ?_
      have hpow : t ^ (-2 : ℝ) * (t ^ (-1 : ℝ)) ^ (s / 2 - 1) = t ^ (-s / 2 - 1) := by
        rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
        congr 1
        ring
      simp only [inverseSubordinationIntegrand, subordinationIntegrand, ← mul_assoc,
        ← Complex.ofReal_mul, hpow]
      rw [Real.rpow_neg_one]
    _ = ∫ t in Ioi (0 : ℝ), ∫ x : E, subordinationIntegrand s (⇑f) t x :=
      integral_integral_inverseSubordinationIntegrand f hs hsn
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by simp [subordinationIntegrand, mul_assoc]

private lemma rieszFourierConst_inv_eq_subordination (n : ℕ) {α : ℝ}
    (hα : 0 < α) (hαn : α < n) :
    (rieszFourierConst n α)⁻¹ =
      (Real.pi ^ (((n : ℝ) - α) / 2) / Real.Gamma (((n : ℝ) - α) / 2)) *
        (Real.pi ^ (α / 2) / Real.Gamma (α / 2))⁻¹ := by
  have h₁ : Real.Gamma (((n : ℝ) - α) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h₂ : Real.Gamma (α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hπ : (Real.pi ^ (α - (n : ℝ) / 2)) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  rw [rieszFourierConst]
  field_simp [h₁, h₂, hπ]
  rw [← Real.rpow_add Real.pi_pos]
  congr 2
  ring

/-- Fourier subordination followed by Gaussian self-adjointness and time inversion. -/
private lemma integral_fourier_eq_integral_subordination (f : 𝓢(E, ℂ)) {α : ℝ}
    (hα : 0 < α) (hαn : α < finrank ℝ E) :
    ∫ ξ : E, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (⇑f) ξ =
      ((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), (t ^ (((finrank ℝ E : ℝ) - α) / 2 - 1) : ℝ) *
          ∫ x : E, gaussian t x * f x := by
  have hs : 0 < (finrank ℝ E : ℝ) - α := by linarith
  have hsn : (finrank ℝ E : ℝ) - α < finrank ℝ E := by linarith
  have hfreq :
      ∫ ξ : E, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (⇑f) ξ =
        ((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), (t ^ (α / 2 - 1) : ℝ) *
            ∫ ξ : E, gaussian t ξ * 𝓕 (⇑f) ξ := by
    simpa only [SchwartzMap.fourier_coe] using
      integral_rpow_mul_eq_integral_subordination (𝓕 f) hα hαn
  have hfreq' :
      ∫ ξ : E, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (⇑f) ξ =
        ((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ),
            (t ^ (-((finrank ℝ E : ℝ) - α) / 2 - 1) : ℝ) *
              ∫ x : E, gaussian t⁻¹ x * f x := by
    calc
      _ = ((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), (t ^ (α / 2 - 1) : ℝ) *
            ∫ ξ : E, gaussian t ξ * 𝓕 (⇑f) ξ := hfreq
      _ = ((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ), (t ^ (α / 2 - 1) : ℝ) *
            (((t ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
              ∫ x : E, gaussian t⁻¹ x * f x) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [integral_gaussian_mul_fourier f ht]
      _ = ((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ) *
          ∫ t in Ioi (0 : ℝ),
            (t ^ (-((finrank ℝ E : ℝ) - α) / 2 - 1) : ℝ) *
              ∫ x : E, gaussian t⁻¹ x * f x := by
        congr 1
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hpow : t ^ (α / 2 - 1) * t ^ (-(finrank ℝ E : ℝ) / 2) =
            t ^ (-((finrank ℝ E : ℝ) - α) / 2 - 1) := by
          rw [← Real.rpow_add ht]
          congr 1
          ring
        rw [← mul_assoc, ← Complex.ofReal_mul, hpow]
  rw [integral_time_inversion_subordination f hs hsn] at hfreq'
  exact hfreq'

omit [Nontrivial E] in
/-- **The Fourier transform of the Riesz kernel**, tested against Schwartz functions. For
`0 < α < n`,
`∫ ‖x‖ ^ (α - n) φ(x) dx = A(n, α)⁻¹ ∫ ‖ξ‖ ^ (-α) 𝓕φ(ξ) dξ`.
Both integrals converge absolutely by
`SchwartzMap.integrable_norm_rpow_mul_of_neg_finrank_lt`. -/
theorem integral_rpow_mul_eq_integral_fourier {α : ℝ}
    (hα : 0 < α) (hαn : α < finrank ℝ E) (f : 𝓢(E, ℂ)) :
    ∫ x : E, ((‖x‖ ^ (α - finrank ℝ E) : ℝ) : ℂ) * f x =
      ((rieszFourierConst (finrank ℝ E) α)⁻¹ : ℂ) *
        ∫ ξ : E, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (⇑f) ξ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hd : finrank ℝ E = 0 := finrank_zero_of_subsingleton
    rw [hd] at hαn
    norm_num at hαn
    exfalso
    linarith
  have hs : 0 < (finrank ℝ E : ℝ) - α := by linarith
  have hsn : (finrank ℝ E : ℝ) - α < finrank ℝ E := by linarith
  have hspace := integral_rpow_mul_eq_integral_subordination f hs hsn
  simp only [neg_sub] at hspace
  have hfreq := integral_fourier_eq_integral_subordination f hα hαn
  have hCα : ((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ) ≠ 0 := by
    have hreal : Real.pi ^ (α / 2) / Real.Gamma (α / 2) ≠ 0 :=
      div_ne_zero (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        (Real.Gamma_pos_of_pos (by linarith)).ne'
    exact_mod_cast hreal
  have hJ :
      (∫ t in Ioi (0 : ℝ),
        (t ^ (((finrank ℝ E : ℝ) - α) / 2 - 1) : ℝ) * ∫ x : E, gaussian t x * f x) =
        ((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ)⁻¹ *
          ∫ ξ : E, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (⇑f) ξ := by
    rw [hfreq, ← mul_assoc, inv_mul_cancel₀ hCα, one_mul]
  calc
    _ = ((Real.pi ^ (((finrank ℝ E : ℝ) - α) / 2) /
        Real.Gamma (((finrank ℝ E : ℝ) - α) / 2) : ℝ) : ℂ) *
        ∫ t in Ioi (0 : ℝ), (t ^ (((finrank ℝ E : ℝ) - α) / 2 - 1) : ℝ) *
          ∫ x : E, gaussian t x * f x := hspace
    _ = ((Real.pi ^ (((finrank ℝ E : ℝ) - α) / 2) /
        Real.Gamma (((finrank ℝ E : ℝ) - α) / 2) : ℝ) : ℂ) *
        (((Real.pi ^ (α / 2) / Real.Gamma (α / 2) : ℝ) : ℂ)⁻¹ *
          ∫ ξ : E, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (⇑f) ξ) := by rw [hJ]
    _ = (((Real.pi ^ (((finrank ℝ E : ℝ) - α) / 2) /
        Real.Gamma (((finrank ℝ E : ℝ) - α) / 2)) *
          (Real.pi ^ (α / 2) / Real.Gamma (α / 2))⁻¹ : ℝ) : ℂ) *
        ∫ ξ : E, ((‖ξ‖ ^ (-α) : ℝ) : ℂ) * 𝓕 (⇑f) ξ := by
      push_cast
      ring
    _ = _ := by
      rw [← rieszFourierConst_inv_eq_subordination (finrank ℝ E) hα hαn,
        Complex.ofReal_inv]

end TauCeti
