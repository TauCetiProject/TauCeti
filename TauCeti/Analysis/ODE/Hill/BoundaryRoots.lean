/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.ODE.Hill
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.AlternatingZeros
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.Hill.Discriminant
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Boundary spectra for Hill's equation

For a continuous real potential and any endpoint `L > 0`, each basic solution and each
derivative at `L` has infinitely many real zeros in the spectral parameter `a`, with only
finitely many below each bound. After rescaling, the four comparisons with sine or cosine
give alternating signs at positive samples. On the negative axis the exponential growth
of the comparison function dominates the error, and analyticity isolates the remaining zeros.
-/

public section

open Filter Set
open scoped Real

namespace TauCeti

variable {Q : ℝ → ℝ} {L : ℝ}

/-- After scaling by a function of the wave number, compare with a phase-shifted sine. -/
private def HasSineEstimate (g d : ℂ → ℂ) (L b : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a : ℂ, 1 ≤ ‖a‖ →
    ‖d (Complex.sqrt a) * g a - Complex.sin (Complex.sqrt a * L + b)‖ ≤
      C * Real.exp (L * |(Complex.sqrt a).im|) / ‖Complex.sqrt a‖

private theorem infinite_of_sineEstimate {g d : ℂ → ℂ} {b : ℝ} (hL : 0 < L)
    (hg : Continuous g) (hre : ∀ a : ℝ, (g a).im = 0)
    {c : ℝ → ℝ} (hc : ∀ t, 0 ≤ t → 0 ≤ c t) (hd : ∀ t : ℝ, d t = c t)
    (h : HasSineEstimate g d L b) : {a : ℝ | g a = 0}.Infinite := by
  obtain ⟨C, hC⟩ := h
  let k (j : ℕ) := (j * π + (π / 2 - b)) / L
  have hk : Tendsto k atTop atTop :=
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const
      Real.pi_pos)).atTop_div_const hL
  refine Continuous.infinite_setOf_eq_zero_of_norm_sub_neg_one_pow_lt
    (c := fun j ↦ c |k j|) (hg.comp Complex.continuous_ofReal) hre
    ((tendsto_pow_atTop two_ne_zero).comp hk) (fun j ↦ hc _ (abs_nonneg _)) ?_
  filter_upwards [hk.eventually_ge_atTop 1, hk.eventually_gt_atTop C] with j hj hjC
  have hj0 := zero_lt_one.trans_le hj
  have hn : 1 ≤ ‖((k j ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact one_le_pow₀ hj
  have hs : Complex.sin ((k j : ℂ) * L + b) = (-1) ^ j := by
    have he : k j * L + b = j * π + π / 2 := by
      unfold k
      rw [div_mul_cancel₀ _ hL.ne']
      ring
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add, he]
    push_cast
    rw [Complex.sin_add_pi_div_two, Complex.cos_nat_mul_pi]
  have he := hC _ hn
  rw [Complex.sqrt_ofReal_of_nonneg (sq_nonneg _), Real.sqrt_sq hj0.le, hd, hs] at he
  simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hj0.le] at he
  rw [abs_of_pos hj0]
  exact he.trans_lt ((div_lt_one hj0).2 hjC)

private theorem eventually_ne_zero_of_sineEstimate {g d : ℂ → ℂ} {b : ℝ} (hL : 0 < L)
    (h : HasSineEstimate g d L b) : ∀ᶠ a : ℝ in atBot, g a ≠ 0 := by
  obtain ⟨C, hC⟩ := h
  have hs : Tendsto (fun a : ℝ ↦ √(-a)) atBot atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop
  filter_upwards [eventually_le_atBot (-1 : ℝ), hs.eventually_gt_atTop (4 * C),
    (hs.const_mul_atTop hL).eventually_ge_atTop (Real.log 2 / 2)] with a ha ht hL' hz
  have ha0 : a ≤ 0 := by linarith
  have hn : 1 ≤ ‖(a : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos ha0]
    linarith
  -- At a zero the comparison error is the full norm of the shifted sine.
  have he := hC _ hn
  rw [hz, mul_zero, zero_sub, norm_neg, Complex.sqrt_ofReal_of_nonpos ha0] at he
  have him : |(((√(-a) : ℂ) * Complex.I) * L + b).im| = L * √(-a) := by
    rw [Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_mul_ofReal,
      Complex.mul_I_im, Complex.ofReal_re, abs_of_nonneg (by positivity), mul_comm]
  have hl := Complex.exp_abs_im_div_four_le_norm_sin (him.trans_ge hL')
  rw [him] at hl
  simp only [Complex.mul_I_im, Complex.ofReal_re, abs_of_nonneg (Real.sqrt_nonneg _),
    norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at he
  have hp : 0 < √(-a) := Real.sqrt_pos.2 (by linarith)
  have hm := (le_div_iff₀ hp).1 (hl.trans he)
  nlinarith [mul_lt_mul_of_pos_right ht (Real.exp_pos (L * √(-a)))]

private theorem finite_inter_Iio_of_sineEstimate {g d : ℂ → ℂ} {b : ℝ} (hL : 0 < L)
    (hg : Differentiable ℂ g) (h : HasSineEstimate g d L b) (x : ℝ) :
    ({a : ℝ | g a = 0} ∩ Iio x).Finite := by
  obtain ⟨c, hc⟩ := eventually_atBot.1 (eventually_ne_zero_of_sineEstimate hL h)
  have han : AnalyticOnNhd ℂ g univ := fun a _ ↦ hg.analyticAt a
  have hfin := han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
    (mem_univ (c : ℂ)) (hc c le_rfl)
    ((isCompact_Icc (a := c) (b := x)).image Complex.continuous_ofReal) (subset_univ _)
  exact (hfin.preimage Complex.ofReal_injective.injOn).subset fun a ⟨ha, hax⟩ ↦
    ⟨mem_image_of_mem _ ⟨le_of_not_gt fun hac ↦ hc a hac.le ha, le_of_lt hax⟩, ha⟩

private theorem sineEstimate_of_cos {g : ℂ → ℝ → ℂ} (hL : 0 < L)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, 1 ≤ ‖a‖ →
      ∀ x : ℝ, 0 ≤ x → x ≤ L →
      ‖g a x - Complex.cos (Complex.sqrt a * x)‖ ≤
        C * Real.exp (x * |(Complex.sqrt a).im|) / ‖Complex.sqrt a‖) :
    HasSineEstimate (fun a ↦ g a L) (fun _ ↦ 1) L (π / 2) := by
  obtain ⟨C, -, hC⟩ := h
  refine ⟨C, fun a ha ↦ ?_⟩
  simpa only [one_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.sin_add_pi_div_two]
    using hC a ha L hL.le le_rfl

private theorem sineEstimate_hillWII (hQ : Continuous Q) (hL : 0 < L) :
    HasSineEstimate (fun a ↦ hillWII Q a L) id L 0 := by
  obtain ⟨C, -, hC⟩ := norm_hillWII_sub_sin_div_le hQ L
  refine ⟨C, fun a ha ↦ ?_⟩
  have hp := zero_lt_one.trans_le ha
  have hn := Complex.sqrt_eq_zero_iff.not.mpr (norm_pos_iff.mp hp)
  have h := hC a ha L hL.le le_rfl
  have he : ‖a‖ = ‖Complex.sqrt a‖ ^ 2 := by rw [← norm_pow, Complex.sq_sqrt]
  rw [he] at h
  rw [id_eq, Complex.ofReal_zero, add_zero, ← mul_div_cancel₀ (Complex.sin _) hn,
    ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq ?_
  have := norm_pos_iff.mpr hn
  field_simp

private theorem sineEstimate_neg_deriv_hillWI (hQ : Continuous Q) (hL : 0 < L) :
    HasSineEstimate (fun a ↦ -deriv (hillWI Q a) L) (fun z ↦ z⁻¹) L 0 := by
  obtain ⟨C, -, hC⟩ := norm_deriv_hillWI_add_mul_sin_le hQ L
  refine ⟨C, fun a ha ↦ ?_⟩
  have hn := Complex.sqrt_eq_zero_iff.not.mpr (norm_pos_iff.mp (zero_lt_one.trans_le ha))
  have h := hC a ha L hL.le le_rfl
  rw [Complex.ofReal_zero, add_zero, ← inv_mul_cancel_left₀ hn (Complex.sin _), ← mul_sub]
  rw [norm_mul, norm_inv, ← neg_add', norm_neg]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (div_eq_inv_mul _ _).symm

/-- For continuous `Q` and `L > 0`, infinitely many real `a` satisfy
`hillWI Q a L = 0`. -/
theorem infinite_setOf_hillWI_eq_zero (hQ : Continuous Q) (hL : 0 < L) :
    {a : ℝ | hillWI Q a L = 0}.Infinite :=
  infinite_of_sineEstimate hL (differentiable_hillWI hQ L).continuous
    (fun a ↦ hillWI_ofReal_im hQ a L)
    (c := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ ↦ Complex.ofReal_one.symm)
    (sineEstimate_of_cos (g := fun a ↦ hillWI Q a) hL
      (norm_hillWI_sub_cos_le hQ L))

/-- For continuous `Q` and `L > 0`, only finitely many real `a < x` satisfy
`hillWI Q a L = 0`. -/
theorem finite_setOf_hillWI_eq_zero_inter_Iio (hQ : Continuous Q) (hL : 0 < L) (x : ℝ) :
    ({a : ℝ | hillWI Q a L = 0} ∩ Iio x).Finite :=
  finite_inter_Iio_of_sineEstimate hL (differentiable_hillWI hQ L)
    (sineEstimate_of_cos (g := fun a ↦ hillWI Q a) hL
      (norm_hillWI_sub_cos_le hQ L)) x

/-- For continuous `Q` and `L > 0`, infinitely many real `a` satisfy
`hillWII Q a L = 0`. -/
theorem infinite_setOf_hillWII_eq_zero (hQ : Continuous Q) (hL : 0 < L) :
    {a : ℝ | hillWII Q a L = 0}.Infinite :=
  infinite_of_sineEstimate hL (differentiable_hillWII hQ L).continuous
    (fun a ↦ hillWII_ofReal_im hQ a L)
    (c := id) (fun _ ht ↦ ht) (fun _ ↦ rfl)
    (sineEstimate_hillWII hQ hL)

/-- For continuous `Q` and `L > 0`, only finitely many real `a < x` satisfy
`hillWII Q a L = 0`. -/
theorem finite_setOf_hillWII_eq_zero_inter_Iio (hQ : Continuous Q) (hL : 0 < L) (x : ℝ) :
    ({a : ℝ | hillWII Q a L = 0} ∩ Iio x).Finite :=
  finite_inter_Iio_of_sineEstimate hL (differentiable_hillWII hQ L)
    (sineEstimate_hillWII hQ hL) x

/-- For continuous `Q` and `L > 0`, infinitely many real `a` satisfy
`deriv (hillWI Q a) L = 0`. -/
theorem infinite_setOf_deriv_hillWI_eq_zero (hQ : Continuous Q) (hL : 0 < L) :
    {a : ℝ | deriv (hillWI Q a) L = 0}.Infinite := by
  simpa only [Pi.neg_apply, neg_eq_zero] using
    infinite_of_sineEstimate hL (differentiable_deriv_hillWI hQ L).continuous.neg
    (fun a ↦ by rw [Pi.neg_apply, Complex.neg_im, deriv_hillWI_ofReal_im hQ, neg_zero])
    (c := fun t ↦ t⁻¹) (fun _ ht ↦ inv_nonneg.mpr ht) (fun _ ↦ (Complex.ofReal_inv _).symm)
    (sineEstimate_neg_deriv_hillWI hQ hL)

/-- For continuous `Q` and `L > 0`, only finitely many real `a < x` satisfy
`deriv (hillWI Q a) L = 0`. -/
theorem finite_setOf_deriv_hillWI_eq_zero_inter_Iio (hQ : Continuous Q) (hL : 0 < L) (x : ℝ) :
    ({a : ℝ | deriv (hillWI Q a) L = 0} ∩ Iio x).Finite := by
  simpa only [Pi.neg_apply, neg_eq_zero] using
    finite_inter_Iio_of_sineEstimate hL (differentiable_deriv_hillWI hQ L).neg
    (sineEstimate_neg_deriv_hillWI hQ hL) x

/-- For continuous `Q` and `L > 0`, infinitely many real `a` satisfy
`deriv (hillWII Q a) L = 0`. -/
theorem infinite_setOf_deriv_hillWII_eq_zero (hQ : Continuous Q) (hL : 0 < L) :
    {a : ℝ | deriv (hillWII Q a) L = 0}.Infinite :=
  infinite_of_sineEstimate hL (differentiable_deriv_hillWII hQ L).continuous
    (fun a ↦ deriv_hillWII_ofReal_im hQ a L)
    (c := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ ↦ Complex.ofReal_one.symm)
    (sineEstimate_of_cos (g := fun a ↦ deriv (hillWII Q a)) hL
      (norm_deriv_hillWII_sub_cos_le hQ L))

/-- For continuous `Q` and `L > 0`, only finitely many real `a < x` satisfy
`deriv (hillWII Q a) L = 0`. -/
theorem finite_setOf_deriv_hillWII_eq_zero_inter_Iio (hQ : Continuous Q) (hL : 0 < L) (x : ℝ) :
    ({a : ℝ | deriv (hillWII Q a) L = 0} ∩ Iio x).Finite :=
  finite_inter_Iio_of_sineEstimate hL (differentiable_deriv_hillWII hQ L)
    (sineEstimate_of_cos (g := fun a ↦ deriv (hillWII Q a)) hL
      (norm_deriv_hillWII_sub_cos_le hQ L)) x

end TauCeti
