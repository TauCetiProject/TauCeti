/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.PeriodicSinc
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletKernel.Integral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.NumericalAnalysis.Spectral.Bernstein

/-!
# The Fourier series of an exponential with real frequency

For a real number `a`, the `2π`-periodic function equal to `e^{iax}` on `(-π, π)` has the Fourier
coefficients `sinc(π(a - n))`, `n ∈ ℤ`. Unless `a` is an integer, it jumps at the odd multiples of
`π` and its Fourier series does not converge absolutely. This file treats the symmetric partial
sums `S_N(x) = ∑_{|n| ≤ N} sinc(π(a - n)) e^{inx}`:

* they are bounded uniformly in `N` and in `x ∈ ℝ`;
* for `|x| < π` they converge to `e^{iax}`;
* at `x = π` they converge to `cos(πa)`, the mean of the two one-sided limits `e^{±iπa}`.

Pointwise convergence together with the uniform bound allows the partial sums to be integrated term
by term against any integrable function of `x`. This is how the series enters the reconstruction of
a function from its samples, where `sinc(π(a - n))` is the interpolation kernel at the time `a`.

The derivative of `e^{-iax} S_N(x)` is a multiple of `e^{-iax} D_N(x + π)`, with `D_N` the Dirichlet
kernel, so both statements reduce to integrals against `D_N`.

## Main results

* `TauCeti.exists_norm_sum_sinc_mul_cexp_le`: the uniform bound.
* `TauCeti.tendsto_sum_sinc_mul_cexp`: the limit `e^{iax}` for `|x| < π`.
* `TauCeti.tendsto_sum_sinc_mul_cexp_pi`: the limit `cos(πa)` at the jump.

## References

* J. L. Brown, Jr., *On the error in reconstructing a non-bandlimited function by means of the
  bandpass sampling theorem*, J. Math. Anal. Appl. 18 (1967), 75–84.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace TauCeti

/-- The symmetric partial sum of the Fourier series of `x ↦ e^{iax}` on `(-π, π)`. -/
private noncomputable def expPartialSum (a : ℝ) (N : ℕ) : ℝ → ℂ :=
  fourierPoly N fun n ↦ (Real.sinc (π * (a - n)) : ℂ)

private theorem expPartialSum_def (a : ℝ) (N : ℕ) (x : ℝ) : expPartialSum a N x =
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (Real.sinc (π * (a - n)) : ℂ) * cexp (n * x * I) :=
  fourierPoly_def _ _ _

/-- The integral over `[y, π]` of `e^{iav}` against the Dirichlet kernel. -/
private noncomputable def dirichletExpIntegral (a : ℝ) (N : ℕ) (y : ℝ) : ℂ :=
  ∫ v in y..π, (dirichletKernel N v : ℂ) • cexp (a * v * I)

/-- The exponential satisfies Dini's condition at `0`. -/
private theorem intervalIntegrable_inv_smul_cexp_sub_one (a : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ (v : ℂ)⁻¹ • (cexp (a * v * I) - 1)) volume 0 π := by
  refine (intervalIntegrable_const (c := |a|)).mono_fun (by fun_prop) (.of_forall fun v ↦ ?_)
  dsimp only
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * v)
  rw [ofReal_mul, mul_comm I, Real.norm_eq_abs, abs_mul] at h
  rw [norm_smul, norm_inv, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    inv_mul_le_iff₀ (abs_pos.2 hv), mul_comm |v|]
  exact h

private theorem tendsto_dirichletExpIntegral_zero (a : ℝ) :
    Tendsto (fun N ↦ dirichletExpIntegral a N 0) atTop (𝓝 π) := by
  simpa [dirichletExpIntegral] using
    tendsto_integral_dirichletKernel_smul (intervalIntegrable_inv_smul_cexp_sub_one a)

private theorem tendsto_dirichletExpIntegral_of_pos (a : ℝ) {y : ℝ} (hy : 0 < y) (hyπ : y ≤ π) :
    Tendsto (fun N ↦ dirichletExpIntegral a N y) atTop (𝓝 0) :=
  tendsto_integral_dirichletKernel_smul_of_mem_Ioo ⟨hy, by linarith [Real.pi_pos]⟩
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- At `x = 0` the partial sum is the integral of `e^{iav}` against the Dirichlet kernel over
`(-π, π)`, written on the half interval. -/
private theorem expPartialSum_zero (a : ℝ) (N : ℕ) :
    expPartialSum a N 0 =
      (2 * π : ℂ)⁻¹ * (dirichletExpIntegral a N 0 + dirichletExpIntegral (-a) N 0) := by
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hcont (b : ℝ) : Continuous fun v : ℝ ↦ (dirichletKernel N v : ℂ) • cexp (b * v * I) := by
    fun_prop
  have hneg : dirichletExpIntegral (-a) N 0 =
      ∫ v in (-π)..0, (dirichletKernel N v : ℂ) • cexp (a * v * I) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := π)
      fun v ↦ (dirichletKernel N v : ℂ) • cexp (a * v * I)
    simpa [dirichletExpIntegral] using h
  rw [eq_inv_mul_iff_mul_eq₀ hπ, hneg, add_comm, dirichletExpIntegral,
    intervalIntegral.integral_add_adjacent_intervals ((hcont a).intervalIntegrable _ _)
      ((hcont a).intervalIntegrable _ _), expPartialSum_def, Finset.mul_sum]
  have hterm (n : ℤ) (v : ℝ) :
      cexp (((a - n : ℝ) : ℂ) * v * I) = cexp (((-n : ℤ) : ℂ) * v * I) * cexp (a * v * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  calc ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        2 * π * ((Real.sinc (π * (a - n)) : ℂ) * cexp (n * (0 : ℝ) * I))
      = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ∫ v in (-π)..π, cexp (((a - n : ℝ) : ℂ) * v * I) :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [Real.integral_exp_mul_mul_I_eq_sinc]
          simp [mul_assoc]
    _ = ∫ v in (-π)..π, ∑ n ∈ Finset.Icc (-(N : ℤ)) N, cexp (((a - n : ℝ) : ℂ) * v * I) :=
        (intervalIntegral.integral_finsetSum fun n _ ↦
          Continuous.intervalIntegrable (by fun_prop) _ _).symm
    _ = _ := by
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [Finset.sum_congr rfl fun n _ ↦ hterm n v, ← Finset.sum_mul, smul_eq_mul,
          ← sum_Icc_neg_cexp_mul_I_eq_dirichletKernel]
        congr 1
        refine Finset.sum_nbij' (fun n ↦ -n) (fun n ↦ -n) ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

/-- The demodulated partial sum `e^{-iax} S_N(x)` has derivative a multiple of
`e^{-iax} D_N(x + π)`. -/
private theorem hasDerivAt_cexp_mul_expPartialSum (a : ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ cexp (-(a * x * I)) * expPartialSum a N x)
      (-(I * Real.sin (π * a) / π) * (cexp (-(a * x * I)) * dirichletKernel N (x + π))) x := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h₁ : HasDerivAt (fun x : ℝ ↦ cexp (-(a * x * I))) (cexp (-(a * x * I)) * -(a * I)) x := by
    simpa using ((((hasDerivAt_id (x : ℂ)).const_mul (a : ℂ)).mul_const I).neg.cexp).comp_ofReal
  refine (h₁.mul (hasDerivAt_fourierPoly N _ x)).congr_deriv ?_
  rw [← sum_Icc_neg_cexp_mul_I_eq_dirichletKernel, fourierPoly_def, fourierPoly_def,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  -- `π (a - n) sinc(π (a - n)) = (-1)ⁿ sin(π a)`, and `(-1)ⁿ = e^{iπn}`
  have hs : (-1) ^ n * Real.sin (π * a) / π = (a - n : ℂ) * Real.sinc (π * (a - n)) := by
    have h := Real.mul_sinc (π * (a - n))
    rw [show π * (a - n) = π * a - n * π by ring, Real.sin_sub_int_mul_pi] at h
    rw [show π * (a - n) = π * a - n * π by ring]
    have h' := congrArg ((↑) : ℝ → ℂ) h
    push_cast at h' ⊢
    rw [← h']
    field_simp
  have he : cexp (n * ((x + π : ℝ) : ℂ) * I) = (-1) ^ n * cexp (n * x * I) := by
    rw [← exp_pi_mul_I, ← exp_intCast_mul, ← exp_add]
    push_cast
    ring_nf
  rw [he]
  linear_combination (I * (cexp (-(a * x * I)) * cexp (n * x * I))) * hs

/-- The partial sum at `x` in terms of its value at `0` and of an integral of `e^{iav}` against the
Dirichlet kernel over `[π - x, π]`. -/
private theorem expPartialSum_eq (a : ℝ) (N : ℕ) (x : ℝ) :
    expPartialSum a N x = cexp (a * x * I) * (expPartialSum a N 0 -
      I * Real.sin (π * a) / π * cexp (-(a * π * I)) * dirichletExpIntegral a N (π - x)) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_cexp_mul_expPartialSum a N u)
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have hsub : ∫ u in 0..x, cexp (-(a * u * I)) * dirichletKernel N (u + π) =
      cexp (-(a * π * I)) * dirichletExpIntegral a N (π - x) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := x)
      (fun v ↦ (dirichletKernel N v : ℂ) • cexp (a * v * I)) π
    rw [sub_zero] at h
    rw [dirichletExpIntegral, ← h, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hD : dirichletKernel N (u + π) = dirichletKernel N (π - u) := by
      rw [← dirichletKernel_neg N (π - u), ← dirichletKernel_periodic N (-(π - u))]
      ring_nf
    rw [hD, smul_eq_mul, mul_left_comm, ← exp_add, mul_comm]
    push_cast
    ring_nf
  rw [intervalIntegral.integral_const_mul, hsub] at hFTC
  have hexp : cexp (a * x * I) * cexp (-(a * x * I)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  simp only [ofReal_zero, mul_zero, zero_mul, neg_zero, exp_zero, one_mul] at hFTC
  linear_combination -cexp (a * x * I) * hFTC - expPartialSum a N x * hexp

/-- Reflecting the variable reflects the frequency. -/
private theorem expPartialSum_neg_right (a : ℝ) (N : ℕ) (x : ℝ) :
    expPartialSum a N (-x) = expPartialSum (-a) N x := by
  rw [expPartialSum_def, expPartialSum_def]
  refine Finset.sum_nbij' (fun n ↦ -n) (fun n ↦ -n) ?_ ?_ ?_ ?_ fun n _ ↦ ?_
  · simp; omega
  · simp; omega
  · simp
  · simp
  · rw [← Real.sinc_neg]
    push_cast
    ring_nf

private theorem expPartialSum_periodic (a : ℝ) (N : ℕ) :
    Function.Periodic (expPartialSum a N) (2 * π) := fun x ↦ by
  rw [expPartialSum_def, expPartialSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℂ) * ((x + 2 * π : ℝ) : ℂ) * I = n * x * I + n * (2 * π * I) by push_cast; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem tendsto_expPartialSum_zero (a : ℝ) :
    Tendsto (fun N ↦ expPartialSum a N 0) atTop (𝓝 1) := by
  simp_rw [expPartialSum_zero]
  have h := ((tendsto_dirichletExpIntegral_zero a).add
    (tendsto_dirichletExpIntegral_zero (-a))).const_mul ((2 * π : ℂ)⁻¹)
  rwa [← two_mul, inv_mul_cancel₀ (by simp)] at h

private theorem tendsto_expPartialSum_of_nonneg (a : ℝ) {x : ℝ} (hx : 0 ≤ x) (hxπ : x < π) :
    Tendsto (fun N ↦ expPartialSum a N x) atTop (𝓝 (cexp (a * x * I))) := by
  simp_rw [expPartialSum_eq a _ x]
  have h := ((tendsto_expPartialSum_zero a).sub ((tendsto_dirichletExpIntegral_of_pos a
    (sub_pos.2 hxπ) (sub_le_self π hx)).const_mul
      (I * Real.sin (π * a) / π * cexp (-(a * π * I))))).const_mul (cexp (a * x * I))
  simpa using h

private theorem exists_norm_expPartialSum_le_of_nonneg (a : ℝ) :
    ∃ C, ∀ N, ∀ x ∈ Icc 0 π, ‖expPartialSum a N x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := (tendsto_expPartialSum_zero a).norm.bddAbove_range
  obtain ⟨C₁, hC₁⟩ := exists_norm_integral_dirichletKernel_smul_le
    (intervalIntegrable_inv_smul_cexp_sub_one a)
  set k : ℂ := I * Real.sin (π * a) / π * cexp (-(a * π * I))
  refine ⟨C₀ + ‖k‖ * C₁, fun N x hx ↦ ?_⟩
  rw [expPartialSum_eq, norm_mul, show (a * x * I : ℂ) = ((a * x : ℝ) : ℂ) * I by push_cast; rfl,
    norm_exp_ofReal_mul_I, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hC₀ ⟨N, rfl⟩) ?_)
  rw [norm_mul]
  gcongr
  exact hC₁ N (π - x) ⟨sub_nonneg.2 hx.2, sub_le_self π hx.1⟩

/-- The symmetric partial sums of `∑ sinc(π(a - n)) e^{inx}` are bounded uniformly in the number of
terms and in `x`. -/
theorem exists_norm_sum_sinc_mul_cexp_le (a : ℝ) :
    ∃ C, ∀ (N : ℕ) (x : ℝ), ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (a - n)) : ℂ) * cexp (n * x * I)‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_expPartialSum_le_of_nonneg a
  obtain ⟨C₂, hC₂⟩ := exists_norm_expPartialSum_le_of_nonneg (-a)
  refine ⟨max C₁ C₂, fun N x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := (expPartialSum_periodic a N).exists_mem_Ico Real.two_pi_pos x (-π)
  rw [← expPartialSum_def, hxy]
  rcases le_total 0 y with h | h
  · exact (hC₁ N y ⟨h, by linarith [hy.2]⟩).trans (le_max_left _ _)
  · rw [← neg_neg y, expPartialSum_neg_right]
    exact (hC₂ N (-y) ⟨neg_nonneg.2 h, by linarith [hy.1]⟩).trans (le_max_right _ _)

/-- **The Fourier series of an exponential**: for `|x| < π` the symmetric partial sums of
`∑ sinc(π(a - n)) e^{inx}` converge to `e^{iax}`. -/
theorem tendsto_sum_sinc_mul_cexp (a : ℝ) {x : ℝ} (hx : |x| < π) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (a - n)) : ℂ) * cexp (n * x * I)) atTop (𝓝 (cexp (a * x * I))) := by
  simp_rw [← expPartialSum_def]
  rcases le_total 0 x with h | h
  · exact tendsto_expPartialSum_of_nonneg a h (abs_lt.1 hx).2
  · have h' := tendsto_expPartialSum_of_nonneg (-a) (neg_nonneg.2 h)
      (neg_lt.1 (abs_lt.1 hx).1)
    simp_rw [← expPartialSum_neg_right, neg_neg] at h'
    simpa using h'

/-- At the jump `x = π` the symmetric partial sums of `∑ sinc(π(a - n)) e^{inx}` converge to
`cos(πa)`, the mean of `e^{iπa}` and `e^{-iπa}`. -/
theorem tendsto_sum_sinc_mul_cexp_pi (a : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      (Real.sinc (π * (a - n)) : ℂ) * cexp (n * π * I)) atTop (𝓝 (Real.cos (π * a))) := by
  simp_rw [← expPartialSum_def, expPartialSum_eq a _ π, sub_self]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := ((tendsto_expPartialSum_zero a).sub ((tendsto_dirichletExpIntegral_zero a).const_mul
      (I * Real.sin (π * a) / π * cexp (-(a * π * I))))).const_mul (cexp (a * π * I))
  convert h using 2
  have hexp : cexp (a * π * I) * cexp (-(a * π * I)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hE : cexp (a * π * I) = Real.cos (π * a) + Real.sin (π * a) * I := by
    rw [exp_mul_I, mul_comm (a : ℂ)]
    push_cast
    rfl
  field_simp
  linear_combination -hE + I * Real.sin (π * a) * hexp

end TauCeti
