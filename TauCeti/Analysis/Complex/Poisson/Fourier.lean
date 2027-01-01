/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Dilation
public import TauCeti.Analysis.Complex.Poisson.Moments
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.AddCircle.Convolution
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Fourier multipliers of Poisson dilation

The Poisson kernel on the circle has Fourier moments given by powers of its pole.
Consequently, Poisson dilation multiplies the Fourier coefficient of frequency `n` by
`ρ ^ n.natAbs` for integrable complex Banach-valued data. In particular the Fourier coefficients
of an average at an interior radius are absolutely summable. Integer characters are eigenfunctions,
and Poisson dilation acts termwise on absolutely convergent Fourier series.
On finite trigonometric polynomials, time parametrization by `ρ = exp (-t)`
therefore has pointwise time derivative with Fourier symbol `-|n|`. These identities connect
the integral operator with its Fourier generator, as used in logarithmic Sobolev and
hypercontractive estimates on the circle.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public noncomputable section

open Complex MeasureTheory Filter ContinuousLinearMap
open scoped Topology ComplexConjugate Convolution

namespace TauCeti

/-- Poisson dilation multiplies every Fourier coefficient by `ρ ^ |n|`,
including for integrable complex Banach-valued functions with no pointwise Fourier expansion. -/
@[simp] theorem fourierCoeff_poissonDilation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {f : UnitAddCircle → E} (hf : Integrable f AddCircle.haarAddCircle) (n : ℤ) :
    AddCircle.fourierCoeff (poissonDilation ρ f) n =
      (ρ : ℂ) ^ n.natAbs • AddCircle.fourierCoeff f n := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  let k : UnitAddCircle → ℂ := fun t ↦
    (poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) : ℂ)
  have hk : Continuous k := Complex.continuous_ofReal.comp (continuous_poissonKernel_toCircle hr)
  have heq : poissonDilation ρ f = k ⋆[lsmul ℂ ℂ, AddCircle.haarAddCircle] f := by
    rw [poissonDilation_eq_convolution hρ]
    ext x
    simp only [convolution_def, lsmul_apply, k, Complex.coe_smul]
  rw [heq, (hk.integrable_of_hasCompactSupport (.of_compactSpace _)).fourierCoeff_convolution hf]
  simp only [lsmul_apply]
  congr 1
  rw [AddCircle.fourierCoeff]
  have h := integral_poissonKernel_toCircle_smul_fourier (T := 1) hr (-n)
  simpa only [k, Complex.real_smul, smul_eq_mul, mul_comm, Complex.conj_ofReal,
    ite_self, Int.natAbs_neg] using h

/-- At every interior radius, integrable data in a complex normed space have a Poisson average
with absolutely summable Fourier coefficients. In an incomplete space the coefficients
vanish by the convention for the Bochner integral. -/
theorem summable_norm_fourierCoeff_poissonDilation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : UnitAddCircle → E} (hf : Integrable f AddCircle.haarAddCircle) :
    Summable fun n ↦ ‖AddCircle.fourierCoeff (poissonDilation ρ f) n‖ := by
  by_cases hE : CompleteSpace E
  swap
  · simp [AddCircle.fourierCoeff, integral_of_not_completeSpace hE]
  refine ((summable_pow_natAbs hρ0 hρ1).mul_right
    (eLpNorm f 1 AddCircle.haarAddCircle).toReal).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_
  rw [fourierCoeff_poissonDilation hρ0 hρ1.le hf, norm_smul, norm_pow,
    Complex.norm_of_nonneg hρ0]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [toReal_eNorm] using ENNReal.toReal_mono
      (memLp_one_iff_integrable.mpr hf).eLpNorm_ne_top (eNorm_fourierCoeff_le_eLpNorm_one f n))
    (pow_nonneg hρ0 _)

/-- An integer character is an eigenfunction of Poisson dilation with eigenvalue
`ρ ^ |n|`, including the identity endpoint `ρ = 1`. -/
@[simp] theorem poissonDilation_fourier {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (n : ℤ) :
    poissonDilation ρ (AddCircle.fourier n : UnitAddCircle → ℂ) =
      fun x ↦ (ρ : ℂ) ^ n.natAbs * AddCircle.fourier n x := by
  by_cases hρ : ρ = 1
  · ext x
    simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  ext x
  rw [poissonDilation_apply hρ]
  have heq (t : UnitAddCircle) :
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) • AddCircle.fourier n (x - t) =
        AddCircle.fourier n x *
          (poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) • AddCircle.fourier (-n) t) := by
    rw [fourier_apply_sub, mul_smul_comm]
  simp_rw [heq]
  rw [integral_const_mul, integral_poissonKernel_toCircle_smul_fourier hr]
  simp only [conj_ofReal, ite_self, Int.natAbs_neg]
  exact mul_comm _ _

/-- The real part of an integer character is an eigenfunction of Poisson dilation,
with eigenvalue `ρ ^ |n|`. -/
theorem poissonDilation_re_fourier {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (n : ℤ) :
    poissonDilation ρ (fun x : UnitAddCircle ↦ (AddCircle.fourier n x).re) =
      fun x ↦ ρ ^ n.natAbs * (AddCircle.fourier n x).re := by
  by_cases hρ : ρ = 1
  · ext x
    simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  have hk := continuous_poissonKernel_toCircle (T := (1 : ℝ)) hr
  ext x
  calc
    _ = (poissonDilation ρ (AddCircle.fourier n : UnitAddCircle → ℂ) x).re := by
      rw [poissonDilation_apply hρ, poissonDilation_apply hρ]
      exact Complex.reCLM.integral_smul_sub_haarAddCircle_comp hk
        (AddCircle.fourier n).continuous x
    _ = _ := by
      rw [poissonDilation_fourier hρ0 hρ1]
      simp only [← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- Poisson dilation acts on a finite trigonometric polynomial by multiplying its
coefficient of frequency `n` by `ρ ^ |n|`. -/
theorem poissonDilation_sum_fourier {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    poissonDilation ρ (fun x : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n x) =
      fun x ↦ ∑ n ∈ s, a n * (ρ : ℂ) ^ n.natAbs * AddCircle.fourier n x := by
  by_cases hρ : ρ = 1
  · ext x
    simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  ext x
  rw [poissonDilation_apply hρ]
  simp_rw [Finset.smul_sum]
  have hk : Continuous (fun t : UnitAddCircle ↦
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t)) := continuous_poissonKernel_toCircle hr
  rw [integral_finsetSum s fun n _ ↦
    hk.integrable_smul_sub_haarAddCircle (f := fun y ↦ a n * AddCircle.fourier n y) (by fun_prop) x]
  apply Finset.sum_congr rfl
  intro n _
  refine ((ContinuousLinearMap.mul ℝ ℂ (a n)).integral_smul_sub_haarAddCircle_comp hk
    (AddCircle.fourier n).continuous x).trans ?_
  rw [ContinuousLinearMap.mul_apply', ← poissonDilation_apply hρ,
    poissonDilation_fourier hρ0 hρ1]
  exact (mul_assoc _ _ _).symm

/-- Poisson dilation acts on the real part of a finite trigonometric polynomial by
multiplying the real part of its frequency-`n` term by `ρ ^ |n|`. -/
theorem poissonDilation_re_sum_fourier {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (s : Finset ℤ) (a : ℤ → ℂ) :
    poissonDilation ρ (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) =
      fun x ↦ ∑ n ∈ s, ρ ^ n.natAbs * (a n * AddCircle.fourier n x).re := by
  have hi : Integrable (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y)
      AddCircle.haarAddCircle := (by fun_prop : Continuous _).integrable_of_compactSpace
  have hc := reCLM.poissonDilation_comp hρ0 hρ1 hi
  simp only [Function.comp_def, reCLM_apply] at hc
  ext x
  rw [congrFun hc x, poissonDilation_sum_fourier hρ0 hρ1, re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← ofReal_pow, mul_comm (a n), mul_assoc, re_ofReal_mul]

/-- A Poisson-dilated trigonometric polynomial is smooth as a periodic function on the real
line, including at the identity radius. -/
theorem _root_.Finset.contDiff_poissonDilation_sum_fourier (s : Finset ℤ) (a : ℤ → ℂ)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun t : ℝ ↦ poissonDilation ρ
      (fun x : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n x) t) := by
  simp_rw [poissonDilation_sum_fourier hρ0 hρ1]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_fourier_coe n)

/-- Poisson dilation acts termwise on an absolutely convergent Fourier series,
including at the identity radius. -/
theorem _root_.Summable.poissonDilation_tsum_fourier {a : ℤ → ℂ} (ha : Summable (fun n ↦ ‖a n‖))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (x : UnitAddCircle) :
    poissonDilation ρ (fun y ↦ ∑' n, a n * AddCircle.fourier n y) x =
      ∑' n, a n * (ρ : ℂ) ^ n.natAbs * AddCircle.fourier n x := by
  by_cases hρ : ρ = 1
  · simp [hρ]
  have hr : ‖(ρ : ℂ)‖ < 1 :=
    (Complex.norm_of_nonneg hρ0).trans_lt (lt_of_le_of_ne hρ1 hρ)
  let k (t : UnitAddCircle) := poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t)
  have hk : Continuous k := continuous_poissonKernel_toCircle hr
  have hg : Continuous (fun y ↦ (k (x - y) : ℂ)) := hk.ofReal.comp (by fun_prop)
  have hcoeff (n : ℤ) : AddCircle.fourierCoeff (fun y ↦ (k (x - y) : ℂ)) (-n) =
      (ρ : ℂ) ^ n.natAbs * AddCircle.fourier n x := by
    rw [AddCircle.fourierCoeff, neg_neg]
    simpa only [poissonDilation_eq_convolution hρ, convolution_lsmul_swap,
      Complex.real_smul, smul_eq_mul, mul_comm, k] using
      congrFun (poissonDilation_fourier hρ0 hρ1 n) x
  calc
    _ = ∫ y, (∑' n, a n * AddCircle.fourier n y) * (k (x - y) : ℂ)
        ∂AddCircle.haarAddCircle := by
      rw [poissonDilation_eq_convolution hρ, convolution_lsmul_swap]
      simp only [k, Complex.real_smul, mul_comm]
    _ = ∑' n, a n * AddCircle.fourierCoeff (fun y ↦ (k (x - y) : ℂ)) (-n) :=
      ha.integral_tsum_fourier_mul hg.integrable_of_compactSpace
    _ = _ := by simp only [hcoeff, mul_assoc]

/-- In the time parametrization `ρ = exp (-t)`, the Poisson generator on a finite
trigonometric polynomial multiplies its coefficient of frequency `n` by `-|n|`.
The derivative is taken within nonnegative times, so the formula includes time zero. -/
theorem _root_.Finset.hasDerivWithinAt_poissonDilation_sum_fourier (s : Finset ℤ) (a : ℤ → ℂ)
    (x : UnitAddCircle) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun u : ℝ ↦ poissonDilation (Real.exp (-u))
        (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y) x)
      (-∑ n ∈ s, (n.natAbs : ℂ) * a n * (Real.exp (-t) : ℂ) ^ n.natAbs *
        AddCircle.fourier n x) (Set.Ici 0) t := by
  have hd (n : ℤ) : HasDerivAt
      (fun u : ℝ ↦ Real.exp ((n.natAbs : ℝ) * -u) • (a n * AddCircle.fourier n x))
      ((-(n.natAbs : ℝ) * Real.exp ((n.natAbs : ℝ) * -t)) •
        (a n * AddCircle.fourier n x)) t := by
    simpa only [mul_neg, neg_mul] using
      (Real.hasDerivAt_exp_mul (-(n.natAbs : ℝ)) t).smul_const (a n * AddCircle.fourier n x)
  have h := (HasDerivAt.fun_sum (u := s) fun n _ ↦ hd n).hasDerivWithinAt (s := Set.Ici 0)
  have heq (u : ℝ) (hu : 0 ≤ u) :
      poissonDilation (Real.exp (-u))
        (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y) x =
      ∑ n ∈ s, Real.exp ((n.natAbs : ℝ) * -u) • (a n * AddCircle.fourier n x) := by
    rw [poissonDilation_sum_fourier (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))]
    apply Finset.sum_congr rfl
    intro n _
    rw [Real.exp_natCast_mul, Complex.real_smul, ofReal_pow]
    ring
  convert h.congr_of_mem (fun u hu ↦ heq u hu) ht using 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [Real.exp_natCast_mul, Complex.real_smul]
  push_cast
  ring

end TauCeti
