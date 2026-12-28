/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.MvPolynomial.MahlerMeasure
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic

/-!
# Landau's inequality in several variables

For `P = ∑_ν a_ν xᵛ ∈ ℂ[xᵢ : i ∈ σ]` with `σ` finite, the monomials are orthonormal on the unit
torus, which gives Parseval's identity `∫_{[0,1]^σ} ‖P(e^{2πi t})‖² dt = ∑_ν ‖a_ν‖²`. With
Jensen's inequality for the exponential on the probability space `[0,1]^σ`, it gives Landau's
inequality `M(P) ≤ (∑_ν ‖a_ν‖²)^{1/2}` for the Mahler measure, also at `P = 0`, where both sides
are `0`.

## Main results

* `MvPolynomial.integral_prod_torusPoint_pow_mul_conj_pow`: orthogonality of the monomials on the
  torus, `∫_{[0,1]^σ} xᵛ conj(xᵘ) = 1` if `ν = μ` and `0` otherwise, at `x = e^{2πi t}`.
* `MvPolynomial.integral_norm_eval_torusPoint_sq`: Parseval's identity
  `∫_{[0,1]^σ} ‖P(e^{2πi t})‖² dt = ∑_ν ‖a_ν‖²`.
* `MvPolynomial.mahlerMeasure_le_sqrt_sum_sq_norm_coeff`: **Landau's inequality**
  `M(P) ≤ (∑_ν ‖a_ν‖²)^{1/2}`.

## References

* F. Brunault, W. Zudilin, *Many Variations of Mahler Measures*, Cambridge University Press,
  2020, Exercise 3.2(c) and its hint, pp. 32–33.
-/

public section

open MeasureTheory ComplexConjugate

namespace MvPolynomial

variable {σ : Type*}

/-- On the unit torus the conjugate of a coordinate is its inverse, so `x^n conj(x)^m` is the
character `e^{2πi (n - m) t}` at `x = e^{2πi t}`. -/
theorem torusPoint_pow_mul_conj_pow (t : σ → ℝ) (i : σ) (n m : ℕ) :
    torusPoint t i ^ n * conj (torusPoint t i) ^ m =
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - m : ℤ) * t i) := by
  rw [torusPoint_apply, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

variable [Fintype σ]

/-- **Orthogonality of the monomials on the torus**: at `x = e^{2πi t}`, the integral of
`xᵛ conj(xᵘ)` over `[0,1]^σ` is `1` if `ν = μ` and `0` otherwise. -/
theorem integral_prod_torusPoint_pow_mul_conj_pow [DecidableEq σ] (ν μ : σ →₀ ℕ) :
    ∫ t in Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1,
        ∏ i, torusPoint t i ^ ν i * conj (torusPoint t i) ^ μ i =
      if ν = μ then 1 else 0 := by
  have h1 (n m : ℕ) : ∫ s in Set.Icc (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - m : ℤ) * s) = if n = m then 1 else 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [sub_eq_zero] using TauCeti.integral_add_one_cexp_two_pi_mul_I_mul_intCast_mul (n - m) 0
  simp only [torusPoint_pow_mul_conj_pow]
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (f := fun i (s : ℝ) ↦ Complex.exp (2 * Real.pi * Complex.I * ((ν i : ℤ) - μ i : ℤ) * s))]
  simp only [h1, Finset.prod_boole, Finset.mem_univ, true_imp_iff, DFunLike.ext_iff]

/-- **Parseval's identity on the torus**: for `P = ∑_ν a_ν xᵛ`,
`∫_{[0,1]^σ} ‖P(e^{2πi t})‖² dt = ∑_ν ‖a_ν‖²`. -/
theorem integral_norm_eval_torusPoint_sq (P : MvPolynomial σ ℂ) :
    ∫ t in Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1, ‖eval (torusPoint t) P‖ ^ 2 =
      ∑ ν ∈ P.support, ‖P.coeff ν‖ ^ 2 := by
  classical
  have hint (ν μ : σ →₀ ℕ) : IntegrableOn (fun t : σ → ℝ ↦ P.coeff ν * conj (P.coeff μ) *
      ∏ i, torusPoint t i ^ ν i * conj (torusPoint t i) ^ μ i)
      (Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_finsetProd _ fun i _ ↦
      (((continuous_apply i).comp continuous_torusPoint).pow _).mul
        ((Complex.continuous_conj.comp ((continuous_apply i).comp continuous_torusPoint)).pow _)))
      |>.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hexp (t : σ → ℝ) : ((‖eval (torusPoint t) P‖ ^ 2 : ℝ) : ℂ) =
      ∑ ν ∈ P.support, ∑ μ ∈ P.support, P.coeff ν * conj (P.coeff μ) *
        ∏ i, torusPoint t i ^ ν i * conj (torusPoint t i) ^ μ i := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', eval_eq', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [map_mul, map_prod, map_pow, Finset.prod_mul_distrib]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [hexp]
  rw [integral_finsetSum _ fun ν _ ↦ integrable_finsetSum _ fun μ _ ↦ hint ν μ]
  simp only [integral_finsetSum _ fun μ _ ↦ hint _ μ, integral_const_mul,
    integral_prod_torusPoint_pow_mul_conj_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Complex.mul_conj']
  push_cast
  rw [Finset.sum_ite_mem, Finset.inter_self]

/-- **Landau's inequality in several variables** (Brunault–Zudilin, Exercise 3.2(c)): the
Mahler measure of `P = ∑_ν a_ν xᵛ` is at most `(∑_ν ‖a_ν‖²)^{1/2}`. -/
theorem mahlerMeasure_le_sqrt_sum_sq_norm_coeff (P : MvPolynomial σ ℂ) :
    mahlerMeasure P ≤ Real.sqrt (∑ ν ∈ P.support, ‖P.coeff ν‖ ^ 2) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  set K := Set.univ.pi fun _ : σ ↦ Set.Icc (0 : ℝ) 1
  have : IsProbabilityMeasure (volume.restrict K) := ⟨by simp [K, Real.volume_Icc_pi]⟩
  set f := fun t : σ → ℝ ↦ Real.log ‖eval (torusPoint t) P‖ with hf_def
  have hf : Integrable f (volume.restrict K) := integrableOn_log_norm_eval_torusPoint P
  have hsq : Integrable (fun t ↦ ‖eval (torusPoint t) P‖ ^ 2) (volume.restrict K) :=
    ((continuous_eval_torusPoint P).norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hexp : (fun t ↦ Real.exp (2 * f t)) =ᵐ[volume.restrict K]
      fun t ↦ ‖eval (torusPoint t) P‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
      (volume_setOf_eval_torusPoint_eq_zero hP))] with t ht
    rw [hf_def, two_mul, Real.exp_add, Real.exp_log (norm_pos_iff.mpr ht), sq]
  have hJ := convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (hf.const_mul 2) ((integrable_congr hexp).mpr hsq)
  refine Real.le_sqrt_of_sq_le ?_
  rw [← integral_norm_eval_torusPoint_sq,
    mahlerMeasure_of_ne_zero hP, logMahlerMeasure_def, ← integral_congr_ae hexp, sq,
    ← Real.exp_add, ← two_mul, ← integral_const_mul]
  exact hJ

end MvPolynomial
