/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Convergence to the normal law from an approximate Stein equation

The characteristic function `ψ(t) = exp (-v t² / 2)` of the centred normal law with variance `v` is
the solution with `ψ(0) = 1` of the linear equation `ψ' = -v t ψ`. For a random variable `Z` the
equation says `E[Z exp (i t Z)] = i t v E[exp (i t Z)]`, which is Stein's identity
`E[Z f(Z)] = v E[f'(Z)]` for the test function `f(x) = exp (i t x)`.

If random variables `Z n` with bounded first absolute moments satisfy this equation up to an error
that tends to `0` for each fixed `t`, then solving the linear equation with the error as a source
term shows that their characteristic functions converge to that of the normal law, so `Z n`
converges in distribution to it
(`TauCeti.Probability.tendstoInDistribution_of_tendsto_integral_cexp_mul_sub`). No independence and
no second moments are assumed, and `v = 0` is allowed. The criterion suits functionals of Gaussian
variables, for which integration by parts computes `E[Z exp (i t Z)]`.

## References

* A. N. Tikhomirov, *On the convergence rate in the central limit theorem for weakly dependent
  random variables*, Theory of Probability and its Applications 25 (1981), 790–809.
* L. H. Y. Chen, L. Goldstein, Q.-M. Shao, *Normal Approximation by Stein's Method*, Springer
  (2011), Chapter 2.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability

/-- The first derivative of the characteristic function of a law with a first moment. -/
private theorem deriv_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (t : ℝ) : deriv (charFun μ) t = I * ∫ x, x * cexp (t * x * I) ∂μ := by
  have h := iteratedDeriv_charFun (μ := μ) (n := 1) (t := t)
    (by simpa using memLp_one_iff_integrable.2 hμ)
  simpa using h

/-- If the characteristic functions `ψ i` of laws with bounded first absolute moments satisfy
`ψ i' + v t ψ i → 0` for every `t`, they converge to the characteristic function
`exp (-v t² / 2)` of the centred normal law with variance `v`. -/
theorem tendsto_charFun_gaussianReal_of_tendsto_deriv_add_mul {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {v : ℝ≥0}
    {M : ℝ} (hμ : ∀ i, Integrable id (μ i)) (hM : ∀ i, ∫ x, |x| ∂μ i ≤ M)
    (h : ∀ t : ℝ, Tendsto (fun i ↦ deriv (charFun (μ i)) t + v * t * charFun (μ i) t) l (𝓝 0))
    (t : ℝ) :
    Tendsto (fun i ↦ charFun (μ i) t) l (𝓝 (charFun (gaussianReal 0 v) t)) := by
  set r : ι → ℝ → ℂ := fun i s ↦ deriv (charFun (μ i)) s + v * s * charFun (μ i) s
  have hC (i : ι) : ContDiff ℝ 1 (charFun (μ i)) := by
    exact_mod_cast contDiff_charFun (n := 1) (by simpa using memLp_one_iff_integrable.2 (hμ i))
  have hrc (i : ι) : Continuous (r i) :=
    ((hC i).continuous_deriv le_rfl).add (by have := (hC i).continuous; fun_prop)
  have hrb (i : ι) (s : ℝ) : ‖r i s‖ ≤ M + v * |s| := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [deriv_charFun (hμ i), norm_mul, norm_I, one_mul]
      refine (norm_integral_le_integral_norm _).trans ((integral_congr_ae ?_).trans_le (hM i))
      refine .of_forall fun x ↦ ?_
      simp [← ofReal_mul, norm_exp_ofReal_mul_I]
    · rw [norm_mul]
      simpa using mul_le_of_le_one_right (by positivity) (norm_charFun_le_one (μ := μ i) (t := s))
  -- The integrating factor turns the approximate equation into a formula for `ψ i`.
  have hder (i : ι) (s : ℝ) : HasDerivAt (fun s : ℝ ↦ cexp (v * s ^ 2 / 2) * charFun (μ i) s)
      (cexp (v * s ^ 2 / 2) * r i s) s := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ cexp (v * s ^ 2 / 2)) (cexp (v * s ^ 2 / 2) * (v * s)) s := by
      have h₀ := (((hasDerivAt_id (s : ℂ)).pow 2).const_mul (v : ℂ)).div_const 2
      refine (h₀.comp_ofReal.cexp).congr_deriv ?_
      simp only [Pi.pow_apply, id_eq]
      ring
    refine (h₁.mul ((hC i).differentiable one_ne_zero s).hasDerivAt).congr_deriv ?_
    ring
  have hint (i : ι) : ∫ s in (0 : ℝ)..t, cexp (v * s ^ 2 / 2) * r i s =
      cexp (v * t ^ 2 / 2) * charFun (μ i) t - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder i s)
      ((by have := hrc i; fun_prop : Continuous _).intervalIntegrable _ _)]
    simp
  have hlim : Tendsto (fun i ↦ ∫ s in (0 : ℝ)..t, cexp (v * s ^ 2 / 2) * r i s) l (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := t) (F := fun i s ↦ cexp (v * s ^ 2 / 2) * r i s) (f := fun _ ↦ 0)
      (fun s ↦ Real.exp (v * s ^ 2 / 2) * (M + v * |s|))
      (.of_forall fun i ↦ (by have := hrc i; fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun i ↦ .of_forall fun s _ ↦ ?_)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (.of_forall fun s _ ↦ by simpa using (h s).const_mul (cexp (v * s ^ 2 / 2)))
    · simpa using this
    · rw [norm_mul, norm_exp]
      refine mul_le_mul (le_of_eq ?_) (hrb i s) (norm_nonneg _) (Real.exp_nonneg _)
      congr 1
      norm_cast
  have hfinal := (hlim.add_const 1).const_mul (cexp (-(v * t ^ 2 / 2)))
  rw [charFun_gaussianReal]
  refine (hfinal.congr fun i ↦ ?_).trans_eq ?_
  · rw [hint, sub_add_cancel, ← mul_assoc, ← Complex.exp_add]
    simp
  · simp

/-- **Convergence to the normal law from an approximate Stein equation.** Let `Z n` be integrable
random variables, on possibly different probability spaces, with bounded first absolute moments. If
`E[exp (i t Z n) Z n] - i t v E[exp (i t Z n)] → 0` for every real `t`, then `Z n` converges in
distribution to the centred normal law with variance `v`. -/
theorem tendstoInDistribution_of_tendsto_integral_cexp_mul_sub {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Ω n → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω' → ℝ} {v : ℝ≥0} {M : ℝ} (hZ : ∀ n, Integrable (Z n) (P n))
    (hM : ∀ n, ∫ ω, |Z n ω| ∂P n ≤ M)
    (h : ∀ t : ℝ, Tendsto (fun n ↦ ∫ ω, cexp (t * Z n ω * I) * Z n ω ∂P n -
      t * v * I * ∫ ω, cexp (t * Z n ω * I) ∂P n) atTop (𝓝 0))
    (hY : HasLaw Y (gaussianReal 0 v) P') :
    TendstoInDistribution Z atTop Y P P' := by
  have hm (n : ℕ) : AEMeasurable (Z n) (P n) := (hZ n).aemeasurable
  have (n : ℕ) : IsProbabilityMeasure ((P n).map (Z n)) :=
    (Measure.isProbabilityMeasure_map_iff (hm n)).2 inferInstance
  have hid (n : ℕ) : Integrable id ((P n).map (Z n)) :=
    (integrable_map_measure aestronglyMeasurable_id (hm n)).2 (hZ n)
  refine .of_tendsto_charFun hm hY.aemeasurable fun t ↦ ?_
  rw [hY.map_eq]
  refine tendsto_charFun_gaussianReal_of_tendsto_deriv_add_mul hid (M := M) (fun n ↦ ?_)
    (fun s ↦ ?_) t
  · rw [integral_map (hm n) (by fun_prop)]
    exact hM n
  · have hs := (h s).const_mul I
    rw [mul_zero] at hs
    refine hs.congr fun n ↦ ?_
    rw [deriv_charFun (hid n), charFun_apply_real, integral_map (hm n) (by fun_prop),
      integral_map (hm n) (by fun_prop)]
    simp only [mul_comm (cexp _) ((Z n _ : ℝ) : ℂ)]
    linear_combination -(s * v * ∫ ω, cexp (s * Z n ω * I) ∂P n) * I_sq

end TauCeti.Probability
