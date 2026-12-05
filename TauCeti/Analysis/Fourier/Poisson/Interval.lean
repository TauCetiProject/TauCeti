/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Fourier.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletSineSum

/-!
# Poisson summation on a finite interval

For a differentiable function truncated at noninteger endpoints, the symmetrically paired
Fourier sums converge to the finite sum of its integer samples minus its integral. The proof
uses the uniform bound on the partial sine series of the first periodic Bernoulli function.

## References

* The integration-by-parts decomposition follows Axiom Math's `PrimeNumberTheoremAnd`,
  [`IEANTN/ZetaAppendix.lean`](https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L3364-L3415).
-/

public section

open Complex Filter Finset FourierTransform MeasureTheory Real Set
open scoped FourierTransform Topology

namespace TauCeti

private noncomputable def sinePrimitive (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Real.sin (n * (2 * π * x)) / (n * π)

private theorem sinePrimitive_hasDerivAt (N : ℕ) (x : ℝ) :
    HasDerivAt (sinePrimitive N) (∑ n ∈ Finset.Icc 1 N, 2 * Real.cos (n * (2 * π * x))) x := by
  have h (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : HasDerivAt
      (fun y : ℝ ↦ Real.sin (n * (2 * π * y)) / n / π)
      (2 * Real.cos (n * (2 * π * x))) x := by
    have hnNat : n ≠ 0 := Nat.ne_of_gt ((Finset.mem_Icc.mp hn).1)
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnNat
    have hlin := ((hasDerivAt_id x).const_mul (2 * π)).const_mul (n : ℝ)
    have hvalue : Real.cos (n * (2 * π * x)) * (n * (2 * π * 1)) / n / π =
        2 * Real.cos (n * (2 * π * x)) := by field_simp
    simpa only [id_eq, hvalue] using (hlin.sin.div_const n).div_const π
  unfold sinePrimitive
  simpa only [div_div] using HasDerivAt.fun_sum h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem intervalIntegral_sinePrimitive_tendsto {a b : ℝ} {g : ℝ → E}
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun N ↦ ∫ x in a..b, sinePrimitive N x • g x) atTop
      (𝓝 (∫ x in a..b, (-bernoulliFun 1 (Int.fract x)) • g x)) := by
  have hcont (N : ℕ) : Continuous (sinePrimitive N) :=
    continuous_iff_continuousAt.mpr fun x ↦ (sinePrimitive_hasDerivAt N x).continuousAt
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ ((1 + 2 * π) / π) * ‖g x‖)
    (Eventually.of_forall fun N ↦
      (hg.continuousOn_smul (hcont N).continuousOn).aestronglyMeasurable_restrict_uIoc)
    (Eventually.of_forall fun N ↦ Eventually.of_forall fun x _ ↦ ?_)
    (hg.norm.const_mul _) ?_
  · simp only [norm_smul, Real.norm_eq_abs, sinePrimitive, ← div_div, ← Finset.sum_div,
      abs_div, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (abs_sum_Icc_sin_div_le N (2 * π * x)) Real.pi_pos.le)
      (norm_nonneg _)
  · filter_upwards [(Set.countable_range (Int.cast : ℤ → ℝ)).ae_notMem volume] with x hx _
    simpa only [sinePrimitive] using
      (tendsto_sum_Icc_sin_div_bernoulliFun_one_fract hx).smul (tendsto_const_nhds (x := g x))

private theorem fourier_indicator_Icc_pair {a b : ℝ} {f : ℝ → E} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.uIcc a b)) (n : ℕ) :
    𝓕 ((Set.Icc a b).indicator f) (n : ℝ) + 𝓕 ((Set.Icc a b).indicator f) (-(n : ℝ)) =
      ∫ x in a..b, (2 * Real.cos (n * (2 * π * x))) • f x := by
  have hi (w : ℝ) : IntervalIntegrable
      (fun x ↦ Complex.exp (↑(-2 * π * x * w) * Complex.I) • f x) volume a b := by
    have hexp : Continuous (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * w) * Complex.I)) :=
      by fun_prop
    exact (hexp.continuousOn.smul hf).intervalIntegrable
  rw [fourier_indicator_Icc_eq_intervalIntegral hab, fourier_indicator_Icc_eq_intervalIntegral hab,
    ← intervalIntegral.integral_add (hi _) (hi _)]
  apply intervalIntegral.integral_congr
  intro x _
  have h₁ : ↑(-2 * π * x * (n : ℝ)) * Complex.I = -((↑((n : ℝ) * (2 * π * x)) : ℂ) * I) := by
    push_cast
    ring
  have h₂ : ↑(-2 * π * x * (-(n : ℝ))) * Complex.I = (↑((n : ℝ) * (2 * π * x)) : ℂ) * I := by
    push_cast
    ring
  dsimp only
  rw [h₁, h₂, ← add_smul, ← algebraMap_smul ℂ (2 * Real.cos _) (f x)]
  congr 1
  let θ : ℝ := n * (2 * π * x)
  calc
    Complex.exp (-(↑θ * I)) + Complex.exp (↑θ * I) = 2 * Complex.cos (↑θ) := by
      rw [Complex.two_cos, neg_mul, add_comm]
    _ = ↑(2 * Real.cos θ) := by norm_cast

private theorem sum_fourier_indicator_Icc_eq [CompleteSpace E] {a b : ℝ} {f : ℝ → E} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hderiv : IntervalIntegrable (deriv f) volume a b) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
      (𝓕 ((Set.Icc a b).indicator f) (n : ℝ) + 𝓕 ((Set.Icc a b).indicator f) (-(n : ℝ))) =
      sinePrimitive N b • f b - sinePrimitive N a • f a -
        ∫ x in a..b, sinePrimitive N x • deriv f x := by
  rw [← Set.uIcc_of_le hab] at hf
  have hcont : ContinuousOn f (Set.uIcc a b) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  simp_rw [fourier_indicator_Icc_pair hab hcont]
  rw [← intervalIntegral.integral_finsetSum]
  · simp_rw [← Finset.sum_smul]
    have hcos : Continuous (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, 2 * Real.cos (n * (2 * π * x))) :=
      by fun_prop
    have hparts := intervalIntegral.integral_smul_deriv_eq_deriv_smul
      (fun x _ ↦ sinePrimitive_hasDerivAt N x)
      (fun x hx ↦ (hf x hx).hasDerivAt)
      (hcos.intervalIntegrable a b) hderiv
    apply eq_sub_iff_add_eq.mpr
    rw [hparts]
    abel
  · intro n _
    exact ((by fun_prop : Continuous (fun x : ℝ ↦ 2 * Real.cos (n * (2 * π * x)))).continuousOn.smul
      hcont).intervalIntegrable

/-- For nonnegative noninteger cutoffs, symmetric positive and negative Fourier frequencies
recover the sum of the integer samples of the indicator truncation, less the integral over the
cutoff interval. The paired finite sums express ordinary ordered convergence. -/
theorem tendsto_sum_fourier_indicator_Icc_pair [CompleteSpace E] {a b : ℝ} {f : ℝ → E}
    (ha : 0 ≤ a) (hab : a ≤ b) (haInt : a ∉ Set.range (Int.cast : ℤ → ℝ))
    (hbInt : b ∉ Set.range (Int.cast : ℤ → ℝ))
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hderiv : IntervalIntegrable (deriv f) volume a b) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (𝓕 ((Set.Icc a b).indicator f) (n : ℝ) + 𝓕 ((Set.Icc a b).indicator f) (-(n : ℝ))))
      atTop (𝓝 (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n - ∫ x in a..b, f x)) := by
  have h := (((tendsto_sum_Icc_sin_div_bernoulliFun_one_fract hbInt).smul
      (tendsto_const_nhds (x := f b))).sub
    ((tendsto_sum_Icc_sin_div_bernoulliFun_one_fract haInt).smul
      (tendsto_const_nhds (x := f a)))).sub
      (intervalIntegral_sinePrimitive_tendsto hderiv)
  refine (h.congr fun N ↦ ?_).trans_eq ?_
  · simpa only [sinePrimitive] using (sum_fourier_indicator_Icc_eq hab hf hderiv N).symm
  · rw [sum_Ioc_floor_eq_eulerMaclaurin_one ha hab hf hderiv]
    simp_rw [neg_smul, intervalIntegral.integral_neg]
    abel_nf

end TauCeti
