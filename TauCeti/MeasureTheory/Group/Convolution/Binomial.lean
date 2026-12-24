/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.MeasureTheory.Group.Convolution.Power

/-!
# The binomial theorem for convolution powers

The point mass at the identity commutes with every measure under convolution, so the binomial
theorem holds for the convolution powers of a combination `a • δ₁ + b • μ`:
`(a • δ₁ + b • μ)^{*n} = ∑_{k ≤ n} C(n, k) a^{n-k} b^k • μ^{*k}`.
For a probability measure `μ` and weights `1 - p` and `p` with `p ∈ [0, 1]`, this says that the
random walk which at each step stays put with probability `1 - p` and otherwise takes a step of
law `μ` has, at time `n`, the law of the walk with step law `μ` stopped at an independent
binomial time `K ∼ Bin(n, p)`: its law is the mixture `Bin(n, p).bind (μ^{*·})`.

Lazy random walks use this with `p = 1/2`, to compare their entropy and speed with those of the
original walk.

## Main results

* `MeasureTheory.Measure.finset_sum_mconv`: convolution on the right distributes over finite sums
  of s-finite measures.
* `MeasureTheory.Measure.mconvolutionPower_smul_dirac_one_add_smul`: the binomial expansion of
  `(a • δ₁ + b • μ)^{*n}`.
* `MeasureTheory.Measure.mconvolutionPower_smul_dirac_one_add_smul_eq_bind_binomial`: the
  convolution powers of `(1 - p) • δ₁ + p • μ` are binomial mixtures of those of `μ`.

All three have additive counterparts.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [Monoid α] [MeasurableMul₂ α]

/-- Convolution on the right distributes over finite sums of s-finite measures. -/
@[to_additive /-- Convolution on the right distributes over finite sums of s-finite measures. -/]
theorem finset_sum_mconv {ι : Type*} (s : Finset ι) (ν : ι → Measure α) [∀ i, SFinite (ν i)]
    (μ : Measure α) [SFinite μ] : (∑ i ∈ s, ν i) ∗ₘ μ = ∑ i ∈ s, ν i ∗ₘ μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have : SFinite (∑ i ∈ s, ν i) := by rw [← sum_coe_finset]; infer_instance
    rw [sum_insert hi, sum_insert hi, add_mconv, ih]

/-- The binomial expansion indexed by the antidiagonal, with natural-number multiplicities. -/
@[to_additive convolutionPower_smul_dirac_zero_add_smul_antidiagonal]
private theorem mconvolutionPower_smul_dirac_one_add_smul_antidiagonal (μ : Measure α) [SFinite μ]
    (a b : ℝ≥0∞) (n : ℕ) :
    (a • dirac 1 + b • μ).mconvolutionPower n =
      ∑ ij ∈ antidiagonal n,
        n.choose ij.1 • ((b ^ ij.1 * a ^ ij.2) • μ.mconvolutionPower ij.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : SFinite (∑ ij ∈ antidiagonal n,
        n.choose ij.1 • ((b ^ ij.1 * a ^ ij.2) • μ.mconvolutionPower ij.1)) := by
      rw [← sum_coe_finset]; infer_instance
    -- Pascal's rule splits the sum according to the last factor, `a • δ₁` or `b • μ`.
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j ↦ (b ^ i * a ^ j) • μ.mconvolutionPower i),
      mconvolutionPower_succ, ih, mconv_add, mconv_smul_right, mconv_smul_right, mconv_dirac_one,
      finset_sum_mconv, smul_sum, smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [smul_comm, smul_smul, pow_succ', mul_left_comm]
    · refine Finset.sum_congr rfl fun ij hij ↦ ?_
      rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
        ← Nat.cast_smul_eq_nsmul ℝ≥0∞, mconv_smul_left, mconv_smul_left, smul_smul, smul_smul,
        smul_smul, mconvolutionPower_succ, pow_succ]
      ring_nf

/-- **The binomial theorem for convolution powers**:
`(a • δ₁ + b • μ)^{*n} = ∑_{k ≤ n} C(n, k) a^{n-k} b^k • μ^{*k}`. -/
@[to_additive convolutionPower_smul_dirac_zero_add_smul
  /-- **The binomial theorem for convolution powers**:
  `(a • δ₀ + b • μ)^{*n} = ∑_{k ≤ n} C(n, k) a^{n-k} b^k • μ^{*k}`. -/]
theorem mconvolutionPower_smul_dirac_one_add_smul (μ : Measure α) [SFinite μ] (a b : ℝ≥0∞)
    (n : ℕ) :
    (a • dirac 1 + b • μ).mconvolutionPower n =
      ∑ k ∈ range (n + 1), ((n.choose k : ℝ≥0∞) * a ^ (n - k) * b ^ k) • μ.mconvolutionPower k := by
  rw [mconvolutionPower_smul_dirac_one_add_smul_antidiagonal,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, mul_assoc, mul_comm (b ^ k)]

/-- The convolution powers of `(1 - p) • δ₁ + p • μ` are binomial mixtures of those of `μ`:
`((1 - p) • δ₁ + p • μ)^{*n} = Bin(n, p).bind (μ^{*·})`. -/
@[to_additive convolutionPower_smul_dirac_zero_add_smul_eq_bind_binomial
  /-- The convolution powers of `(1 - p) • δ₀ + p • μ` are binomial mixtures of those of `μ`:
  `((1 - p) • δ₀ + p • μ)^{*n} = Bin(n, p).bind (μ^{*·})`. -/]
theorem mconvolutionPower_smul_dirac_one_add_smul_eq_bind_binomial (μ : Measure α) [SFinite μ]
    (p : unitInterval) (n : ℕ) :
    (ENNReal.ofReal (1 - p) • dirac 1 + ENNReal.ofReal p • μ).mconvolutionPower n =
      (binomial n p).bind μ.mconvolutionPower := by
  ext s hs
  rw [mconvolutionPower_smul_dirac_one_add_smul, binomial_eq_sum_dirac,
    Measure.bind_apply hs .of_discrete, lintegral_finsetSum_measure, ← Nat.range_succ_eq_Iic,
    FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp : (0 : ℝ) ≤ p := unitInterval.nonneg p
  have hq : (0 : ℝ) ≤ 1 - p := unitInterval.one_sub_nonneg p
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp,
    ENNReal.ofReal_pow hq, ENNReal.ofReal_natCast]
  ring

end MeasureTheory.Measure
