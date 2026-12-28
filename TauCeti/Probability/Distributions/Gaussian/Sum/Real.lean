/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.InfinitelyDivisible.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Sums and sample means of real Gaussian laws

Iterating Mathlib's `ProbabilityTheory.gaussianReal_conv_gaussianReal`, the `n`-fold convolution
power of `gaussianReal m v` is `gaussianReal (n * m) (n * v)`: this is the law of a sum of `n`
independent random variables with common law `gaussianReal m v`. Rescaling, their sample mean has
law `gaussianReal m (v / n)`. More generally, a linear combination `∑ i ∈ s, a i * X i` of
independent variables `X i ∼ N(μ i, v i)` is Gaussian with mean `∑ i ∈ s, a i * μ i` and variance
`∑ i ∈ s, v i * a i ^ 2`.

## Main results

* `TauCeti.Probability.gaussianReal_convolutionPower`: the convolution powers of a real Gaussian
  law, and `TauCeti.Probability.iidSumLaw_gaussianReal`: the law of a sum of independent draws.
* `ProbabilityTheory.iIndepFun.hasLaw_finset_sum_div_card_gaussianReal`: the law of the sample
  mean of independent random variables with a common real Gaussian law.
* `ProbabilityTheory.iIndepFun.hasLaw_sum_mul_gaussianReal`: the law of a linear combination of
  independent real Gaussian variables.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- The `n`-fold convolution power of `gaussianReal m v` is `gaussianReal (n * m) (n * v)`. -/
@[simp]
theorem gaussianReal_convolutionPower (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (gaussianReal m v).convolutionPower n = gaussianReal (n * m) (n * v) := by
  induction n with
  | zero => simp [gaussianReal_zero_var]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, gaussianReal_conv_gaussianReal]
    congr 1 <;> push_cast <;> ring

/-- The law of the sum of `n` independent draws from `gaussianReal m v` is
`gaussianReal (n * m) (n * v)`. For `n = 0` this is the Dirac mass at `0`. -/
@[simp]
theorem iidSumLaw_gaussianReal (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    iidSumLaw (gaussianReal m v) n = gaussianReal (n * m) (n * v) := by
  rw [iidSumLaw_eq_convolutionPower, gaussianReal_convolutionPower]

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

/-- The mean `(∑ i ∈ s, X i) / #s` of independent random variables with common law
`gaussianReal m v`, over a nonempty finite set `s`, has law `gaussianReal m (v / #s)`. Only the
variables indexed by `s` need be independent and Gaussian. -/
theorem hasLaw_finset_sum_div_card_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι} (hind : iIndepFun (s.restrict X) P) {m : ℝ}
    {v : ℝ≥0} (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal m v) P) (hs : s.Nonempty) :
    HasLaw (fun ω => (∑ i ∈ s, X i ω) / s.card) (gaussianReal m ((s.card : ℝ≥0)⁻¹ * v)) P := by
  have hsum := hind.hasLaw_sum_convolutionPower fun i => hX i i.property
  rw [Fintype.card_coe, gaussianReal_convolutionPower] at hsum
  have hmean := gaussianReal_div_const hsum s.card
  simp only [Finset.sum_apply, Finset.restrict_def] at hmean
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  convert hmean using 2 with ω
  · rw [← Finset.sum_coe_sort s]
  · field_simp
  · ext
    simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
    field_simp

/-- **Linear combinations of independent real Gaussians.** If the variables indexed by `s` are
independent with laws `gaussianReal (μ i) (v i)`, then `∑ i ∈ s, a i * X i` has law
`gaussianReal (∑ i ∈ s, a i * μ i) (∑ i ∈ s, v i * ‖a i‖₊ ^ 2)`. -/
theorem hasLaw_sum_mul_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} {μ : ι → ℝ} {v : ι → ℝ≥0} (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal (μ i) (v i)) P) (a : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * X i ω)
      (gaussianReal (∑ i ∈ s, a i * μ i) (∑ i ∈ s, v i * ‖a i‖₊ ^ 2)) P := by
  convert hInd.hasLaw_sum_mul hLaw a using 1
  -- Write both parameters as sums over the subtype of `s`, as in the product law.
  rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort s]
  exact (map_dotProduct_pi_gaussianReal (fun i : s ↦ a i) (fun i : s ↦ μ i) fun i : s ↦ v i).symm

end ProbabilityTheory.iIndepFun
