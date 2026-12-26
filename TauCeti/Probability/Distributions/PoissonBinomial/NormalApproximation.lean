/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Gaussian.Stein.IndependentSum
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Stein.SizeBias
import TauCeti.Probability.Distributions.PoissonBinomial.SizeBias

/-!
# Normal approximation of sums of independent Bernoulli variables in `W₁`

Let `B₁, …, Bₙ` be independent Bernoulli variables with success probabilities `pᵢ`, write
`qᵢ = 1 - pᵢ`, and let `σ² = ∑ pᵢ qᵢ` be the variance of `∑ Bᵢ`, a Poisson-binomial count.
The bound `W₁(law of ∑ Xᵢ, γ) ≤ 2 ∑ E Xᵢ² · E|Xᵢ| + ∑ E|Xᵢ|³` of
`TauCeti.Probability.wassersteinEDist_map_sum_le`, applied to the centred and scaled summands
`Xᵢ = (Bᵢ - pᵢ) / σ`, gives a rate for the central limit theorem for Poisson-binomial laws
(`ProbabilityTheory.HasLaw.tendstoInDistribution_poissonBinomialMeasure`). The two-point law of
`Xᵢ` gives `E Xᵢ² = pᵢ qᵢ / σ²`, `E|Xᵢ| = 2 pᵢ qᵢ / σ` and
`E|Xᵢ|³ = pᵢ qᵢ (pᵢ² + qᵢ²) / σ³`, and `pᵢ² + qᵢ² + 4 pᵢ qᵢ = 1 + 2 pᵢ qᵢ`, so the bound is
`σ⁻³ ∑ pᵢ qᵢ (1 + 2 pᵢ qᵢ)`. For `n` variables with the same `p ∈ (0, 1)` this is
`(1 + 2 p q) / √(n p q)`, which is `3/√n` for `p = 1/2`.

A second bound comes from the size-bias coupling that replaces one variable, chosen with
probability proportional to `pᵢ`, by `1`
(`TauCeti.Probability.integral_sum_mul_comp_sum_of_hasLaw_bernoulliMeasure`). It moves the sum by
`1 - Bᵢ`, and `TauCeti.Probability.wassersteinEDist_le_of_sum_sizeBias` gives
`√(2/π) σ⁻² √(∑ pᵢ³ qᵢ) + σ⁻¹`. For a common `p` this is `(1 + √(2/π) p) / √(n p q)`, smaller than
the first bound exactly when `2 q > √(2/π)`, that is for `p` below about `0.6`.

## Main results

* `TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_le`: the standardised sum of
  independent Bernoulli variables is within `σ⁻³ ∑ pᵢ qᵢ (1 + 2 pᵢ qᵢ)` of `γ` in `W₁`.
* `TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_const_le`: the case of a common
  success probability, with the bound `(1 + 2 p q) / √(n p q)`.
* `TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_le_sqrt_add` and
  `TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_const_le_sqrt_add`: the bounds
  `√(2/π) σ⁻² √(∑ pᵢ³ qᵢ) + σ⁻¹` and `√(2/π) √(p / (n q)) + 1 / √(n p q)` of the size-bias
  coupling.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293,
  Theorem 3.13 and Corollary 3.15, pp. 23–25.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]

/-- **Centred Bernoulli variables.** Let the `Bᵢ` be independent Bernoulli variables with success
probabilities `pᵢ`, write `qᵢ = 1 - pᵢ`, and let `σ² = ∑ pᵢ qᵢ`, the variance of `∑ Bᵢ`, be
positive. Then the law of the standardised sum `(∑ Bᵢ - ∑ pᵢ) / σ` is within
`σ⁻³ ∑ pᵢ qᵢ (1 + 2 pᵢ qᵢ)` of the standard normal law in `W₁`. -/
theorem wassersteinEDist_map_sum_bernoulli_le {p : ι → unitInterval} {B : ι → Ω → ℝ}
    (hindep : iIndepFun B P) (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P)
    (hσ : 0 < ∑ i, (p i : ℝ) * (1 - p i)) :
    wassersteinEDist 1
        (P.map fun ω => (∑ i, B i ω - ∑ i, (p i : ℝ)) / √(∑ i, (p i : ℝ) * (1 - p i)))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∑ i, (p i : ℝ) * (1 - p i) * (1 + 2 * (p i * (1 - p i)))) /
        √(∑ i, (p i : ℝ) * (1 - p i)) ^ 3) := by
  set c := √(∑ i, (p i : ℝ) * (1 - p i))
  have hc : 0 < c := Real.sqrt_pos.2 hσ
  have hc2 : c ^ 2 = ∑ i, (p i : ℝ) * (1 - p i) := Real.sq_sqrt hσ.le
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ.ne'
  have := (hB i₀).isProbabilityMeasure
  have hp0 (i : ι) : (0 : ℝ) ≤ p i := unitInterval.nonneg _
  have hp1 (i : ι) : (0 : ℝ) ≤ 1 - p i := unitInterval.one_sub_nonneg _
  -- the summands are `Xᵢ = (Bᵢ - pᵢ) / σ`, which take the values `qᵢ / σ` and `-pᵢ / σ`
  have hint (i : ι) (g : ℝ → ℝ) :
      ∫ ω, g ((B i ω - p i) / c) ∂P = p i * g ((1 - p i) / c) + (1 - p i) * g (-p i / c) := by
    have h := (hB i).integral_comp (f := fun x => g ((x - p i) / c))
      (integrable_bernoulliMeasure _ _ _ _).aestronglyMeasurable
    rw [integral_bernoulliMeasure] at h
    simpa only [Function.comp_apply, smul_eq_mul, zero_sub] using h
  have h1 (i : ι) : ∫ ω, (B i ω - p i) / c ∂P = 0 := (hint i id).trans (by simp only [id]; ring)
  have h2 (i : ι) : ∫ ω, ((B i ω - p i) / c) ^ 2 ∂P = p i * (1 - p i) / c ^ 2 :=
    (hint i (· ^ 2)).trans (by field_simp; ring)
  have h3 (i : ι) : ∫ ω, |(B i ω - p i) / c| ∂P = 2 * (p i * (1 - p i)) / c :=
    (hint i (|·|)).trans (by
      simp only [abs_div, abs_neg, abs_of_nonneg (hp0 i), abs_of_nonneg (hp1 i), abs_of_pos hc]
      ring)
  have h4 (i : ι) : ∫ ω, |(B i ω - p i) / c| ^ 3 ∂P =
      p i * (1 - p i) * (p i ^ 2 + (1 - p i) ^ 2) / c ^ 3 :=
    (hint i (|·| ^ 3)).trans (by
      simp only [abs_div, abs_neg, abs_of_nonneg (hp0 i), abs_of_nonneg (hp1 i), abs_of_pos hc]
      field_simp
      ring)
  have hX (i : ι) : MemLp (fun ω => (B i ω - p i) / c) 3 P :=
    (hB i).memLp_comp (f := fun y => (y - p i) / c)
      ((integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).1
        (integrable_bernoulliMeasure _ _ _ _))
  have hvar : ∑ i, ∫ ω, ((B i ω - p i) / c) ^ 2 ∂P = 1 := by
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_div, ← hc2]
    exact div_self (by positivity)
  simp only [← Finset.sum_sub_distrib, Finset.sum_div]
  refine (wassersteinEDist_map_sum_le (X := fun i ω => (B i ω - p i) / c)
    (hindep.comp (fun i x => (x - p i) / c) fun _ => by fun_prop) hX h1 hvar).trans_eq ?_
  simp only [h2, h3, h4]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

/-- **Identically distributed centred Bernoulli variables.** For `n ≥ 1` independent Bernoulli
variables `Bᵢ` with success probability `p ∈ (0, 1)` and `q = 1 - p`, the law of
`(∑ Bᵢ - n p) / √(n p q)` is within `(1 + 2 p q) / √(n p q)` of the standard normal law in `W₁`.
For `p = 1/2` this is `3 / √n`, the bound for `n` Rademacher signs. -/
theorem wassersteinEDist_map_sum_bernoulli_const_le [Nonempty ι] {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {B : ι → Ω → ℝ} (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) :
    wassersteinEDist 1
        (P.map fun ω => (∑ i, B i ω - Fintype.card ι * p) / √(Fintype.card ι * (p * (1 - p))))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal ((1 + 2 * (p * (1 - p))) / √(Fintype.card ι * (p * (1 - p)))) := by
  have hv : 0 < (Fintype.card ι : ℝ) * (p * (1 - p)) :=
    mul_pos (Nat.cast_pos.2 Fintype.card_pos) (mul_pos hp₀ (sub_pos.2 hp₁))
  have h := wassersteinEDist_map_sum_bernoulli_le (p := fun _ => p) hindep hB
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hv)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  refine h.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [pow_succ, Real.sq_sqrt hv.le]
  have := Real.sqrt_pos.2 hv
  field_simp

/-- The variance of a linear combination of independent Bernoulli variables. -/
private theorem variance_sum_mul_of_hasLaw_bernoulliMeasure {p : ι → unitInterval}
    {B : ι → Ω → ℝ} (hindep : iIndepFun B P) (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P)
    (hL : ∀ i, MemLp (B i) 2 P) (c : ι → ℝ) :
    variance (fun ω => ∑ i, c i * B i ω) P = ∑ i, c i ^ 2 * (p i * (1 - p i)) := by
  have h := IndepFun.variance_sum (s := Finset.univ) (X := fun i ω => c i * B i ω)
    (fun i _ => (hL i).const_mul (c i)) fun i _ j _ hij =>
      (hindep.indepFun hij).comp (measurable_const_mul (c i)) (measurable_const_mul (c j))
  simp only [variance_const_mul, variance_of_hasLaw_bernoulliMeasure (hB _)] at h
  rw [← h]
  congr 1
  ext ω
  simp

/-- **Centred Bernoulli variables, through the size-bias coupling.** Let the `Bᵢ` be independent
Bernoulli variables with success probabilities `pᵢ`, write `qᵢ = 1 - pᵢ`, and let
`σ² = ∑ pᵢ qᵢ`, the variance of `∑ Bᵢ`, be positive. Then the law of the standardised sum
`(∑ Bᵢ - ∑ pᵢ) / σ` is within `√(2/π) σ⁻² √(∑ pᵢ³ qᵢ) + σ⁻¹` of the standard normal law in `W₁`.
The first term is at most `√(2/π) σ⁻¹ maxᵢ pᵢ`. The bound of
`TauCeti.Probability.wassersteinEDist_map_sum_bernoulli_le` is `σ⁻¹ + 2 σ⁻³ ∑ (pᵢ qᵢ)²`; neither
bound is always the smaller one. -/
theorem wassersteinEDist_map_sum_bernoulli_le_sqrt_add {p : ι → unitInterval} {B : ι → Ω → ℝ}
    (hindep : iIndepFun B P) (hB : ∀ i, HasLaw (B i) Ber(1, 0, p i) P)
    (hσ : 0 < ∑ i, (p i : ℝ) * (1 - p i)) :
    wassersteinEDist 1
        (P.map fun ω => (∑ i, B i ω - ∑ i, (p i : ℝ)) / √(∑ i, (p i : ℝ) * (1 - p i)))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / Real.pi) * √(∑ i, (p i : ℝ) ^ 3 * (1 - p i)) /
        (∑ i, (p i : ℝ) * (1 - p i)) + 1 / √(∑ i, (p i : ℝ) * (1 - p i))) := by
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ.ne'
  have := (hB i₀).isProbabilityMeasure
  have hs := Real.sqrt_pos.2 hσ
  have hsq := Real.sq_sqrt hσ.le
  have hL (i : ι) : MemLp (B i) 2 P :=
    (hB i).memLp_comp (f := id) ((memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_bernoulliMeasure _ _ _ _))
  have hS : AEMeasurable (fun ω => ∑ i, B i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hB i).aemeasurable
  have hmean : ∫ ω, ∑ i, B i ω ∂P = ∑ i, (p i : ℝ) := by
    rw [integral_finsetSum _ fun i _ => (hL i).integrable one_le_two]
    exact Finset.sum_congr rfl fun i _ => integral_of_hasLaw_bernoulliMeasure (hB i)
  -- replacing `Bᵢ` by `1` moves the sum by `1 - Bᵢ`
  have hinc (i : ι) (ω : Ω) : ∑ j, B j ω - B i ω + 1 - ∑ j, B j ω = 1 - B i ω := by ring
  have hsqi (i : ι) : ∫ ω, (1 - B i ω) ^ 2 ∂P = (1 - p i : ℝ) := by
    have h := (hB i).integral_comp (f := fun x => (1 - x) ^ 2)
      (integrable_bernoulliMeasure _ _ _ _).aestronglyMeasurable
    rw [integral_bernoulliMeasure] at h
    simpa using h
  have key := wassersteinEDist_le_of_sum_sizeBias (a := fun i => (p i : ℝ))
    (Xs := fun i ω => ∑ j, B j ω - B i ω + 1) hS (fun i => unitInterval.nonneg _)
    (fun i => by simpa only [hinc] using! (memLp_const (1 : ℝ)).sub (hL i)) hs
    (by simpa [hsq] using variance_sum_mul_of_hasLaw_bernoulliMeasure hindep hB hL 1) fun f =>
      integral_sum_mul_comp_sum_of_hasLaw_bernoulliMeasure hindep hB f.continuous.measurable
  have hV : variance (fun ω => ∑ i, (p i : ℝ) * (1 - B i ω)) P =
      ∑ i, (p i : ℝ) ^ 3 * (1 - p i) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [variance_const_sub (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hL i).aestronglyMeasurable.const_mul _),
      variance_sum_mul_of_hasLaw_bernoulliMeasure hindep hB hL, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hinc, hV, hsqi, hmean, hsq] at key
  refine key.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [pow_succ, hsq, div_mul_cancel_left₀ hσ.ne', one_div]

/-- **Identically distributed centred Bernoulli variables, through the size-bias coupling.** For
`n ≥ 1` independent Bernoulli variables `Bᵢ` with success probability `p ∈ (0, 1)`, the law of
`(∑ Bᵢ - n p) / √(n p (1 - p))` is within `√(2/π) √(p / (n (1 - p))) + 1 / √(n p (1 - p))` of the
standard normal law in `W₁`. -/
theorem wassersteinEDist_map_sum_bernoulli_const_le_sqrt_add [Nonempty ι] {p : unitInterval}
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) {B : ι → Ω → ℝ} (hindep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) Ber(1, 0, p) P) :
    wassersteinEDist 1
        (P.map fun ω => (∑ i, B i ω - Fintype.card ι * p) / √(Fintype.card ι * (p * (1 - p))))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / Real.pi) * √(p / (Fintype.card ι * (1 - p))) +
        1 / √(Fintype.card ι * (p * (1 - p)))) := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hq : 0 < 1 - (p : ℝ) := sub_pos.2 hp₁
  have hv := mul_pos hn (mul_pos hp₀ hq)
  have h := wassersteinEDist_map_sum_bernoulli_le_sqrt_add (p := fun _ => p) hindep hB
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hv)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  refine h.trans_eq (congrArg (fun x => ENNReal.ofReal (x + _)) ?_)
  rw [mul_div_assoc]
  congr 1
  rw [div_eq_iff hv.ne', ← Real.sqrt_sq hv.le, ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

end TauCeti.Probability
