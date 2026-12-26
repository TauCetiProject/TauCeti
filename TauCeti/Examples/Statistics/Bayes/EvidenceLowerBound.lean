/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Bayes.EvidenceLowerBound.Bool
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.UniformOn
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Evidence lower bounds on a two-point latent space

Exact values of the evidence lower bound `elbo p r` and of the importance-weighted bounds
`L_k = iwElbo p q k` for measures on the latent space `Bool`, where `false` and `true` stand for
the latent values `0` and `1`. They are computed from the closed form
`MeasureTheory.Measure.iwElbo_bool_eq_sum_choose` and from the masses of the singletons.

*The running example.* For the uniform proposal `q` and the model `p = (1/4, 3/4)`, the evidence
is `p(Z) = 1`, the posterior is `p` itself and the weights are `1/2` and `3/2`. The bounds are
`L_k = ∑_{j ≤ k} C(k, j) 2^(-k) log ((k + 2j) / (2k))`, so `L_1 = (1/2) log (3/4)` and
`L_2 = (1/4) log (3/4)`, and `L_1 < L_2 < L_3 < L_4 < 0 = log p(Z)`. The evidence lower bound of
`q` and the relative entropy of `q` from the posterior are `(1/2) log (3/4)` and
`(1/2) log (4/3)`; for `r = δ₁` they are `log (3/4)` and `log (4/3)`.

*Which hypotheses are needed.* The upper bound and monotonicity of the bounds
(`MeasureTheory.Measure.iwElbo_le_log`, `MeasureTheory.Measure.monotoneOn_iwElbo`) assume `k ≥ 1`
and `q ≪ p`; convergence to `log p(Z)` and strict increase can fail without `p ≪ q`. The equality
case of the evidence lower bound (`MeasureTheory.Measure.elbo_eq_log_iff`) and finiteness of the
relative entropy need `r ≪ p`. With Lean's junk value `Real.log 0 = 0`:

* `k ≥ 1`: for `p = q / 2`, `L_1 = log (1/2) < 0 = L_0`.
* `q ≪ p`: for `p = δ₁`, `L_1 = (1/2) log 2 > 0 = log p(Z)` and `L_2 = (1/4) log 2 < L_1`; for
  `p = 2 δ₁`, `L_1 = L_2 = log 2 = log p(Z)` although `q` is not the posterior.
* `p ≪ q`: for `q = δ₀` and `p = δ₀ + δ₁`, `L_k = 0 < log 2 = log p(Z)` for every `k`, and `q`
  is not the posterior although the weight is constant.
* `r ≪ p`: for `p = δ₀` and `r = δ₁`, `elbo p r = 0 = log p(Z)` although `r` is not the
  posterior, and the relative entropy of `r` from the posterior is infinite. The real-valued
  identity still holds here, but only through the junk value `∞.toReal = 0`.

When `q` is the posterior the weight is the constant `p(Z)` and `L_k = log p(Z)` for every
`k ≥ 1`: this is checked for `p = q`, `p = 3 q`, and `p = q / 2` with `q = (1/4, 3/4)`.

## References

* Yuri Burda, Roger Grosse and Ruslan Salakhutdinov, *Importance weighted autoencoders*,
  ICLR 2016; arXiv:1509.00519, Theorem 1, p. 4.
-/

public section

open MeasureTheory Measure Finset TauCeti InformationTheory
open scoped ENNReal

namespace TauCeti.Examples.EvidenceLowerBound

/-- The uniform proposal `q = (1/2, 1/2)` on `Bool`. -/
noncomputable def uniformProposal : Measure Bool := ProbabilityTheory.uniformOn Set.univ

/-- The model `p = (1/4, 3/4)` of the running example: the Bernoulli law giving `true` the mass
`3/4` and `false` the mass `1/4`. -/
noncomputable def runningModel : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨3 / 4, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure uniformProposal :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.uniformOn Set.univ))

instance : IsProbabilityMeasure runningModel :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.bernoulliMeasure _ _ _))

private theorem uniformProposal_singleton (b : Bool) : uniformProposal {b} = 2⁻¹ := by
  rw [uniformProposal, ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

/-- The uniform proposal gives each point of `Bool` the mass `1/2`. -/
@[simp]
theorem measureReal_uniformProposal_singleton (b : Bool) :
    uniformProposal.real {b} = 2⁻¹ := by
  simpa [uniformProposal] using Finset.uniformOn_univ_real_finset {b}

private theorem uniformProposal_singleton_ne_zero (b : Bool) : uniformProposal {b} ≠ 0 := by
  simp [uniformProposal_singleton]

/-- The importance-weighted bounds for the uniform proposal on `Bool`. -/
private theorem iwElbo_uniformProposal (p : Measure Bool) (k : ℕ) :
    iwElbo p uniformProposal k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) / 2 ^ k *
      Real.log (2 * ((k - j : ℕ) * p.real {false} + j * p.real {true}) / k) := by
  rw [iwElbo_bool_eq_sum_choose]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [isWeight_eq_measureReal_singleton_div (uniformProposal_singleton_ne_zero _) (by simp),
    isWeight_eq_measureReal_singleton_div (uniformProposal_singleton_ne_zero _) (by simp),
    measureReal_uniformProposal_singleton, measureReal_uniformProposal_singleton]
  congr 1
  · rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.1 hj), inv_pow,
      div_eq_mul_inv]
  · congr 2
    ring

/-- For a probability measure `q` and `c ≠ 0, ∞`, the posterior of the model `c • q` is `q`, its
evidence is `c`, and every bound `L_k` with `k ≥ 1` is `log c`. -/
private theorem smul_self_posterior {Z : Type*} [MeasurableSpace Z] {q : Measure Z}
    [IsProbabilityMeasure q] {c : ℝ≥0∞}
    (h0 : c ≠ 0) (htop : c ≠ ∞) {k : ℕ} (hk : k ≠ 0) :
    ((c • q) Set.univ)⁻¹ • c • q = q ∧ iwElbo (c • q) q k = Real.log c.toReal ∧
      Real.log ((c • q).real Set.univ) = Real.log c.toReal := by
  refine ⟨?_, iwElbo_smul_self q c hk, ?_⟩
  · simpa only [ProbabilityTheory.cond, restrict_univ] using
      (ProbabilityTheory.cond_smul h0 htop q Set.univ).trans
        (ProbabilityTheory.cond_univ q)
  · rw [measureReal_ennreal_smul_apply, probReal_univ, mul_one]

/-- If `a ^ 2 < b` then `2⁻ᵏ log a < 2⁻⁽ᵏ⁺¹⁾ log b`: the comparison of two consecutive bounds of
the running example. -/
private theorem inv_two_pow_mul_log_lt {k : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ^ 2 < b) :
    (2 ^ k)⁻¹ * Real.log a < (2 ^ (k + 1))⁻¹ * Real.log b := by
  have h := Real.log_lt_log (by positivity) hab
  rw [Real.log_pow, Nat.cast_two] at h
  calc (2 ^ k)⁻¹ * Real.log a = (2 ^ (k + 1))⁻¹ * (2 * Real.log a) := by
        rw [pow_succ]
        field_simp
    _ < (2 ^ (k + 1))⁻¹ * Real.log b := by gcongr

section RunningExample

/-- The model of the running example gives `false` the mass `1/4`. -/
@[simp]
theorem measureReal_runningModel_false : runningModel.real {false} = 4⁻¹ := by
  rw [runningModel, ProbabilityTheory.bernoulliMeasure_real_apply_singleton_right _
    (by decide)]
  norm_num

/-- The model of the running example gives `true` the mass `3/4`. -/
@[simp]
theorem measureReal_runningModel_true : runningModel.real {true} = 3 / 4 := by
  rw [runningModel, ProbabilityTheory.bernoulliMeasure_real_apply_singleton_left _
    (by decide)]

private theorem runningModel_singleton_ne_zero (b : Bool) : runningModel {b} ≠ 0 :=
  (measureReal_ne_zero_iff (measure_ne_top _ _)).1 (by cases b <;> norm_num)

/-- **The running example.** For the uniform proposal `q` and the model `p = (1/4, 3/4)` on
`Bool`, the importance weights are `1/2` and `3/2`, the evidence is `1`, and the posterior is
`p` itself, which is not the proposal. -/
theorem isWeight_runningModel_uniformProposal :
    isWeight runningModel uniformProposal false = 1 / 2 ∧
      isWeight runningModel uniformProposal true = 3 / 2 ∧
      runningModel.real Set.univ = 1 ∧ (runningModel Set.univ)⁻¹ • runningModel = runningModel ∧
      uniformProposal ≠ runningModel := by
  have hne : uniformProposal ≠ runningModel := fun h ↦ by
    have := congrArg (fun μ : Measure Bool ↦ μ.real {true}) h
    norm_num [measureReal_uniformProposal_singleton, measureReal_runningModel_true] at this
  refine ⟨?_, ?_, probReal_univ, inv_measure_univ_smul_eq_self, hne⟩ <;>
  · rw [isWeight_eq_measureReal_singleton_div (uniformProposal_singleton_ne_zero _) (by simp),
      measureReal_uniformProposal_singleton]
    norm_num [measureReal_runningModel_false, measureReal_runningModel_true]

/-- **The bounds of the running example.** For the uniform proposal and the model `(1/4, 3/4)`,
`L_k = ∑_{j ≤ k} C(k, j) 2^(-k) log ((k + 2j) / (2k))`: the number `j` of samples equal to `true`
is binomial, and the average weight is `(k + 2j) / (2k)`. -/
theorem iwElbo_runningModel_uniformProposal (k : ℕ) :
    iwElbo runningModel uniformProposal k = ∑ j ∈ range (k + 1), (k.choose j : ℝ) / 2 ^ k *
      Real.log ((k + 2 * j) / (2 * k)) := by
  rw [iwElbo_uniformProposal]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [measureReal_runningModel_false, measureReal_runningModel_true,
    Nat.cast_sub (mem_range_succ_iff.1 hj),
    show 2 * (((k : ℝ) - j) * 4⁻¹ + j * (3 / 4)) = (k + 2 * j) / 2 by ring, div_div]

/-- For `k ≥ 1`, the bound `L_k` of the running example is `2^(-k)` times the logarithm of the
product `∏_{j ≤ k} ((k + 2j) / (2k))^C(k, j)` of the average weights. -/
private theorem iwElbo_runningModel_uniformProposal_eq_log_prod {k : ℕ} (hk : k ≠ 0) :
    iwElbo runningModel uniformProposal k = (2 ^ k)⁻¹ *
      Real.log (∏ j ∈ range (k + 1), (((k : ℝ) + 2 * j) / (2 * k)) ^ k.choose j) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [iwElbo_runningModel_uniformProposal, Real.log_prod fun j _ ↦ pow_ne_zero _
    (div_pos (add_pos_of_pos_of_nonneg hk' (by positivity)) (by positivity)).ne', mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_pow]
  ring

/-- The first two bounds of the running example: `L_1 = (1/2) log (3/4)` and
`L_2 = (1/4) log (3/4)`. -/
theorem iwElbo_runningModel_uniformProposal_one_two :
    iwElbo runningModel uniformProposal 1 = 2⁻¹ * Real.log (3 / 4) ∧
      iwElbo runningModel uniformProposal 2 = 4⁻¹ * Real.log (3 / 4) := by
  refine ⟨?_, ?_⟩ <;>
  · rw [iwElbo_runningModel_uniformProposal_eq_log_prod (by norm_num)]
    norm_num [prod_range_succ]

/-- **The bounds of the running example increase.** For the uniform proposal and the model
`(1/4, 3/4)`, `L_1 < L_2 < L_3 < L_4 < 0 = log p(Z)`. -/
theorem iwElbo_runningModel_uniformProposal_lt :
    iwElbo runningModel uniformProposal 1 < iwElbo runningModel uniformProposal 2 ∧
      iwElbo runningModel uniformProposal 2 < iwElbo runningModel uniformProposal 3 ∧
      iwElbo runningModel uniformProposal 3 < iwElbo runningModel uniformProposal 4 ∧
      iwElbo runningModel uniformProposal 4 < Real.log (runningModel.real Set.univ) := by
  simp only [iwElbo_runningModel_uniformProposal_eq_log_prod (Nat.succ_ne_zero _), probReal_univ,
    Real.log_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  iterate 3
    exact inv_two_pow_mul_log_lt (by norm_num [prod_range_succ])
      (by norm_num [prod_range_succ, Nat.choose_succ_succ])
  exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg (by norm_num [prod_range_succ])
    (by norm_num [prod_range_succ, Nat.choose_succ_succ]))

/-- **The evidence lower bound identity in the running example.** For the uniform proposal `q`
and the model `p = (1/4, 3/4)`, `elbo p q = (1/2) log (3/4)` and the relative entropy of `q` from
the posterior `p` is `(1/2) log (4/3)`; their sum is `0 = log p(Z)`. -/
theorem elbo_runningModel_uniformProposal :
    elbo runningModel uniformProposal = 2⁻¹ * Real.log (3 / 4) ∧
      klDiv uniformProposal ((runningModel Set.univ)⁻¹ • runningModel) =
        ENNReal.ofReal (2⁻¹ * Real.log (4 / 3)) ∧
      elbo runningModel uniformProposal +
          (klDiv uniformProposal ((runningModel Set.univ)⁻¹ • runningModel)).toReal =
        Real.log (runningModel.real Set.univ) := by
  have he : elbo runningModel uniformProposal = 2⁻¹ * Real.log (3 / 4) := by
    rw [← iwElbo_one]
    exact iwElbo_runningModel_uniformProposal_one_two.1
  have hkl : klDiv uniformProposal ((runningModel Set.univ)⁻¹ • runningModel) =
      ENNReal.ofReal (2⁻¹ * Real.log (4 / 3)) := by
    rw [isWeight_runningModel_uniformProposal.2.2.2.1, klDiv_eq_ofReal_sum_log_singleton
      (absolutelyContinuous_of_forall_singleton_ne_zero runningModel_singleton_ne_zero),
      Fintype.sum_bool, measureReal_uniformProposal_singleton,
      measureReal_uniformProposal_singleton, measureReal_runningModel_false,
      measureReal_runningModel_true, probReal_univ, probReal_univ,
      ← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  refine ⟨he, hkl, ?_⟩
  rw [he, hkl, ENNReal.toReal_ofReal (by positivity), probReal_univ, Real.log_one, ← mul_add,
    ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- **A proposal vanishing at a point.** For `r = δ₁` and the model `p = (1/4, 3/4)`,
`elbo p r = log (3/4)` and the relative entropy of `r` from the posterior `p` is `log (4/3)`. -/
theorem elbo_runningModel_dirac_true :
    elbo runningModel (dirac true) = Real.log (3 / 4) ∧
      klDiv (dirac true) ((runningModel Set.univ)⁻¹ • runningModel) =
        ENNReal.ofReal (Real.log (4 / 3)) := by
  refine ⟨?_, ?_⟩
  · rw [elbo_def, integral_dirac, isWeight_eq_measureReal_singleton_div (by simp) (by simp),
      measureReal_runningModel_true]
    simp
  · rw [isWeight_runningModel_uniformProposal.2.2.2.1, klDiv_eq_ofReal_sum_log_singleton
      (absolutelyContinuous_of_forall_singleton_ne_zero runningModel_singleton_ne_zero),
      Fintype.sum_bool, measureReal_runningModel_false, measureReal_runningModel_true,
      probReal_univ, probReal_univ]
    norm_num

end RunningExample

section Hypotheses

/-- **`k ≥ 1` is needed.** For the model `p = q / 2` of constant weight `1/2`, the first bound is
`L_1 = log (1/2)`, below the junk value `L_0 = log 0 = 0`. -/
theorem iwElbo_half_smul_uniformProposal :
    iwElbo ((2⁻¹ : ℝ≥0∞) • uniformProposal) uniformProposal 1 = Real.log 2⁻¹ ∧
      iwElbo ((2⁻¹ : ℝ≥0∞) • uniformProposal) uniformProposal 1 <
        iwElbo ((2⁻¹ : ℝ≥0∞) • uniformProposal) uniformProposal 0 := by
  rw [iwElbo_smul_self _ _ one_ne_zero, iwElbo_zero]
  refine ⟨by simp, ?_⟩
  simpa using Real.log_neg (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)

/-- **The proposal is the posterior: `p = q`.** The weight is `1` and every bound is
`0 = log p(Z)`. -/
theorem iwElbo_uniformProposal_self (k : ℕ) :
    iwElbo uniformProposal uniformProposal k = Real.log (uniformProposal.real Set.univ) := by
  rw [probReal_univ, Real.log_one]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simpa using iwElbo_smul_self uniformProposal 1 hk

/-- **The proposal is the posterior: `p = 3 q`.** The posterior of `3 q` is `q`, and every bound
`L_k` with `k ≥ 1` is `log 3 = log p(Z)`. -/
theorem iwElbo_three_smul_uniformProposal {k : ℕ} (hk : k ≠ 0) :
    (((3 : ℝ≥0∞) • uniformProposal) Set.univ)⁻¹ • (3 : ℝ≥0∞) • uniformProposal =
        uniformProposal ∧
      iwElbo ((3 : ℝ≥0∞) • uniformProposal) uniformProposal k = Real.log 3 ∧
      Real.log (((3 : ℝ≥0∞) • uniformProposal).real Set.univ) = Real.log 3 := by
  simpa using smul_self_posterior (q := uniformProposal) (c := 3) (by simp) (by simp) hk

/-- **The proposal is the posterior, with evidence other than `1`.** For the proposal
`q = (1/4, 3/4)` and the model `p = q / 2 = (1/8, 3/8)`, the posterior is `q`, and every bound
`L_k` with `k ≥ 1` is `log (1/2) = log p(Z)`. -/
theorem iwElbo_half_smul_runningModel {k : ℕ} (hk : k ≠ 0) :
    (((2⁻¹ : ℝ≥0∞) • runningModel) Set.univ)⁻¹ • (2⁻¹ : ℝ≥0∞) • runningModel = runningModel ∧
      iwElbo ((2⁻¹ : ℝ≥0∞) • runningModel) runningModel k = Real.log 2⁻¹ ∧
      Real.log (((2⁻¹ : ℝ≥0∞) • runningModel).real Set.univ) = Real.log 2⁻¹ := by
  simpa using smul_self_posterior (q := runningModel) (c := 2⁻¹) (by simp) (by simp) hk

/-- **`q ≪ p` is needed for the upper bound and for monotonicity.** For the uniform proposal and
the model `p = δ₁`, the weights are `0` and `2`. With the junk value `Real.log 0 = 0`,
`L_1 = (1/2) log 2` exceeds `log p(Z) = 0`, and `L_2 = (1/4) log 2 < L_1`. -/
theorem iwElbo_dirac_true_uniformProposal :
    iwElbo (dirac true) uniformProposal 1 = 2⁻¹ * Real.log 2 ∧
      iwElbo (dirac true) uniformProposal 2 = 4⁻¹ * Real.log 2 ∧
      Real.log ((dirac true : Measure Bool).real Set.univ) <
        iwElbo (dirac true) uniformProposal 1 ∧
      iwElbo (dirac true) uniformProposal 2 < iwElbo (dirac true) uniformProposal 1 := by
  have h1 : iwElbo (dirac true) uniformProposal 1 = 2⁻¹ * Real.log 2 := by
    rw [iwElbo_uniformProposal]
    norm_num [sum_range_succ]
  have h2 : iwElbo (dirac true) uniformProposal 2 = 4⁻¹ * Real.log 2 := by
    rw [iwElbo_uniformProposal]
    norm_num [sum_range_succ]
  refine ⟨h1, h2, ?_, ?_⟩ <;> simp only [h1, h2, probReal_univ, Real.log_one] <;>
    nlinarith [Real.log_pos one_lt_two]

/-- **`q ≪ p` is needed for the equality case.** For the uniform proposal and the model
`p = 2 δ₁`, the weights are `0` and `4`. With the junk value `Real.log 0 = 0`,
`L_1 = L_2 = log 2 = log p(Z)`, although `q` is not the posterior `δ₁`. -/
theorem iwElbo_two_smul_dirac_true_uniformProposal :
    iwElbo ((2 : ℝ≥0∞) • dirac true) uniformProposal 1 =
        Real.log (((2 : ℝ≥0∞) • dirac true : Measure Bool).real Set.univ) ∧
      iwElbo ((2 : ℝ≥0∞) • dirac true) uniformProposal 2 =
        Real.log (((2 : ℝ≥0∞) • dirac true : Measure Bool).real Set.univ) ∧
      uniformProposal ≠
        (((2 : ℝ≥0∞) • dirac true : Measure Bool) Set.univ)⁻¹ • (2 : ℝ≥0∞) • dirac true := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_two]
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rw [iwElbo_uniformProposal]
    norm_num [sum_range_succ, h4]
    ring
  · rw [iwElbo_uniformProposal]
    norm_num [sum_range_succ, h4]
    ring
  · have := congrArg (· {false}) h
    simp [uniformProposal_singleton] at this

/-- **`p ≪ q` is needed for convergence and strict increase.** For the proposal `q = δ₀` and the
model `p = δ₀ + δ₁`, the weight is `1` at `0`, so `q`-almost everywhere constant. Every bound is
`L_k = 0`, below `log p(Z) = log 2`, and `q` is not the posterior `(1/2, 1/2)`. -/
theorem iwElbo_dirac_add_dirac_dirac_false (k : ℕ) :
    isWeight (dirac false + dirac true) (dirac false) false = 1 ∧
      iwElbo (dirac false + dirac true) (dirac false) k = 0 ∧
      Real.log ((dirac false + dirac true : Measure Bool).real Set.univ) = Real.log 2 ∧
      (dirac false : Measure Bool) ≠
        ((dirac false + dirac true : Measure Bool) Set.univ)⁻¹ • (dirac false + dirac true) := by
  have hw : isWeight (dirac false + dirac true) (dirac false) false = 1 := by
    rw [isWeight_eq_measureReal_singleton_div (by simp) (by simp)]
    simp [measureReal_def]
  refine ⟨hw, ?_, ?_, fun h ↦ ?_⟩
  · rw [iwElbo_bool_eq_sum_choose, sum_range_succ']
    simp [hw]
  · simp [measureReal_def, ENNReal.toReal_add]
    norm_num
  · have h0 : (0 : ℝ≥0∞) = ((dirac false + dirac true : Measure Bool) Set.univ)⁻¹ := by
      simpa using congrArg (· {true}) h
    exact ENNReal.inv_ne_zero.2 (measure_ne_top _ _) h0.symm

/-- **`r ≪ p` is needed for the equality case and for a finite relative entropy.** For the model
`p = δ₀` and `r = δ₁`, the weight vanishes `r`-almost everywhere, so with the junk value
`Real.log 0 = 0` the bound `elbo p r = 0` equals `log p(Z)`, although `r` is not the posterior
`δ₀`, and the relative entropy of `r` from the posterior is infinite. The real-valued evidence
lower bound identity still holds, but only through the junk value `∞.toReal = 0`. -/
theorem elbo_dirac_false_dirac_true :
    elbo (dirac false) (dirac true) = Real.log ((dirac false : Measure Bool).real Set.univ) ∧
      (dirac true : Measure Bool) ≠ ((dirac false : Measure Bool) Set.univ)⁻¹ • dirac false ∧
      klDiv (dirac true) (((dirac false : Measure Bool) Set.univ)⁻¹ • dirac false) = ∞ := by
  have hne : ¬ (dirac true : Measure Bool) ≪ dirac false := fun h ↦ by
    simpa using h (s := {true}) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [elbo_def, integral_dirac, isWeight_eq_measureReal_singleton_div (by simp) (by simp)]
    simp
  · rw [inv_measure_univ_smul_eq_self]
    exact fun h ↦ hne (h ▸ AbsolutelyContinuous.rfl)
  · rw [inv_measure_univ_smul_eq_self, klDiv_of_not_ac hne]

end Hypotheses

end TauCeti.Examples.EvidenceLowerBound
