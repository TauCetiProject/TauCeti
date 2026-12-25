/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.BinaryRelativeEntropy
public import TauCeti.Probability.Distributions.Binomial.Chernoff
public import TauCeti.Probability.Distributions.Poisson.Chernoff
public import TauCeti.Probability.Moments.Poisson.Tail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# Chernoff bounds on coins and on the Poisson law

Worked examples for the Poisson moment bounds `TauCeti.Probability.HasPoissonUpperMGF` and
`TauCeti.Probability.HasPoissonLowerMGF`, the multiplicative Chernoff tails they give, and
Hoeffding's relative-entropy bound. They compute both sides of the general theorems on small
models, showing which bounds are attained and which hypotheses cannot be dropped.

* **Coins.** On `n` independent coins with success probability `p`, the sum `S` of the coins has
  moment generating function exactly `∏ (1 + p (e^t - 1))`, the bound of
  `ProbabilityTheory.iIndepFun.mgf_sum_le_prod_of_mem_Icc`, so that bound is attained by
  Bernoulli summands. `S` has both Poisson moment bounds with parameter `n p`, and
  `P(S ≥ n) = p^n` and `P(S ≤ 0) = (1 - p)^n`.
* **Hoeffding's bound is attained at `q = 1`.** For `p > 0`, `p^n = exp (-n klBin 1 p)`, so the
  bound `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_klBin` holds with equality on
  coins at `q = 1`; for two fair coins both sides are `1/4 = exp (-2 log 2)`.
* **Two fair coins against the multiplicative tails.** With `m = 1` and `δ = 1`, the upper tail
  `P(S ≥ 2) = 1/4` is below the bound `exp (-klFun 2) = e/4`, and the lower tail `P(S ≤ 0) = 1/4`
  is below `exp (-klFun 0) = e^(-1)`; with `δ = 1/2`, `P(S ≤ 1/2) = 1/4 ≤ e^(-1/8)`.
* **The constant `1/2`.** The bound for independent sums, applied to the constant `1/2`, is the
  arithmetic–geometric mean inequality `e^(t/2) ≤ (1 + e^t)/2`.
* **Independent variables satisfy the Panconesi–Srinivasan condition** with `q i = E X i`, so
  the bound under that condition recovers the bound for independent sums at `t ≥ 0`.
* **A repeated coin.** For `X₁ = X₂` a single fair coin, `E X₁ X₂ = 1/2 > 1/4`: the
  Panconesi–Srinivasan condition fails with `q i = 1/2`, and so does the conclusion of
  `TauCeti.Probability.measureReal_sum_ge_le_exp_klBin_of_cylinder`, since
  `P(X₁ + X₂ ≥ 2) = 1/2 > 1/4`.
* **The Poisson law** of mean `1` has both Poisson moment bounds with parameter `1`, and its tail
  `P(S ≥ 6) = 1 - (163/60) e^(-1)` is below the bound `2^(-6)` of
  `TauCeti.Probability.HasPoissonUpperMGF.measureReal_ge_le_two_rpow_neg`.
* **The constant `-1`** has the lower Poisson moment bound for no parameter, since that bound
  forces `S ≥ 0` almost surely.
* **The binomial law** with mean `n p` satisfies `P(S ≥ 2 n p) ≤ exp (-n p / 3)`, and `n`
  independent `[0, 1]`-valued summands with means at most `1/2` satisfy
  `P(S ≥ 3n/4) ≤ (16/27)^(n/4)`, as `klBin (3/4) (1/2) = log (27/16) / 4`.

## References

* M. Mitzenmacher and E. Upfal, *Probability and Computing*, 2nd ed., Cambridge University Press
  (2017), Chapter 4.
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30.
* R. Impagliazzo and V. Kabanets, *Constructive proofs of concentration bounds*, APPROX-RANDOM
  2010, LNCS 6302, 617-631, Theorem 1.1.
-/

public section

open Finset MeasureTheory ProbabilityTheory Real InformationTheory unitInterval
open TauCeti TauCeti.Probability

namespace TauCeti.Examples.PoissonChernoff

/-! ### Coins -/

/-- The law of `n` independent coins with success probability `p`: the product of `n` Bernoulli
laws on `ℕ` with values `1` (probability `p`) and `0`. -/
noncomputable abbrev coins (n : ℕ) (p : I) : Measure (Fin n → ℕ) :=
  Measure.pi fun _ ↦ Ber((1 : ℕ), 0, p)

/-- The coins, as real variables, are independent. -/
theorem iIndepFun_coins (n : ℕ) (p : I) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → ℕ) ↦ (ω i : ℝ)) (coins n p) :=
  iIndepFun_pi (X := fun _ (k : ℕ) ↦ (k : ℝ)) fun _ ↦ measurable_from_nat.aemeasurable

/-- Each coin is almost everywhere measurable. -/
theorem aemeasurable_coins (n : ℕ) (p : I) (i : Fin n) :
    AEMeasurable (fun ω : Fin n → ℕ ↦ (ω i : ℝ)) (coins n p) :=
  (hasLaw_cast_eval_bernoulliMeasure (fun _ ↦ p) i).aemeasurable

/-- Each coin takes values in `[0, 1]` almost surely. -/
theorem ae_coins_mem_Icc (n : ℕ) (p : I) (i : Fin n) :
    ∀ᵐ ω ∂coins n p, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hX := hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin n ↦ p) i
  have h : ∀ᵐ x ∂Ber((1 : ℝ), 0, p), x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem p measurableSet_Icc.compl (by simp)
      (by simp)
  exact (hX.ae_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc.mem).2 h

/-- Each coin has mean `p`. -/
theorem integral_coins (n : ℕ) (p : I) (i : Fin n) : ∫ ω, (ω i : ℝ) ∂coins n p = p :=
  integral_of_hasLaw_bernoulliMeasure (hasLaw_cast_eval_bernoulliMeasure (fun _ ↦ p) i)

/-- The number of successes among the coins has the binomial law `Bin(n, p)`. -/
theorem hasLaw_sum_coins (n : ℕ) (p : I) :
    HasLaw (fun ω : Fin n → ℕ ↦ ∑ i, ω i) Bin(n, p) (coins n p) := by
  simpa using iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_pi (X := fun _ (k : ℕ) ↦ k) fun _ ↦ measurable_id.aemeasurable)
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)) i).hasLaw

/-- **Bernoulli summands attain the bound for independent sums.** The moment generating function
of the sum of the coins is exactly `∏ i, (1 + p i (e^t - 1))` with `p i = E X i`, the bound of
`ProbabilityTheory.iIndepFun.mgf_sum_le_prod_of_mem_Icc`, for every real `t`. -/
theorem mgf_sum_coins (n : ℕ) (p : I) (t : ℝ) :
    mgf (fun ω : Fin n → ℕ ↦ ∑ i, (ω i : ℝ)) (coins n p) t =
      ∏ i, (1 + (∫ ω, (ω i : ℝ) ∂coins n p) * (exp t - 1)) := by
  have h := (iIndepFun_coins n p).mgf_sum₀ (t := t) (aemeasurable_coins n p) univ
  simp only [Finset.sum_fn] at h
  rw [h]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [(hasLaw_cast_eval_bernoulliMeasure (fun _ ↦ p) i).mgf_bernoulliMeasure, integral_coins]
  ring

/-- **A binomial count has the upper Poisson moment bound.** The sum of `n` coins with success
probability `p` has the upper Poisson moment bound with parameter `n p`; the lower one is
`TauCeti.Examples.PoissonChernoff.hasPoissonLowerMGF_sum_coins`. -/
theorem hasPoissonUpperMGF_sum_coins (n : ℕ) (p : I) :
    HasPoissonUpperMGF (fun ω : Fin n → ℕ ↦ ∑ i, (ω i : ℝ)) (n * p) (coins n p) :=
  ((iIndepFun_coins n p).mgf_sum_le_prod_of_mem_Icc (fun i _ ↦ aemeasurable_coins n p i)
    (fun i _ ↦ ae_coins_mem_Icc n p i)).2.1 _ (by simp [integral_coins])

/-- The sum of `n` coins with success probability `p` has the lower Poisson moment bound with
parameter `n p`. -/
theorem hasPoissonLowerMGF_sum_coins (n : ℕ) (p : I) :
    HasPoissonLowerMGF (fun ω : Fin n → ℕ ↦ ∑ i, (ω i : ℝ)) (n * p) (coins n p) :=
  ((iIndepFun_coins n p).mgf_sum_le_prod_of_mem_Icc (fun i _ ↦ aemeasurable_coins n p i)
    (fun i _ ↦ ae_coins_mem_Icc n p i)).2.2 _ (by simp [integral_coins])

/-- An event about the real sum of the coins has the mass of the corresponding event under
`Bin(n, p)`. -/
private theorem coins_real_sum_eq_binomial (n : ℕ) (p : I) (P : ℝ → Prop) :
    (coins n p).real {ω | P (∑ i, (ω i : ℝ))} = Bin(n, p).real {k : ℕ | P k} := by
  simpa using (hasLaw_sum_coins n p).measureReal_eq (p := fun k : ℕ ↦ P k) .of_discrete

/-- All `n` coins succeed with probability `p^n`. -/
theorem coins_real_sum_ge (n : ℕ) (p : I) :
    (coins n p).real {ω | (n : ℝ) ≤ ∑ i, (ω i : ℝ)} = p ^ n := by
  rw [coins_real_sum_eq_binomial n p (fun x ↦ (n : ℝ) ≤ x), ← binomial_real_self n p]
  refine measureReal_congr ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, p)))] with k hk
  simp only [id_eq] at hk
  simp only [Nat.cast_le, Set.mem_singleton_iff]
  omega

/-- All `n` coins fail with probability `(1 - p)^n`. -/
theorem coins_real_sum_le_zero (n : ℕ) (p : I) :
    (coins n p).real {ω | ∑ i, (ω i : ℝ) ≤ 0} = (1 - p) ^ n := by
  rw [coins_real_sum_eq_binomial n p (· ≤ 0), ← binomial_real_zero n p]
  congr 1
  ext k
  simp

/-- The sum of two fair coins is at most `1/2` exactly when both fail, with probability `1/4`. -/
theorem coins_two_half_real_sum_le_half :
    (coins 2 half).real {ω | ∑ i, (ω i : ℝ) ≤ (1 - 1 / 2) * 1} = 1 / 4 := by
  have hset : {k : ℕ | (k : ℝ) ≤ (1 - 1 / 2) * 1} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      have hk1 : (k : ℝ) < 1 := by linarith
      exact Nat.lt_one_iff.1 (by exact_mod_cast hk1)
    · rintro rfl
      norm_num
  rw [coins_real_sum_eq_binomial 2 half (· ≤ (1 - 1 / 2) * 1), hset, binomial_real_zero]
  norm_num [coe_half]

/-! ### Hoeffding's relative-entropy bound is attained at `q = 1` -/

/-- **Hoeffding's bound is attained at `q = 1`.** For `p > 0`, all `n` coins succeed with
probability exactly `exp (-n klBin 1 p) = p^n`, the bound of
`ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_klBin` at `q = 1`. -/
theorem coins_real_sum_ge_eq_exp_klBin (n : ℕ) {p : I} (hp : 0 < (p : ℝ)) :
    (coins n p).real {ω | 1 * (#(univ : Finset (Fin n)) : ℝ) ≤ ∑ i, (ω i : ℝ)} =
      exp (-(#(univ : Finset (Fin n)) * klBin 1 p)) := by
  rw [card_univ, Fintype.card_fin, one_mul, coins_real_sum_ge, klBin_one_left, mul_neg, neg_neg,
    ← log_pow, exp_log (pow_pos hp n)]

/-- The general bound applies to the coins with `p ≤ q = 1`. -/
example (n : ℕ) (p : I) :
    (coins n p).real {ω | 1 * (#(univ : Finset (Fin n)) : ℝ) ≤ ∑ i, (ω i : ℝ)} ≤
      exp (-(#(univ : Finset (Fin n)) * klBin 1 p)) :=
  (iIndepFun_coins n p).measureReal_sum_ge_le_exp_klBin (fun i _ ↦ aemeasurable_coins n p i)
    (fun i _ ↦ ae_coins_mem_Icc n p i) p.property.2 le_rfl (by simp [integral_coins])

/-- Two fair coins both succeed with probability `1/4`. -/
theorem coins_two_half_real_sum_ge_two :
    (coins 2 half).real {ω | (2 : ℝ) ≤ ∑ i, (ω i : ℝ)} = 1 / 4 := by
  have h := coins_real_sum_ge 2 half
  push_cast at h
  exact h.trans (by norm_num [coe_half])

/-- For two fair coins the bound of Hoeffding at `p = 1/2` and `q = 1` is
`exp (-2 klBin 1 (1/2)) = exp (-2 log 2) = 1/4`, the probability that both succeed. -/
theorem exp_neg_two_mul_klBin_one_one_div_two : exp (-(2 * klBin 1 (1 / 2))) = 1 / 4 := by
  rw [klBin_one_left, one_div, log_inv, neg_neg, exp_neg, mul_comm, exp_mul, exp_log two_pos,
    rpow_two]
  norm_num

/-- At the endpoint `p = 0`, `klBin 1 0` takes the junk value `0` (from `Real.log 0 = 0`), not the
true relative entropy `+∞`, so the bound at `q = 1` is the trivially true `1`. -/
example : klBin 1 0 = 0 := by simp

/-! ### Two fair coins against the multiplicative tails -/

/-- The exact upper-tail bound at `m = 1` and `δ = 1` is `exp (-klFun 2) = e/4`. -/
theorem exp_neg_klFun_two : exp (-(1 * klFun (1 + 1))) = exp 1 / 4 := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num, klFun_apply,
    show -(1 * (2 * log 2 + 1 - 2)) = 1 - 2 * log 2 by ring, exp_sub, mul_comm, exp_mul,
    exp_log two_pos, rpow_two]
  norm_num

/-- **Two fair coins, upper tail.** With `m = 1` and `δ = 1`, both coins succeed with probability
`1/4`, strictly below the bound `exp (-klFun 2) = e/4` of
`TauCeti.Probability.HasPoissonUpperMGF.measureReal_ge_le_exp_neg_mul_klFun`. -/
theorem coins_two_half_real_sum_ge_two_lt :
    (coins 2 half).real {ω | (1 + 1) * 1 ≤ ∑ i, (ω i : ℝ)} < exp (-(1 * klFun (1 + 1))) := by
  rw [exp_neg_klFun_two, show ((1 : ℝ) + 1) * 1 = 2 by norm_num, coins_two_half_real_sum_ge_two]
  linarith [exp_one_gt_d9]

/-- The upper-tail bound, applied to two fair coins with `m = 1` and `δ = 1`. -/
example :
    (coins 2 half).real {ω | (1 + 1) * 1 ≤ ∑ i, (ω i : ℝ)} ≤ exp (-(1 * klFun (1 + 1))) := by
  simpa [coe_half] using
    (hasPoissonUpperMGF_sum_coins 2 half).measureReal_ge_le_exp_neg_mul_klFun zero_le_one

/-- **Two fair coins, lower tail.** With `m = 1` and `δ = 1`, both coins fail with probability
`1/4`, strictly below the bound `exp (-klFun 0) = e^(-1)` of
`TauCeti.Probability.HasPoissonLowerMGF.measureReal_le_le_exp_neg_mul_klFun`, since `e < 4`. -/
theorem coins_two_half_real_sum_le_zero_lt :
    (coins 2 half).real {ω | ∑ i, (ω i : ℝ) ≤ (1 - 1) * 1} < exp (-(1 * klFun (1 - 1))) := by
  rw [sub_self, zero_mul, coins_real_sum_le_zero, klFun_zero, one_mul, exp_neg,
    lt_inv_comm₀ (by norm_num [coe_half]) (exp_pos 1)]
  norm_num [coe_half]
  linarith [exp_one_lt_d9]

/-- The lower-tail bound, applied to two fair coins with `m = 1` and `δ = 1`. -/
example :
    (coins 2 half).real {ω | ∑ i, (ω i : ℝ) ≤ (1 - 1) * 1} ≤ exp (-(1 * klFun (1 - 1))) := by
  simpa [coe_half] using
    (hasPoissonLowerMGF_sum_coins 2 half).measureReal_le_le_exp_neg_mul_klFun zero_le_one le_rfl

/-- **Two fair coins, quadratic lower tail.** With `m = 1` and `δ = 1/2`, the sum is at most
`1/2` with probability `1/4`, strictly below the bound `e^(-1/8)` of
`TauCeti.Probability.HasPoissonLowerMGF.measureReal_le_le_exp_neg_sq_mul_div_two`. -/
theorem coins_two_half_real_sum_le_half_lt :
    (coins 2 half).real {ω | ∑ i, (ω i : ℝ) ≤ (1 - 1 / 2) * 1} <
      exp (-((1 / 2) ^ 2 * 1 / 2)) := by
  -- `e^(1/8) < 4`, as `e^(1/8) ≤ e < 4`.
  rw [coins_two_half_real_sum_le_half, exp_neg, lt_inv_comm₀ (by norm_num) (exp_pos _)]
  have := exp_le_exp.2 (show (1 / 2 : ℝ) ^ 2 * 1 / 2 ≤ 1 by norm_num)
  linarith [exp_one_lt_d9]

/-- At `δ = 0` the three upper-tail bounds are all `1`. -/
example (m : ℝ) :
    exp (-(m * klFun (1 + 0))) = 1 ∧ exp (-((0 : ℝ) ^ 2 * m / (2 + 0))) = 1 ∧
      exp (-((0 : ℝ) ^ 2 * m / 3)) = 1 := by
  simp [klFun_one]

/-! ### The constant `1/2` -/

/-- **The constant `1/2`.** The bound of `ProbabilityTheory.iIndepFun.mgf_sum_le_prod_of_mem_Icc`
for the single constant variable `1/2` is the arithmetic–geometric mean inequality
`e^(t/2) ≤ (1 + e^t)/2` for `1` and `e^t`. -/
example (t : ℝ) : exp (t / 2) ≤ (1 + exp t) / 2 := by
  have h := (((iIndepFun.of_subsingleton (μ := Measure.dirac ())
    (f := fun (_ : Unit) (_ : Unit) ↦ (1 / 2 : ℝ))).mgf_sum_le_prod_of_mem_Icc (s := univ)
    (fun _ _ ↦ aemeasurable_const) fun _ _ ↦ .of_forall fun _ ↦ by norm_num).1 t).2
  simp only [univ_unique, sum_singleton, prod_singleton, integral_const, smul_eq_mul,
    probReal_univ, one_mul, mgf_const] at h
  rw [show t / 2 = t * (1 / 2) by ring]
  linarith

/-! ### The Panconesi–Srinivasan condition -/

/-- **Independent variables satisfy the Panconesi–Srinivasan condition** with `q i = E X i`, since
the mean of a product of independent variables over a finite set of indices is the product of the
means. So `TauCeti.Probability.mgf_sum_le_prod_of_cylinder` recovers, for independent
`[0, 1]`-valued variables and `t ≥ 0`, the bound of
`ProbabilityTheory.iIndepFun.mgf_sum_le_prod_of_mem_Icc`. -/
example {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    (∀ T ⊆ s, ∫ ω, ∏ i ∈ T, X i ω ∂μ ≤ ∏ i ∈ T, ∫ ω, X i ω ∂μ) ∧
      ∀ t : ℝ, 0 ≤ t →
        mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤ ∏ i ∈ s, (1 + (∫ ω, X i ω ∂μ) * (exp t - 1)) := by
  have := h_indep.isProbabilityMeasure
  have hcyl (T : Finset ι) (hT : T ⊆ s) :
      ∫ ω, ∏ i ∈ T, X i ω ∂μ ≤ ∏ i ∈ T, ∫ ω, X i ω ∂μ := by
    have hT' : iIndepFun (fun i : T ↦ X i) μ := iIndepFun.precomp Subtype.val_injective h_indep
    rw [← prod_coe_sort T]
    simp_rw [← prod_coe_sort T (fun i ↦ X i _)]
    exact (hT'.integral_fun_prod_eq_prod_integral fun i ↦
      (hX i (hT i.property)).aestronglyMeasurable).le
  exact ⟨hcyl, fun t ht ↦ ((mgf_sum_le_prod_of_cylinder hX h01 hcyl).1 t ht).2⟩

/-- **A repeated coin breaks the Panconesi–Srinivasan condition.** For `X₁ = X₂` one fair coin,
`E X₁ X₂ = 1/2 > 1/4`, so the condition fails with `q₁ = q₂ = 1/2`. -/
theorem not_forall_integral_prod_le_bernoulliMeasure_half :
    ¬ ∀ T ⊆ (univ : Finset (Fin 2)),
      ∫ k, ∏ _i ∈ T, (k : ℝ) ∂Ber((1 : ℕ), 0, half) ≤ ∏ _i ∈ T, (1 / 2 : ℝ) := by
  intro h
  have h2 := h univ subset_rfl
  simp only [prod_const, card_univ, Fintype.card_fin, integral_bernoulliMeasure] at h2
  norm_num [coe_half] at h2

/-- **A repeated coin breaks the relative-entropy bound.** For `X₁ = X₂` one fair coin,
`P(X₁ + X₂ ≥ 2) = 1/2 > 1/4 = exp (-2 klBin 1 (1/2))`: the conclusion of
`TauCeti.Probability.measureReal_sum_ge_le_exp_klBin_of_cylinder` with `r i = p = 1/2` and `q = 1`
fails, as does the cylinder condition it assumes
(`TauCeti.Examples.PoissonChernoff.not_forall_integral_prod_le_bernoulliMeasure_half`). -/
theorem exp_neg_klBin_lt_bernoulliMeasure_half_real :
    exp (-(#(univ : Finset (Fin 2)) * klBin 1 (1 / 2))) <
      Ber((1 : ℕ), 0, half).real
        {k | 1 * (#(univ : Finset (Fin 2)) : ℝ) ≤ ∑ _i : Fin 2, (k : ℝ)} := by
  have hset : {k : ℕ | 1 * (#(univ : Finset (Fin 2)) : ℝ) ≤ ∑ _i : Fin 2, (k : ℝ)} =
      {k | 1 ≤ k} := by
    ext k
    simp only [Set.mem_ofPred_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    constructor <;> intro hk
    · exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  rw [hset, bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simp) (by simp),
    card_univ, Fintype.card_fin, Nat.cast_ofNat, exp_neg_two_mul_klBin_one_one_div_two, coe_half]
  norm_num

/-! ### The Poisson law -/

/-- Under the Poisson law of mean `1`, `P(S ≥ 6) = 1 - (163/60) e^(-1)`. -/
theorem map_cast_poissonMeasure_one_real_ge_six :
    Po(ℝ, 1).real {x | 6 ≤ x} = 1 - 163 / 60 * exp (-1) := by
  have hset : (Nat.cast : ℕ → ℝ) ⁻¹' {x | 6 ≤ x} = {k : ℕ | 4 + 1 < k} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact_mod_cast (by omega : 6 ≤ k ↔ 4 + 1 < k)
  rw [map_measureReal_apply measurable_from_nat (s := {x : ℝ | 6 ≤ x}) measurableSet_Ici, hset,
    poissonMeasure_real_tail_succ, poissonMeasure_real_tail_succ 1 3,
    poissonMeasure_real_tail_succ 1 2, poissonMeasure_real_tail_succ 1 1,
    poissonMeasure_real_tail_succ 1 0, poissonMeasure_real_tail_zero]
  norm_num [Nat.factorial]
  ring

/-- **The Poisson law of mean `1` and the far upper tail.** `P(S ≥ 6) = 1 - (163/60) e^(-1)` is
strictly below the bound `2^(-6) = 1/64` of
`TauCeti.Probability.HasPoissonUpperMGF.measureReal_ge_le_two_rpow_neg` at `R = 6 m` with
`m = 1`, as `e^(-1) > 0.3678`. -/
theorem map_cast_poissonMeasure_one_real_ge_six_lt :
    Po(ℝ, 1).real {x | 6 ≤ x} < (2 : ℝ) ^ (-6 : ℝ) := by
  rw [map_cast_poissonMeasure_one_real_ge_six,
    show (2 : ℝ) ^ (-6 : ℝ) = 1 / 64 by rw [rpow_neg (by norm_num)]; norm_num]
  linarith [exp_neg_one_gt_d9]

/-- The far upper-tail bound, applied to the Poisson law of mean `1` at `R = 6`. -/
example : Po(ℝ, 1).real {x | 6 ≤ x} ≤ (2 : ℝ) ^ (-6 : ℝ) :=
  (hasPoissonUpperMGF_id_map_cast_poissonMeasure 1).measureReal_ge_le_two_rpow_neg (by norm_num)

/-! ### The lower predicate forces nonnegativity -/

/-- **The constant `-1`** has the lower Poisson moment bound for no parameter, under any nonzero
measure: `E e^(-t)` grows like `e^(-t)` as `t → -∞`, while `exp (m (e^t - 1))` tends to
`e^(-m)`. -/
theorem not_hasPoissonLowerMGF_neg_one {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [NeZero μ] (m : ℝ) : ¬ HasPoissonLowerMGF (fun _ : Ω ↦ (-1 : ℝ)) m μ := by
  intro h
  have := h.isFiniteMeasure
  have h0 := h.measureReal_le_eq_zero (c := -1 / 2) (by norm_num)
  rw [show {_ω : Ω | (-1 : ℝ) ≤ -1 / 2} = Set.univ by ext; norm_num,
    measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h0
  exact NeZero.ne μ h0

/-! ### Binomial counts and summands with small means -/

/-- **A binomial upper tail.** Under `Bin(ℝ, n, p)`, `P(S ≥ 2 n p) ≤ exp (-n p / 3)`: the
multiplicative bound at `δ = 1`. -/
theorem map_cast_binomial_real_ge_two_mul_le (n : ℕ) (p : I) :
    Bin(ℝ, n, p).real {x | 2 * ((n : ℝ) * p) ≤ x} ≤ exp (-((n : ℝ) * p / 3)) := by
  have h := (hasPoissonUpperMGF_id_map_cast_binomial n p).measureReal_ge_le_exp_neg_sq_mul_div_three
    (δ := 1) zero_le_one le_rfl
  norm_num at h
  exact h

/-- The relative entropy `klBin (3/4) (1/2) = (3/4) log (3/2) + (1/4) log (1/2)` is
`log (27/16) / 4`. -/
theorem klBin_three_div_four_one_div_two : klBin (3 / 4) (1 / 2) = log (27 / 16) / 4 := by
  rw [klBin_def, show (27 / 16 : ℝ) = (3 / 2) ^ 3 * (1 / 2) by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow,
    show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num,
    show (1 - 3 / 4 : ℝ) / (1 - 1 / 2) = 1 / 2 by norm_num]
  ring

/-- **Summands with means at most `1/2`.** For independent variables `X i`, `i ∈ s`, with values
in `[0, 1]` and means summing to at most `#s / 2`, `P(S ≥ 3 #s / 4) ≤ (16/27)^(#s / 4)`. -/
example {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ #s * (1 / 2)) :
    μ.real {ω | 3 / 4 * #s ≤ ∑ i ∈ s, X i ω} ≤ (16 / 27 : ℝ) ^ ((#s : ℝ) / 4) := by
  refine (h_indep.measureReal_sum_ge_le_exp_klBin hX h01 (by norm_num) (by norm_num)
    hmean).trans_eq ?_
  rw [klBin_three_div_four_one_div_two, rpow_def_of_pos (by norm_num),
    show (16 / 27 : ℝ) = (27 / 16)⁻¹ by norm_num, log_inv]
  ring_nf

end TauCeti.Examples.PoissonChernoff
