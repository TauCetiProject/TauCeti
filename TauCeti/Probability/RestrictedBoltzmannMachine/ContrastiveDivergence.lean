/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.RestrictedBoltzmannMachine.BlockGibbs
public import TauCeti.Probability.RestrictedBoltzmannMachine.Likelihood

import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.Dobrushin

/-!
# Restricted Boltzmann machines: geometric ergodicity and contrastive divergence

The input `visibleField θ h j = b j + ∑ i, W i j * h i` of visible unit `j` is bounded in absolute
value by `A j = visibleFieldBound θ j = |b j| + ∑ i, |W i j|` for every hidden configuration `h`,
because the hidden bits lie in `{0, 1}`. As the logistic function is increasing, every visible
conditional probability `∏ j, sigmoid (±visibleField θ h j)` is at least
`η = ∏ j, sigmoid (-A j)`, and so is every transition probability of the visible chain, which
averages them over the hidden layer. On the `2 ^ m` visible configurations, the column-minimum
bound on the Dobrushin coefficient then gives
`dobrushinCoeff (visibleChain θ) ≤ 1 - 2 ^ m * η = 1 - minorizationConst θ`, where
`minorizationConst θ = ∏ j, 2 * sigmoid (-A j) ∈ (0, 1]`. Since the visible chain leaves the
visible law invariant, `k` steps of it contract the total variation distance to the visible law by
the factor `(1 - minorizationConst θ) ^ k`.

The `k`-step contrastive divergence approximation `cdGradient θ k q` of the gradient of the
average log-likelihood under a data law `q` replaces the model mean of the conditional statistic
`condStat θ` by its mean after `k` steps of the visible chain started from `q`. Its error is the
difference of the means of `condStat θ` under the law after `k` steps and under the visible law.
Each coordinate of `condStat θ` takes values in `[0, 1]`, so total variation bounds that difference,
and the contraction above bounds each coordinate of the error by
`(1 - minorizationConst θ) ^ k * (tvDist q (visibleLaw θ) / 2)`. In particular the bias tends to
zero as `k → ∞`.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.visibleFieldBound`: the bound `|b j| + ∑ i, |W i j|` on the
  input of visible unit `j`.
* `TauCeti.RestrictedBoltzmannMachine.minorizationConst`: the constant
  `∏ j, 2 * sigmoid (-visibleFieldBound θ j)`.
* `TauCeti.RestrictedBoltzmannMachine.cdGradient`: the expected `k`-step contrastive divergence
  approximation of the gradient of the average log-likelihood.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.minorizationConst_pos`,
  `TauCeti.RestrictedBoltzmannMachine.minorizationConst_le_one`: the constant lies in `(0, 1]`.
* `TauCeti.RestrictedBoltzmannMachine.prod_sigmoid_le_visibleChain_real_singleton`: every
  transition probability of the visible chain is at least `∏ j, sigmoid (-visibleFieldBound θ j)`.
* `TauCeti.RestrictedBoltzmannMachine.dobrushinCoeff_visibleChain_le`: the Dobrushin coefficient
  of the visible chain is at most `1 - minorizationConst θ`.
* `TauCeti.RestrictedBoltzmannMachine.tvDist_bind_visibleChain_pow_le`: **geometric ergodicity**,
  `k` steps of the visible chain contract the total variation distance to the visible law by
  `(1 - minorizationConst θ) ^ k`.
* `TauCeti.RestrictedBoltzmannMachine.sub_cdGradient_eq_integral_gradient`: the bias of
  contrastive divergence is the mean, over the law after `k` steps, of the gradient of the log
  mass of a visible configuration (Bengio–Delalleau).
* `TauCeti.RestrictedBoltzmannMachine.abs_sub_cdGradient_le`: **the bias of contrastive
  divergence**, every coordinate of the difference between the gradient of the average
  log-likelihood and its `k`-step contrastive divergence approximation is at most
  `(1 - minorizationConst θ) ^ k * (tvDist q (visibleLaw θ) / 2)`.
* `TauCeti.RestrictedBoltzmannMachine.tendsto_cdGradient`: the approximation converges to the
  gradient as `k → ∞`.
* `TauCeti.RestrictedBoltzmannMachine.bind_visibleChain_pow_of_forall_weight_eq_zero`,
  `TauCeti.RestrictedBoltzmannMachine.cdGradient_of_forall_weight_eq_zero`: with all weights zero
  one step of the visible chain reaches the visible law, and contrastive divergence is exact for
  every positive number of steps.

## References

* A. Fischer and C. Igel, *Training restricted Boltzmann machines: an introduction*, Pattern
  Recognition **47** (2014), 25–39, eq. (17) (a bound of the same shape for the single-site
  sampler, quoted without proof), eq. (32) and Algorithm 1 (contrastive divergence), Theorem 1,
  eq. (33) (the pointwise Bengio–Delalleau form, quoted without proof), and Theorem 2, eq. (34)
  (a bias bound of the same shape with another constant, quoted without proof). The constant
  and the proofs here are self-contained.
* Y. Bengio and O. Delalleau, *Justifying and generalizing contrastive divergence*, Neural
  Computation **21** (2009), 1601–1621.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### A floor for the visible conditionals -/

omit [Fintype ι] in
/-- The bound `|b j| + ∑ i, |W i j|` on the absolute value of the input of visible unit `j`
(`abs_visibleField_le`). -/
def visibleFieldBound (θ : Params ι κ) (j : ι) : ℝ :=
  |θ (Sum.inr (Sum.inl j))| + ∑ i, |θ (Sum.inl (i, j))|

omit [Fintype ι] in
theorem visibleFieldBound_def (θ : Params ι κ) (j : ι) :
    visibleFieldBound θ j = |θ (Sum.inr (Sum.inl j))| + ∑ i, |θ (Sum.inl (i, j))| :=
  (rfl)

omit [Fintype ι] in
/-- The bound on the input of a visible unit is nonnegative. -/
theorem visibleFieldBound_nonneg (θ : Params ι κ) (j : ι) : 0 ≤ visibleFieldBound θ j :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

omit [Fintype ι] in
/-- The input of visible unit `j` is bounded in absolute value by `visibleFieldBound θ j`,
whatever the hidden configuration, because the hidden bits lie in `{0, 1}`. -/
theorem abs_visibleField_le (θ : Params ι κ) (h : κ → Bool) (j : ι) :
    |visibleField θ h j| ≤ visibleFieldBound θ j := by
  rw [visibleField_def, visibleFieldBound_def]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (bit_nonneg h i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (bit_le_one h i)

/-- Every visible conditional probability is at least `∏ j, sigmoid (-visibleFieldBound θ j)`. -/
theorem prod_sigmoid_le_visibleKernel_real_singleton (θ : Params ι κ) (h : κ → Bool)
    (v : ι → Bool) :
    ∏ j, sigmoid (-visibleFieldBound θ j) ≤ (visibleKernel θ h).real {v} := by
  rw [visibleKernel_real_singleton]
  refine Finset.prod_le_prod₀ (fun j _ ↦ (sigmoid_pos _).le) fun j _ ↦ sigmoid_le ?_
  have hj := abs_le.1 (abs_visibleField_le θ h j)
  split_ifs <;> linarith [hj.1, hj.2]

/-- Every transition probability of the visible chain is at least
`∏ j, sigmoid (-visibleFieldBound θ j)`: it averages visible conditional probabilities over the
hidden layer. -/
theorem prod_sigmoid_le_visibleChain_real_singleton (θ : Params ι κ) (v v' : ι → Bool) :
    ∏ j, sigmoid (-visibleFieldBound θ j) ≤ (visibleChain θ v).real {v'} := by
  set η := ∏ j, sigmoid (-visibleFieldBound θ j)
  have hfloor (h : κ → Bool) : ENNReal.ofReal η ≤ visibleKernel θ h {v'} := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (prod_sigmoid_le_visibleKernel_real_singleton θ h v')
  have hlower : ENNReal.ofReal η ≤ visibleChain θ v {v'} := by
    rw [visibleChain_def, Kernel.comp_apply' _ _ _ (measurableSet_singleton v')]
    calc ENNReal.ofReal η = ∫⁻ _, ENNReal.ofReal η ∂hiddenKernel θ v := by simp
      _ ≤ ∫⁻ h, visibleKernel θ h {v'} ∂hiddenKernel θ v := lintegral_mono hfloor
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hlower

/-! ### The minorization constant -/

/-- The minorization constant `∏ j, 2 * sigmoid (-visibleFieldBound θ j)` of the visible chain,
where `visibleFieldBound θ j = |b j| + ∑ i, |W i j|` bounds the input of visible unit `j`. It lies
in `(0, 1]`, and `k` steps of the visible chain contract the total variation distance to the
visible law by `(1 - minorizationConst θ) ^ k` (`tvDist_bind_visibleChain_pow_le`). -/
def minorizationConst (θ : Params ι κ) : ℝ :=
  ∏ j, 2 * sigmoid (-visibleFieldBound θ j)

theorem minorizationConst_def (θ : Params ι κ) :
    minorizationConst θ = ∏ j, 2 * sigmoid (-visibleFieldBound θ j) :=
  (rfl)

/-- The minorization constant is positive. -/
theorem minorizationConst_pos (θ : Params ι κ) : 0 < minorizationConst θ :=
  Finset.prod_pos fun _ _ ↦ mul_pos two_pos (sigmoid_pos _)

/-- The minorization constant is at most one: each factor `2 * sigmoid (-visibleFieldBound θ j)`
is at most `2 * sigmoid 0 = 1`, as `visibleFieldBound θ j ≥ 0`. -/
theorem minorizationConst_le_one (θ : Params ι κ) : minorizationConst θ ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ ↦ (mul_pos two_pos (sigmoid_pos _)).le) fun j _ ↦ ?_
  have h := sigmoid_le (neg_nonpos.2 (visibleFieldBound_nonneg θ j))
  rw [sigmoid_zero] at h
  linarith

/-- At the zero parameter the minorization constant is one. -/
@[simp]
theorem minorizationConst_zero : minorizationConst (0 : Params ι κ) = 1 := by
  simp [minorizationConst_def, visibleFieldBound_def, sigmoid_zero]

/-- The minorization constant is `2 ^ m` times the floor `∏ j, sigmoid (-visibleFieldBound θ j)` of
the transition probabilities of the visible chain, `m` being the number of visible units. -/
theorem minorizationConst_eq_two_pow_mul_prod (θ : Params ι κ) :
    minorizationConst θ = 2 ^ Fintype.card ι * ∏ j, sigmoid (-visibleFieldBound θ j) := by
  rw [minorizationConst_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-! ### Geometric ergodicity of the visible chain -/

/-- The Dobrushin coefficient of the visible chain is at most `1 - minorizationConst θ`. -/
theorem dobrushinCoeff_visibleChain_le (θ : Params ι κ) :
    (visibleChain θ).dobrushinCoeff ≤ 1 - minorizationConst θ := by
  classical
  refine ((visibleChain θ).dobrushinCoeff_le_one_sub_sum_iInf fun _ ↦ prob_le_one).trans ?_
  refine sub_le_sub_left ?_ _
  have hcard : (2 : ℝ) ^ Fintype.card ι = (Finset.univ : Finset (ι → Bool)).card := by
    simp
  rw [minorizationConst_eq_two_pow_mul_prod, hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v' _ ↦
    le_ciInf fun v ↦ prod_sigmoid_le_visibleChain_real_singleton θ v v'

/-- **Geometric ergodicity of the visible chain.** For every initial law `μ` of the visible
configuration and every `k`, the law after `k` steps of the visible chain is at total variation
distance at most `(1 - minorizationConst θ) ^ k` times the initial distance from the visible
law. -/
theorem tvDist_bind_visibleChain_pow_le (θ : Params ι κ) (μ : Measure (ι → Bool))
    [IsProbabilityMeasure μ] (k : ℕ) :
    tvDist (μ.bind ⇑(visibleChain θ ^ k)) (visibleLaw θ) / 2 ≤
      (1 - minorizationConst θ) ^ k * (tvDist μ (visibleLaw θ) / 2) :=
  ((isReversible_visibleChain θ).invariant.tvDist_pow_comp_le_dobrushinCoeff_pow μ k).trans <|
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ Kernel.tvBetweenStarts_nonneg (dobrushinCoeff_visibleChain_le θ) k)
      (div_nonneg tvDist_nonneg zero_le_two)

/-- With all weights zero, one step of the visible chain reaches the visible law from every
initial law, and so does every positive number of steps. -/
theorem bind_visibleChain_pow_of_forall_weight_eq_zero {θ : Params ι κ}
    (hθ : ∀ i j, θ (Sum.inl (i, j)) = 0) (μ : Measure (ι → Bool)) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : k ≠ 0) :
    μ.bind ⇑(visibleChain θ ^ k) = visibleLaw θ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ', Kernel.mul_def, visibleChain_eq_const_of_forall_weight_eq_zero hθ,
    Kernel.const_comp', Measure.const_comp, measure_univ, one_smul]

/-! ### The bias of contrastive divergence -/

/-- Every coordinate of the conditional statistic lies in `[0, 1]`. -/
theorem condStat_mem_Icc (θ : Params ι κ) (v : ι → Bool) (a : (κ × ι) ⊕ ι ⊕ κ) :
    condStat θ v a ∈ Set.Icc (0 : ℝ) 1 := by
  rcases a with ⟨i, j⟩ | j | i
  · rw [condStat_inl]
    exact ⟨mul_nonneg (sigmoid_nonneg _) (bit_nonneg v j),
      (mul_le_mul (sigmoid_le_one _) (bit_le_one v j) (bit_nonneg v j) zero_le_one).trans_eq
        (one_mul 1)⟩
  · rw [condStat_inr_inl]
    exact ⟨bit_nonneg v j, bit_le_one v j⟩
  · rw [condStat_inr_inr]
    exact ⟨sigmoid_nonneg _, sigmoid_le_one _⟩

/-- The expected `k`-step contrastive divergence approximation of the gradient of the average
log-likelihood under a data law `q`: the data mean of the conditional statistic minus its mean
after `k` steps of the visible chain started from `q`. The exact gradient
(`hasFDerivAt_integral_log_visibleLaw`) has the model mean `∫ v, condStat θ v ∂visibleLaw θ` in
place of the second term. -/
def cdGradient (θ : Params ι κ) (k : ℕ) (q : Measure (ι → Bool)) : Params ι κ :=
  (∫ v, condStat θ v ∂q) - ∫ v, condStat θ v ∂q.bind ⇑(visibleChain θ ^ k)

theorem cdGradient_def (θ : Params ι κ) (k : ℕ) (q : Measure (ι → Bool)) :
    cdGradient θ k q =
      (∫ v, condStat θ v ∂q) - ∫ v, condStat θ v ∂q.bind ⇑(visibleChain θ ^ k) :=
  (rfl)

/-- With no step of the visible chain the approximation vanishes. -/
@[simp]
theorem cdGradient_zero (θ : Params ι κ) (q : Measure (ι → Bool)) : cdGradient θ 0 q = 0 := by
  simp [cdGradient_def, Kernel.one_def]

/-- The difference between the gradient `∫ condStat θ dq - ∫ condStat θ d(visibleLaw θ)` of the
average log-likelihood and its `k`-step contrastive divergence approximation is the mean of the
conditional statistic after `k` steps of the visible chain minus its mean under the visible law. -/
theorem sub_cdGradient_eq (θ : Params ι κ) (k : ℕ) (q : Measure (ι → Bool)) :
    (∫ v, condStat θ v ∂q) - (∫ v, condStat θ v ∂visibleLaw θ) - cdGradient θ k q =
      (∫ v, condStat θ v ∂q.bind ⇑(visibleChain θ ^ k)) - ∫ v, condStat θ v ∂visibleLaw θ := by
  rw [cdGradient_def]
  abel

/-- **The bias of contrastive divergence as an expected gradient** (Bengio–Delalleau). For a data
law `q`, the difference between the gradient of the average log-likelihood and its `k`-step
contrastive divergence approximation is the mean, over the law after `k` steps of the visible
chain started from `q`, of the gradient at `θ` of the log mass `η ↦ log p_η(v)`. -/
theorem sub_cdGradient_eq_integral_gradient (θ : Params ι κ) (k : ℕ) (q : Measure (ι → Bool))
    [IsProbabilityMeasure q] :
    (∫ v, condStat θ v ∂q) - (∫ v, condStat θ v ∂visibleLaw θ) - cdGradient θ k q =
      ∫ v, gradient (fun η ↦ log ((visibleLaw η).real {v})) θ ∂q.bind ⇑(visibleChain θ ^ k) := by
  have hgrad (v : ι → Bool) : gradient (fun η ↦ log ((visibleLaw η).real {v})) θ =
      condStat θ v - ∫ w, condStat θ w ∂visibleLaw θ :=
    (hasGradientAt_iff_hasFDerivAt.2 <| by
      convert hasFDerivAt_log_visibleLaw_real_singleton θ v using 1
      ext y
      simp [InnerProductSpace.toDual_apply_apply]).gradient
  simp_rw [hgrad]
  rw [sub_cdGradient_eq, integral_sub .of_finite (integrable_const _), integral_const,
    probReal_univ, one_smul]

/-- **The bias of contrastive divergence.** For a data law `q`, every coordinate of the
difference between the gradient `∫ condStat θ dq - ∫ condStat θ d(visibleLaw θ)` of the average
log-likelihood and its `k`-step contrastive divergence approximation is at most
`(1 - minorizationConst θ) ^ k * (tvDist q (visibleLaw θ) / 2)`. -/
theorem abs_sub_cdGradient_le (θ : Params ι κ) (k : ℕ) (q : Measure (ι → Bool))
    [IsProbabilityMeasure q] (a : (κ × ι) ⊕ ι ⊕ κ) :
    |((∫ v, condStat θ v ∂q) - (∫ v, condStat θ v ∂visibleLaw θ) - cdGradient θ k q) a| ≤
      (1 - minorizationConst θ) ^ k * (tvDist q (visibleLaw θ) / 2) := by
  rw [sub_cdGradient_eq, PiLp.sub_apply, eval_integral_piLp (fun _ ↦ .of_finite),
    eval_integral_piLp (fun _ ↦ .of_finite)]
  have hmass : q.bind ⇑(visibleChain θ ^ k) Set.univ = visibleLaw θ Set.univ := by
    simp
  have hbound := abs_integral_sub_integral_le_mul_tvDist_div_two hmass
    (g := fun v ↦ condStat θ v a) (a := 0) (b := 1)
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
    (ae_of_all _ fun v ↦ condStat_mem_Icc θ v a) (ae_of_all _ fun v ↦ condStat_mem_Icc θ v a)
  rw [sub_zero, one_mul] at hbound
  exact hbound.trans (tvDist_bind_visibleChain_pow_le θ q k)

/-- With all weights zero contrastive divergence is exact: for every positive number of steps the
approximation is the gradient `∫ condStat θ dq - ∫ condStat θ d(visibleLaw θ)` of the average
log-likelihood. -/
theorem cdGradient_of_forall_weight_eq_zero {θ : Params ι κ}
    (hθ : ∀ i j, θ (Sum.inl (i, j)) = 0) (q : Measure (ι → Bool)) [IsProbabilityMeasure q]
    {k : ℕ} (hk : k ≠ 0) :
    cdGradient θ k q = (∫ v, condStat θ v ∂q) - ∫ v, condStat θ v ∂visibleLaw θ := by
  rw [cdGradient_def, bind_visibleChain_pow_of_forall_weight_eq_zero hθ q hk]

/-- **Contrastive divergence is asymptotically unbiased.** For a data law `q`, the `k`-step
contrastive divergence approximation converges, as `k → ∞`, to the gradient
`∫ condStat θ dq - ∫ condStat θ d(visibleLaw θ)` of the average log-likelihood. -/
theorem tendsto_cdGradient (θ : Params ι κ) (q : Measure (ι → Bool)) [IsProbabilityMeasure q] :
    Tendsto (fun k ↦ cdGradient θ k q) atTop
      (𝓝 ((∫ v, condStat θ v ∂q) - ∫ v, condStat θ v ∂visibleLaw θ)) := by
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 (minorizationConst_le_one θ))
    (sub_lt_self 1 (minorizationConst_pos θ))
  have hlim := hr.mul_const (tvDist q (visibleLaw θ) / 2)
  rw [zero_mul] at hlim
  -- The topology of `Params ι κ` is the product topology, so it suffices to show that every
  -- coordinate converges, which `abs_sub_cdGradient_le` does.
  have hcoord : Tendsto (fun k ↦ WithLp.ofLp (cdGradient θ k q)) atTop
      (𝓝 (WithLp.ofLp ((∫ v, condStat θ v ∂q) - ∫ v, condStat θ v ∂visibleLaw θ))) := by
    refine tendsto_pi_nhds.2 fun a ↦ tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_sub_comm, ← PiLp.sub_apply]
    exact abs_sub_cdGradient_le θ k q a
  simpa only [Function.comp_def, WithLp.toLp_ofLp] using
    ((PiLp.continuous_toLp 2 _).tendsto _).comp hcoord

end TauCeti.RestrictedBoltzmannMachine
