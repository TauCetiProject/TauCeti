/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RestrictedBoltzmannMachine.AddHidden
public import TauCeti.Probability.RestrictedBoltzmannMachine.ContrastiveDivergence

import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.RestrictedBoltzmannMachine.Approximation

/-!
# Restricted Boltzmann machines: examples

The laws, the gradient, the visible chain and contrastive divergence of the smallest
nontrivial restricted Boltzmann machine, computed exactly, and three examples of machines with a
single visible unit and no hidden unit for the theorems on representational power. They test the
conventions of the general theory: the `{0, 1}` values of the units, the sign of the energy, the
order in which the alternating update resamples the layers, and the normalisation of total
variation.

The *standard example* `standardExample` has one visible and one hidden unit joined by the weight
`log 3`, and zero biases. The Boltzmann weights `exp (-E(v, h))` of
`(v, h) = (0, 0), (0, 1), (1, 0), (1, 1)` are `1, 1, 1, 3`, so the partition function is `6`.

* Laws: the joint law is `(1, 1, 1, 3) / 6`, the visible and hidden laws are `(1/3, 2/3)`, and the
  unnormalised visible masses `exp (-freeEnergy θ v)` are `2` and `4`.
* Conditionals: the hidden unit is on with probability `sigmoid (log 3) = 3/4` given `v = 1` and
  `1/2` given `v = 0`, and symmetrically for the visible unit. A positive weight favours
  agreement.
* Gradient: the gradient at the standard example of the log mass of `v = 1` is `1/4` in the
  weight, `1/3` in the visible bias and `1/12` in the hidden bias.
* Visible chain: its transition matrix is `((3/8, 5/8), (5/16, 11/16))` and its Dobrushin
  coefficient is `1/16`, while its minorization constant is `1/2`. On two points the chain is
  affine: after `k` steps the mass of `v = 1` differs from its visible mass `2/3` by exactly
  `(1/16) ^ k` times the initial difference, so the total variation distance to the visible law
  decays exactly like `(1/16) ^ k`, against the bound `(1/2) ^ k` of geometric ergodicity.
* Contrastive divergence: from the point mass at `v = 1`, the `k`-step approximation is
  `1 - (1/16) ^ k` times the gradient, so its bias is `(1/16) ^ k` times the gradient; with no step
  the bias in the visible bias equals the bound `1/3`, so the bias bound cannot be lowered at
  `k = 0`.

With one visible unit and no hidden unit the visible law is the Bernoulli law with parameter
`sigmoid b`, `b` the visible bias. The standard example's visible law is the one with
`b = log 2`; the relative entropy from the point mass at `v = 1` is `-log (sigmoid b)`, which
tends to `0` as `b → ∞`, so no hidden unit is needed to approximate that law; and adding a hidden
unit with weight `log 2` to the machine with `b = 0` brings the visible law `(1/2, 1/2)` to
`(2/5, 3/5)`, strictly closer to the law `(1/4, 3/4)` in relative entropy.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.standardExample`: the standard example.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.jointLaw_standardExample_real_singleton`,
  `TauCeti.RestrictedBoltzmannMachine.visibleLaw_standardExample_real_singleton`: the laws of the
  standard example.
* `TauCeti.RestrictedBoltzmannMachine.hasFDerivAt_log_visibleLaw_standardExample`: the gradient
  of the log mass of `v = 1`.
* `TauCeti.RestrictedBoltzmannMachine.visibleChain_standardExample_real_singleton`,
  `TauCeti.RestrictedBoltzmannMachine.dobrushinCoeff_visibleChain_standardExample`: the visible
  chain and its Dobrushin coefficient.
* `TauCeti.RestrictedBoltzmannMachine.tvDist_bind_visibleChain_pow_standardExample`: the exact
  rate `(1/16) ^ k` of convergence of the visible chain.
* `TauCeti.RestrictedBoltzmannMachine.cdGradient_standardExample`,
  `TauCeti.RestrictedBoltzmannMachine.sub_cdGradient_standardExample`: contrastive divergence and
  its exact bias.
* `TauCeti.RestrictedBoltzmannMachine.abs_sub_cdGradient_standardExample_zero`: the bias bound of
  contrastive divergence is attained with no step.
* `TauCeti.RestrictedBoltzmannMachine.tendsto_klDiv_dirac_visibleLaw_single`: on one unit, the
  point mass at `v = 1` is approximated by machines without hidden units.
* `TauCeti.RestrictedBoltzmannMachine.klDiv_visibleLaw_addHidden_lt_of_measureReal_eq`: an added
  hidden unit strictly improves the approximation of `(1/4, 3/4)`.

## References

* A. Fischer and C. Igel, *Training restricted Boltzmann machines: an introduction*, Pattern
  Recognition **47** (2014), 25–39: the conditional laws, eqs. (19)–(22), the free energy,
  eq. (20), the gradient, eqs. (26)–(31), and contrastive divergence, eq. (32), evaluated here.
* N. Le Roux and Y. Bengio, *Representational power of restricted Boltzmann machines and deep
  belief networks*, Neural Computation **20** (2008), 1631–1649, Lemma 2.1 and Theorem 2.3: the
  added hidden unit.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology

namespace TauCeti.RestrictedBoltzmannMachine

/-- A sum over the configurations of a single unit has two terms. -/
private theorem sum_unit_bool {M : Type*} [AddCommMonoid M] (f : (Unit → Bool) → M) :
    ∑ v, f v = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool, add_comm,
    Equiv.funUnique_symm_apply, funext (uniqueElim_const (ι := Unit) false),
    funext (uniqueElim_const (ι := Unit) true)]

/-- On the configurations of a single unit, total variation distance is the sum of the absolute
differences of the two point masses. -/
private theorem tvDist_unit_bool (μ ν : Measure (Unit → Bool)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    tvDist μ ν = |μ.real {fun _ ↦ false} - ν.real {fun _ ↦ false}| +
      |μ.real {fun _ ↦ true} - ν.real {fun _ ↦ true}| := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, sum_unit_bool]

/-- A probability measure on the configurations of a single unit gives `v = 0` the mass left by
`v = 1`. -/
private theorem measureReal_false_eq_one_sub (μ : Measure (Unit → Bool)) [IsProbabilityMeasure μ] :
    μ.real {fun _ ↦ false} = 1 - μ.real {fun _ ↦ true} := by
  have h := sum_unit_bool fun v ↦ μ.real {v}
  rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ] at h
  linarith

/-! ### The standard example -/

/-- The standard example of a restricted Boltzmann machine: one visible and one hidden unit,
joined by the weight `log 3`, with zero biases. Its Boltzmann weights `exp (-E(v, h))` are `3` at
`(v, h) = (1, 1)` and `1` elsewhere. -/
def standardExample : Params Unit Unit :=
  EuclideanSpace.single (Sum.inl ((), ())) (log 3)

/-- The weight of the standard example is `log 3`. -/
@[simp]
theorem standardExample_inl (p : Unit × Unit) : standardExample (Sum.inl p) = log 3 := by
  simp [standardExample]

/-- The biases of the standard example vanish. -/
@[simp]
theorem standardExample_inr (a : Unit ⊕ Unit) : standardExample (Sum.inr a) = 0 := by
  simp [standardExample]

/-- In the standard example the input of the hidden unit is `log 3` if the visible unit is on,
and `0` otherwise. -/
@[simp]
theorem hiddenField_standardExample (v : Unit → Bool) (i : Unit) :
    hiddenField standardExample v i = if v () then log 3 else 0 := by
  cases h : v () <;> simp [hiddenField_def, h]

/-- In the standard example the input of the visible unit is `log 3` if the hidden unit is on,
and `0` otherwise. -/
@[simp]
theorem visibleField_standardExample (h : Unit → Bool) (j : Unit) :
    visibleField standardExample h j = if h () then log 3 else 0 := by
  cases h' : h () <;> simp [visibleField_def, h']

/-- The Boltzmann weights of the standard example are `3` at `(1, 1)` and `1` elsewhere. -/
theorem exp_neg_energy_standardExample (v h : Unit → Bool) :
    exp (-energy standardExample v h) = if v () && h () then 3 else 1 := by
  cases hv : v () <;> cases hh : h () <;> simp [energy_def, hv, hh, exp_log]

/-- The joint law of the standard example is `(1, 1, 1, 3) / 6`. -/
theorem jointLaw_standardExample_real_singleton (v h : Unit → Bool) :
    (jointLaw standardExample).real {(v, h)} = if v () && h () then 1 / 2 else 1 / 6 := by
  rw [jointLaw_real_singleton]
  simp only [exp_neg_energy_standardExample, sum_unit_bool]
  cases hv : v () <;> cases hh : h () <;> norm_num [hv, hh]

/-- The visible law of the standard example is `(1/3, 2/3)`. -/
theorem visibleLaw_standardExample_real_singleton (v : Unit → Bool) :
    (visibleLaw standardExample).real {v} = if v () then 2 / 3 else 1 / 3 := by
  rw [visibleLaw_real_singleton]
  simp only [exp_neg_energy_standardExample, sum_unit_bool]
  cases hv : v () <;> norm_num [hv]

/-- The hidden law of the standard example is `(1/3, 2/3)`. -/
theorem hiddenLaw_standardExample_real_singleton (h : Unit → Bool) :
    (hiddenLaw standardExample).real {h} = if h () then 2 / 3 else 1 / 3 := by
  rw [hiddenLaw_real_singleton]
  simp only [exp_neg_energy_standardExample, sum_unit_bool]
  cases hh : h () <;> norm_num [hh]

/-- The unnormalised visible masses `exp (-freeEnergy θ v)` of the standard example are `2` at
`v = 0` and `4` at `v = 1`. -/
theorem exp_neg_freeEnergy_standardExample (v : Unit → Bool) :
    exp (-freeEnergy standardExample v) = if v () then 4 else 2 := by
  rw [freeEnergy_def]
  cases hv : v () <;> norm_num [hv, exp_log]

/-- In the standard example, given the visible configuration, the hidden unit is on with
probability `3/4` if the visible unit is on, and `1/2` otherwise. -/
theorem hiddenKernel_standardExample_real_singleton (v h : Unit → Bool) :
    (hiddenKernel standardExample v).real {h} =
      if v () then (if h () then 3 / 4 else 1 / 4) else 1 / 2 := by
  rw [hiddenKernel_real_singleton]
  cases hv : v () <;> cases hh : h () <;>
    simp [hv, hh, sigmoid_neg, sigmoid_log, sigmoid_zero] <;> norm_num

/-- In the standard example, given the hidden configuration, the visible unit is on with
probability `3/4` if the hidden unit is on, and `1/2` otherwise. -/
theorem visibleKernel_standardExample_real_singleton (h v : Unit → Bool) :
    (visibleKernel standardExample h).real {v} =
      if h () then (if v () then 3 / 4 else 1 / 4) else 1 / 2 := by
  rw [visibleKernel_real_singleton]
  cases hv : v () <;> cases hh : h () <;>
    simp [hv, hh, sigmoid_neg, sigmoid_log, sigmoid_zero] <;> norm_num

/-! ### The gradient of the log-likelihood -/

/-- A coordinate of the mean of the conditional statistic of the standard example under a finite
measure is a sum of two terms. -/
private theorem integral_condStat_standardExample_apply (μ : Measure (Unit → Bool))
    [IsFiniteMeasure μ] (a : (Unit × Unit) ⊕ Unit ⊕ Unit) :
    (∫ v, condStat standardExample v ∂μ) a =
      μ.real {fun _ ↦ false} * condStat standardExample (fun _ ↦ false) a +
        μ.real {fun _ ↦ true} * condStat standardExample (fun _ ↦ true) a := by
  rw [eval_integral_piLp (fun _ ↦ .of_finite), integral_fintype .of_finite, sum_unit_bool]
  simp only [smul_eq_mul]

/-- The gradient at the standard example of the log mass of `v = 1` is `1/4` in the weight, `1/3`
in the visible bias and `1/12` in the hidden bias: the data mean `(3/4, 1, 3/4)` of the
conditional statistic minus its model mean `(1/2, 2/3, 2/3)`. -/
theorem hasFDerivAt_log_visibleLaw_standardExample :
    HasFDerivAt (fun η ↦ log ((visibleLaw η).real {fun _ ↦ true}))
      (innerSL ℝ (WithLp.toLp 2 (Sum.elim (fun _ ↦ 1 / 4) (Sum.elim (fun _ ↦ 1 / 3)
        fun _ ↦ 1 / 12)) : Params Unit Unit)) standardExample := by
  have hgrad : condStat standardExample (fun _ ↦ true) -
      ∫ v, condStat standardExample v ∂visibleLaw standardExample =
        WithLp.toLp 2 (Sum.elim (fun _ ↦ 1 / 4) (Sum.elim (fun _ ↦ 1 / 3) fun _ ↦ 1 / 12)) := by
    ext a
    rw [PiLp.sub_apply, integral_condStat_standardExample_apply]
    rcases a with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟩ | ⟨⟩ <;>
      simp [visibleLaw_standardExample_real_singleton, sigmoid_log, sigmoid_zero] <;> norm_num
  rw [← hgrad]
  exact hasFDerivAt_log_visibleLaw_real_singleton standardExample _

/-! ### The visible chain -/

/-- The transition matrix of the visible chain of the standard example is
`((3/8, 5/8), (5/16, 11/16))`, rows indexed by the current and columns by the next visible
configuration. -/
theorem visibleChain_standardExample_real_singleton (v v' : Unit → Bool) :
    (visibleChain standardExample v).real {v'} =
      if v () then (if v' () then 11 / 16 else 5 / 16) else (if v' () then 5 / 8 else 3 / 8) := by
  rw [measureReal_def, visibleChain_singleton, ENNReal.toReal_sum fun _ _ ↦
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, ← measureReal_def, sum_unit_bool,
    hiddenKernel_standardExample_real_singleton, visibleKernel_standardExample_real_singleton]
  cases hv : v () <;> cases hv' : v' () <;> norm_num

/-- The minorization constant of the standard example is `2 * sigmoid (-log 3) = 1/2`. -/
theorem minorizationConst_standardExample : minorizationConst standardExample = 1 / 2 := by
  simp [minorizationConst_def, visibleFieldBound_def,
    abs_of_pos (log_pos (by norm_num : (1 : ℝ) < 3)), sigmoid_neg, sigmoid_log]
  norm_num

/-- In the standard example a probability measure `μ` on the visible configurations is at total
variation distance `2 * |μ {1} - 2/3|` from the visible law. -/
theorem tvDist_visibleLaw_standardExample (μ : Measure (Unit → Bool)) [IsProbabilityMeasure μ] :
    tvDist μ (visibleLaw standardExample) = 2 * |μ.real {fun _ ↦ true} - 2 / 3| := by
  rw [tvDist_unit_bool, measureReal_false_eq_one_sub, visibleLaw_standardExample_real_singleton,
    visibleLaw_standardExample_real_singleton]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show 1 - μ.real {fun _ ↦ true} - 1 / 3 = -(μ.real {fun _ ↦ true} - 2 / 3) by ring, abs_neg]
  ring

/-- One step of the visible chain of the standard example brings the mass of `v = 1` closer to its
visible mass `2/3`, by the factor `1/16`. -/
private theorem measureReal_bind_visibleChain_standardExample (μ : Measure (Unit → Bool))
    [IsProbabilityMeasure μ] :
    (μ.bind ⇑(visibleChain standardExample)).real {fun _ ↦ true} =
      2 / 3 + (μ.real {fun _ ↦ true} - 2 / 3) / 16 := by
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton _) (Kernel.aemeasurable _),
    lintegral_fintype, sum_unit_bool, ENNReal.toReal_add
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simp only [ENNReal.toReal_mul, ← measureReal_def, visibleChain_standardExample_real_singleton,
    measureReal_false_eq_one_sub μ]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

/-- After `k` steps of the visible chain of the standard example, from any initial law `μ`, the
mass of `v = 1` differs from its visible mass `2/3` by exactly `(1/16) ^ k` times the initial
difference. -/
theorem measureReal_bind_visibleChain_pow_standardExample (μ : Measure (Unit → Bool))
    [IsProbabilityMeasure μ] (k : ℕ) :
    (μ.bind ⇑(visibleChain standardExample ^ k)).real {fun _ ↦ true} =
      2 / 3 + (1 / 16) ^ k * (μ.real {fun _ ↦ true} - 2 / 3) := by
  induction k with
  | zero => simp [Kernel.one_def]
  | succ k ih =>
    rw [pow_succ', Kernel.mul_def, ← Measure.comp_assoc,
      measureReal_bind_visibleChain_standardExample, ih]
    ring

/-- **The exact rate of the visible chain of the standard example.** After `k` steps, from any
initial law, the total variation distance to the visible law is exactly `(1/16) ^ k` times the
initial distance; `1/16` is the Dobrushin coefficient of the chain, whereas
`tvDist_bind_visibleChain_pow_le` gives the factor `(1 - minorizationConst) ^ k = (1/2) ^ k`. For
instance, one step from `v = 0` brings the distance `2/3` down to `1/24`. -/
theorem tvDist_bind_visibleChain_pow_standardExample (μ : Measure (Unit → Bool))
    [IsProbabilityMeasure μ] (k : ℕ) :
    tvDist (μ.bind ⇑(visibleChain standardExample ^ k)) (visibleLaw standardExample) =
      (1 / 16) ^ k * tvDist μ (visibleLaw standardExample) := by
  rw [tvDist_visibleLaw_standardExample, tvDist_visibleLaw_standardExample,
    measureReal_bind_visibleChain_pow_standardExample, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (by positivity)]
  ring

/-- The Dobrushin coefficient of the visible chain of the standard example is
`|3/8 - 5/16| = 1/16`, well below the bound `1 - minorizationConst = 1/2`. -/
theorem dobrushinCoeff_visibleChain_standardExample :
    (visibleChain standardExample).dobrushinCoeff = 1 / 16 := by
  have hval (z : (Unit → Bool) × (Unit → Bool)) :
      tvDist (visibleChain standardExample z.1) (visibleChain standardExample z.2) / 2 =
        if z.1 () = z.2 () then 0 else 1 / 16 := by
    rw [tvDist_unit_bool]
    simp only [visibleChain_standardExample_real_singleton]
    cases z.1 () <;> cases z.2 () <;> norm_num
  rw [Kernel.dobrushinCoeff, Kernel.tvBetweenStarts_def, pow_one]
  refine le_antisymm (ciSup_le fun z ↦ ?_) ?_
  · rw [hval]
    split_ifs <;> norm_num
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove (fun _ ↦ false, fun _ ↦ true) ?_
    rw [hval]
    simp

/-! ### Contrastive divergence -/

/-- **The exact bias of contrastive divergence in the standard example.** From the point mass at
`v = 1`, the difference between the gradient of the average log-likelihood and its `k`-step
contrastive divergence approximation is `(1/16) ^ k` times the gradient `(1/4, 1/3, 1/12)`; for
`k = 1` it is `(1/64, 1/48, 1/192)`, below the bound
`(1 - minorizationConst) * (tvDist q (visibleLaw θ) / 2) = 1/6` of `abs_sub_cdGradient_le`. -/
theorem sub_cdGradient_standardExample (k : ℕ) :
    (∫ v, condStat standardExample v ∂Measure.dirac fun _ ↦ true) -
        (∫ v, condStat standardExample v ∂visibleLaw standardExample) -
          cdGradient standardExample k (Measure.dirac fun _ ↦ true) =
      (1 / 16 : ℝ) ^ k • (WithLp.toLp 2 (Sum.elim (fun _ ↦ 1 / 4) (Sum.elim (fun _ ↦ 1 / 3)
        fun _ ↦ 1 / 12)) : Params Unit Unit) := by
  have hk := measureReal_bind_visibleChain_pow_standardExample (Measure.dirac fun _ ↦ true) k
  ext a
  rw [sub_cdGradient_eq, PiLp.sub_apply, integral_condStat_standardExample_apply,
    integral_condStat_standardExample_apply, measureReal_false_eq_one_sub, hk, PiLp.smul_apply]
  rcases a with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟩ | ⟨⟩ <;>
    simp [visibleLaw_standardExample_real_singleton, sigmoid_log, sigmoid_zero] <;>
    ring

/-- From the point mass at `v = 1` in the standard example, the `k`-step contrastive divergence
approximation is `1 - (1/16) ^ k` times the gradient `(1/4, 1/3, 1/12)` of the average
log-likelihood. -/
theorem cdGradient_standardExample (k : ℕ) :
    cdGradient standardExample k (Measure.dirac fun _ ↦ true) =
      (1 - (1 / 16 : ℝ) ^ k) • (WithLp.toLp 2 (Sum.elim (fun _ ↦ 1 / 4) (Sum.elim (fun _ ↦ 1 / 3)
        fun _ ↦ 1 / 12)) : Params Unit Unit) := by
  have h0 := sub_cdGradient_standardExample 0
  rw [cdGradient_zero, sub_zero, pow_zero, one_smul] at h0
  rw [sub_smul, one_smul, ← sub_cdGradient_standardExample k, h0, sub_sub_cancel]

/-- One step of contrastive divergence from the point mass at `v = 1` in the standard example
gives the approximation `15/64` in the weight, `5/16` in the visible bias and `5/64` in the hidden
bias. -/
theorem cdGradient_standardExample_one :
    cdGradient standardExample 1 (Measure.dirac fun _ ↦ true) =
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 15 / 64) (Sum.elim (fun _ ↦ 5 / 16) fun _ ↦ 5 / 64)) := by
  rw [cdGradient_standardExample]
  ext a
  rcases a with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟩ | ⟨⟩ <;> norm_num

/-- **The bias bound of contrastive divergence is sharp with no step.** In the standard example,
from the point mass at `v = 1`, the coordinate in the visible bias of the gradient of the average
log-likelihood equals the bound of `abs_sub_cdGradient_le` at `k = 0`, namely `1/3`. -/
theorem abs_sub_cdGradient_standardExample_zero :
    |((∫ v, condStat standardExample v ∂Measure.dirac fun _ ↦ true) -
        (∫ v, condStat standardExample v ∂visibleLaw standardExample) -
          cdGradient standardExample 0 (Measure.dirac fun _ ↦ true)) (Sum.inr (Sum.inl ()))| =
      (1 - minorizationConst standardExample) ^ 0 *
        (tvDist (Measure.dirac fun _ ↦ true) (visibleLaw standardExample) / 2) := by
  rw [sub_cdGradient_standardExample, tvDist_visibleLaw_standardExample]
  norm_num

/-! ### One visible unit and no hidden unit -/

/-- With one visible unit and no hidden unit, the visible law is the Bernoulli law with
parameter `sigmoid b`, `b` the visible bias. -/
theorem visibleLaw_real_singleton_of_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ]
    (θ : Params Unit κ) (v : Unit → Bool) :
    (visibleLaw θ).real {v} =
      sigmoid (if v () then θ (Sum.inr (Sum.inl ())) else -θ (Sum.inr (Sum.inl ()))) := by
  rw [visibleLaw_eq_pi_of_forall_weight_eq_zero fun i ↦ isEmptyElim i, measureReal_def,
    Measure.pi_singleton, Fintype.prod_unique, ← measureReal_def,
    Probability.measureReal_bernoulliMeasure_sigmoid_singleton]

/-- The visible law of the standard example is also the visible law of the machine with one
visible unit, no hidden unit and visible bias `log 2`. -/
theorem visibleLaw_standardExample_eq_visibleLaw_single :
    visibleLaw standardExample =
      visibleLaw (EuclideanSpace.single (Sum.inr (Sum.inl ())) (log 2) : Params Unit Empty) := by
  refine Measure.ext_of_measureReal_singleton fun v ↦ ?_
  rw [visibleLaw_standardExample_real_singleton, visibleLaw_real_singleton_of_isEmpty]
  cases hv : v () <;> simp [sigmoid_neg, sigmoid_log] <;> norm_num

/-- With one visible unit and no hidden unit, the relative entropy from the point mass at `v = 1`
to the visible law is `-log (sigmoid b)`, `b` the visible bias. -/
theorem klDiv_dirac_visibleLaw_of_isEmpty {κ : Type*} [Fintype κ] [IsEmpty κ]
    (θ : Params Unit κ) :
    klDiv (Measure.dirac fun _ ↦ true) (visibleLaw θ) =
      ENNReal.ofReal (-log (sigmoid (θ (Sum.inr (Sum.inl ()))))) := by
  rw [klDiv_eq_ofReal_sum_log_singleton
    (absolutelyContinuous_of_forall_singleton_ne_zero fun v ↦ (visibleLaw_singleton_pos θ v).ne')]
  simp [sum_unit_bool, visibleLaw_real_singleton_of_isEmpty, funext_iff]

/-- **No hidden unit is needed on one visible unit**: the point mass at `v = 1` is the limit in
relative entropy of the visible laws of machines with one visible unit, no hidden unit and
visible bias `b → ∞`. -/
theorem tendsto_klDiv_dirac_visibleLaw_single {κ : Type*} [Fintype κ] [IsEmpty κ] :
    Tendsto (fun b : ℝ ↦ klDiv (Measure.dirac fun _ ↦ true)
      (visibleLaw (EuclideanSpace.single (Sum.inr (Sum.inl ())) b : Params Unit κ)))
      atTop (𝓝 0) := by
  simp_rw [klDiv_dirac_visibleLaw_of_isEmpty, PiLp.single_eq_same]
  have h := ((continuousAt_log one_ne_zero).tendsto.comp tendsto_sigmoid_atTop).neg
  rw [log_one, neg_zero] at h
  simpa using ENNReal.tendsto_ofReal h

/-- Adding to the machine with one visible unit, no hidden unit and zero bias a hidden unit with
weight `log 2` and bias `0` turns the uniform visible law into `(2/5, 3/5)`. -/
theorem visibleLaw_addHidden_log_two_real_singleton (v : Unit → Bool) :
    (visibleLaw (addHidden (0 : Params Unit Empty) (fun _ ↦ log 2) 0)).real {v} =
      if v () then 3 / 5 else 2 / 5 := by
  rw [visibleLaw_eq_gibbs_freeEnergy, gibbs_real_singleton]
  simp only [freeEnergy_addHidden, sum_unit_bool]
  cases hv : v () <;> norm_num [freeEnergy_def, hv, exp_log]

/-- **An added hidden unit strictly improves the approximation**: for a law `q` on one visible
unit with `q {1} = 3/4`, the machine with no hidden unit and zero bias has the uniform visible
law, and adding a hidden unit with weight `log 2` and bias `0` gives the visible law `(2/5, 3/5)`,
which is strictly closer to `q` in relative entropy. -/
theorem klDiv_visibleLaw_addHidden_lt_of_measureReal_eq {q : Measure (Unit → Bool)}
    [IsProbabilityMeasure q] (hq : q.real {fun _ ↦ true} = 3 / 4) :
    klDiv q (visibleLaw (addHidden (0 : Params Unit Empty) (fun _ ↦ log 2) 0)) <
      klDiv q (visibleLaw (0 : Params Unit Empty)) := by
  have hq0 : q.real {fun _ ↦ false} = 1 / 4 := by
    have h := sum_unit_bool fun v ↦ q.real {v}
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ, hq] at h
    linarith
  have hnew : log (5 / 8) + 3 * log (5 / 4) = log (625 / 512) := by
    rw [show (625 / 512 : ℝ) = 5 / 8 * (5 / 4) ^ 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have hold : log (1 / 2) + 3 * log (3 / 2) = log (27 / 16) := by
    rw [show (27 / 16 : ℝ) = 1 / 2 * (3 / 2) ^ 3 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have hlt : log (5 / 8) + 3 * log (5 / 4) < log (1 / 2) + 3 * log (3 / 2) := by
    rw [hnew, hold]
    exact log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < log (1 / 2) + 3 * log (3 / 2) := hold ▸ log_pos (by norm_num)
  rw [klDiv_eq_ofReal_sum_log_singleton (absolutelyContinuous_of_forall_singleton_ne_zero
      fun v ↦ (visibleLaw_singleton_pos _ v).ne'),
    klDiv_eq_ofReal_sum_log_singleton (absolutelyContinuous_of_forall_singleton_ne_zero
      fun v ↦ (visibleLaw_singleton_pos _ v).ne'),
    ENNReal.ofReal_lt_ofReal_iff (by simp [sum_unit_bool, hq, hq0,
      visibleLaw_real_singleton_of_isEmpty, sigmoid_zero]; norm_num; linarith)]
  simp [sum_unit_bool, hq, hq0, visibleLaw_real_singleton_of_isEmpty, sigmoid_zero,
    visibleLaw_addHidden_log_two_real_singleton]
  norm_num
  linarith

end TauCeti.RestrictedBoltzmannMachine
