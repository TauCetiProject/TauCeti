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
import TauCeti.Data.Fintype.Pi
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.Bool.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.MarkovChain.Dobrushin
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.RestrictedBoltzmannMachine.Approximation

/-!
# Restricted Boltzmann machines: examples

The laws, the gradient, the block Gibbs updates and contrastive divergence of the smallest
nontrivial restricted Boltzmann machine, computed exactly, and examples on one and two visible
units for the theorems on representational power. They test the conventions of the general
theory: the `{0, 1}` values of the units, the sign of the energy, the order in which the
alternating update resamples the layers, and the normalisation of total variation.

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
* Alternating update: resampling the hidden unit and then the visible unit leaves the joint law
  invariant, but detailed balance fails for `10` of the `16` ordered pairs of states; it holds
  exactly between equal states and between `(0, 0)` and `(1, 1)`.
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

On two visible units, the *parity law* `parityLaw` gives mass `1/2` to each of `00` and `11`. These
two configurations differ at both units, so no edge of the cube contains both, but the parity law
is concentrated on the union of the two edges `{00, 01}` and `{10, 11}`, so one hidden unit
suffices (`exists_klDiv_lt_of_ae_exists_forall_ne_eq` with two edges). It needs exactly one:
the visible laws of machines without hidden units stay at relative entropy at least `log 2` from
it, while those of the machines `parityMachine a`, with one hidden unit, converge to it as
`a → ∞`. Finally, one more hidden unit with weights `-a` and `log (g true) - log (g false)` and
bias `log (g false)` multiplies, in the limit `a → ∞`, the masses of the configurations `00` and
`01` of the edge `{00, 01}` by `1 + g false` and `1 + g true` and leaves the two other masses
unchanged, before renormalisation.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.standardExample`: the standard example.
* `TauCeti.RestrictedBoltzmannMachine.parityLaw`: the parity law on two visible units.
* `TauCeti.RestrictedBoltzmannMachine.parityMachine`: machines with one hidden unit approaching
  the parity law.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.jointLaw_standardExample_real_singleton`,
  `TauCeti.RestrictedBoltzmannMachine.visibleLaw_standardExample_real_singleton`: the laws of the
  standard example.
* `TauCeti.RestrictedBoltzmannMachine.hasFDerivAt_log_visibleLaw_standardExample`: the gradient
  of the log mass of `v = 1`.
* `jointLaw_mul_visibleUpdate_comp_hiddenUpdate_standardExample_eq_iff`, in the namespace
  `TauCeti.RestrictedBoltzmannMachine`: where the alternating update of the standard example
  satisfies detailed balance.
* `TauCeti.RestrictedBoltzmannMachine.card_filter_jointLaw_mul_ne_standardExample`: detailed
  balance fails for `10` of the `16` ordered pairs of states.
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
* `ofReal_log_two_le_klDiv_parityLaw_visibleLaw_of_isEmpty`, in the namespace
  `TauCeti.RestrictedBoltzmannMachine`: without hidden units the parity law stays at relative
  entropy at least `log 2`.
* `TauCeti.RestrictedBoltzmannMachine.tendsto_klDiv_parityLaw_visibleLaw_parityMachine`: one
  hidden unit suffices for the parity law.
* `TauCeti.RestrictedBoltzmannMachine.tendsto_visibleLaw_addHidden_fin_two_real_singleton`: one
  more hidden unit boosts the edge `{00, 01}`.

## References

* A. Fischer and C. Igel, *Training restricted Boltzmann machines: an introduction*, Pattern
  Recognition **47** (2014), 25–39: the conditional laws, eqs. (19)–(22), the free energy,
  eq. (20), the gradient, eqs. (26)–(31), and contrastive divergence, eq. (32), evaluated here.
* N. Le Roux and Y. Bengio, *Representational power of restricted Boltzmann machines and deep
  belief networks*, Neural Computation **20** (2008), 1631–1649, Lemma 2.1 and Theorem 2.3: the
  added hidden unit.
* G. Montúfar and N. Ay, *Refinements of universal approximation results for deep belief networks
  and restricted Boltzmann machines*, arXiv:1005.1593, version 2 (2010), Theorem 1 and
  Corollary 2: laws on edges of the cube and the number of hidden units, illustrated on two
  visible units.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Topology
open scoped ENNReal

namespace TauCeti.RestrictedBoltzmannMachine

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
  simp only [exp_neg_energy_standardExample, Fintype.sum_fun_of_unique, Fintype.sum_bool]
  cases hv : v () <;> cases hh : h () <;> norm_num [hv, hh]

/-- The visible law of the standard example is `(1/3, 2/3)`. -/
theorem visibleLaw_standardExample_real_singleton (v : Unit → Bool) :
    (visibleLaw standardExample).real {v} = if v () then 2 / 3 else 1 / 3 := by
  rw [visibleLaw_real_singleton]
  simp only [exp_neg_energy_standardExample, Fintype.sum_fun_of_unique, Fintype.sum_bool]
  cases hv : v () <;> norm_num [hv]

/-- The hidden law of the standard example is `(1/3, 2/3)`. -/
theorem hiddenLaw_standardExample_real_singleton (h : Unit → Bool) :
    (hiddenLaw standardExample).real {h} = if h () then 2 / 3 else 1 / 3 := by
  rw [hiddenLaw_real_singleton]
  simp only [exp_neg_energy_standardExample, Fintype.sum_fun_of_unique, Fintype.sum_bool]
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
  rw [eval_integral_piLp (fun _ ↦ .of_finite), integral_fintype .of_finite,
    Fintype.sum_fun_of_unique, Fintype.sum_bool, add_comm]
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

/-! ### The alternating update -/

/-- The alternating update of the standard example, which resamples the hidden unit and then the
visible unit, moves `(v, h)` to `(v', h')` with probability `P(h' | v) * P(v' | h')`: the hidden
unit is on with probability `3/4` after `v = 1` and `1/2` after `v = 0`, and then the visible unit
is on with probability `3/4` after `h' = 1` and `1/2` after `h' = 0`. -/
theorem visibleUpdate_comp_hiddenUpdate_standardExample_real_singleton (v h v' h' : Unit → Bool) :
    ((visibleUpdate standardExample ∘ₖ hiddenUpdate standardExample) (v, h)).real {(v', h')} =
      (if v () then (if h' () then 3 / 4 else 1 / 4) else 1 / 2) *
        (if h' () then (if v' () then 3 / 4 else 1 / 4) else 1 / 2) := by
  rw [measureReal_def, visibleUpdate_comp_hiddenUpdate_singleton, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, hiddenKernel_standardExample_real_singleton,
    visibleKernel_standardExample_real_singleton]

/-- **Where the alternating update of the standard example satisfies detailed balance.** With
`p` the joint law and `K` the alternating update, `p(s) K(s, t) = p(t) K(t, s)` holds exactly when
`s = t`, or when in both `s` and `t` the visible and the hidden unit agree. The alternating update
leaves the joint law invariant (`invariant_visibleUpdate_comp_hiddenUpdate`) but is not reversible
for it (`not_isReversible_visibleUpdate_comp_hiddenUpdate`). -/
theorem jointLaw_mul_visibleUpdate_comp_hiddenUpdate_standardExample_eq_iff
    (s t : (Unit → Bool) × (Unit → Bool)) :
    (jointLaw standardExample).real {s} *
        ((visibleUpdate standardExample ∘ₖ hiddenUpdate standardExample) s).real {t} =
      (jointLaw standardExample).real {t} *
        ((visibleUpdate standardExample ∘ₖ hiddenUpdate standardExample) t).real {s} ↔
      s = t ∨ s.1 = s.2 ∧ t.1 = t.2 := by
  obtain ⟨⟨v, h⟩, ⟨v', h'⟩⟩ := s, t
  simp only [jointLaw_standardExample_real_singleton,
    visibleUpdate_comp_hiddenUpdate_standardExample_real_singleton, Prod.mk.injEq, funext_iff,
    Unique.forall_iff]
  cases v () <;> cases h () <;> cases v' () <;> cases h' () <;> norm_num

/-- Detailed balance for the alternating update of the standard example fails for exactly `10` of
the `16` ordered pairs of states. -/
theorem card_filter_jointLaw_mul_ne_standardExample :
    (Finset.univ.filter
      fun st : ((Unit → Bool) × (Unit → Bool)) × ((Unit → Bool) × (Unit → Bool)) ↦
        (jointLaw standardExample).real {st.1} *
            ((visibleUpdate standardExample ∘ₖ hiddenUpdate standardExample) st.1).real {st.2} ≠
          (jointLaw standardExample).real {st.2} *
            ((visibleUpdate standardExample ∘ₖ hiddenUpdate standardExample) st.2).real
              {st.1}).card = 10 := by
  simp only [ne_eq, jointLaw_mul_visibleUpdate_comp_hiddenUpdate_standardExample_eq_iff]
  decide

/-! ### The visible chain -/

/-- The transition matrix of the visible chain of the standard example is
`((3/8, 5/8), (5/16, 11/16))`, rows indexed by the current and columns by the next visible
configuration. -/
theorem visibleChain_standardExample_real_singleton (v v' : Unit → Bool) :
    (visibleChain standardExample v).real {v'} =
      if v () then (if v' () then 11 / 16 else 5 / 16) else (if v' () then 5 / 8 else 3 / 8) := by
  rw [visibleChain_def, Kernel.comp_apply,
    Measure.measureReal_comp_apply_eq_sum _ _ (measurableSet_singleton _)]
  simp only [Fintype.sum_fun_of_unique, Fintype.sum_bool,
    hiddenKernel_standardExample_real_singleton, visibleKernel_standardExample_real_singleton]
  cases hv : v () <;> cases hv' : v' () <;> norm_num

/-- The minorization constant of the standard example is `2 * sigmoid (-log 3) = 1/2`. -/
theorem minorizationConst_standardExample : minorizationConst standardExample = 1 / 2 := by
  norm_num [minorizationConst_def, visibleFieldBound_def,
    abs_of_pos (log_pos (by norm_num : (1 : ℝ) < 3)), sigmoid_neg, sigmoid_log]

/-- In the standard example a probability measure `μ` on the visible configurations is at total
variation distance `2 * |μ {1} - 2/3|` from the visible law. -/
theorem tvDist_visibleLaw_standardExample (μ : Measure (Unit → Bool)) [IsProbabilityMeasure μ] :
    tvDist μ (visibleLaw standardExample) = 2 * |μ.real {fun _ ↦ true} - 2 / 3| := by
  rw [tvDist_eq_two_mul_abs_measureReal_const_true (by simp),
    visibleLaw_standardExample_real_singleton]
  simp only [↓reduceIte]

/-- One step of the visible chain of the standard example brings the mass of `v = 1` closer to its
visible mass `2/3`, by the factor `1/16`. -/
private theorem measureReal_bind_visibleChain_standardExample (μ : Measure (Unit → Bool))
    [IsProbabilityMeasure μ] :
    (μ.bind ⇑(visibleChain standardExample)).real {fun _ ↦ true} =
      2 / 3 + (μ.real {fun _ ↦ true} - 2 / 3) / 16 := by
  rw [Measure.measureReal_comp_apply_eq_sum _ _ (measurableSet_singleton _),
    Fintype.sum_fun_of_unique, Fintype.sum_bool]
  simp only [visibleChain_standardExample_real_singleton,
    probReal_singleton_const_false_eq_one_sub (μ := μ)]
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
instance, one step from `v = 0` brings `tvDist` from `4/3` down to `1/12`. -/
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
    rw [tvDist_eq_two_mul_abs_measureReal_const_true (by simp)]
    simp only [visibleChain_standardExample_real_singleton]
    cases z.1 () <;> cases z.2 () <;> norm_num
  rw [Kernel.dobrushinCoeff_eq_iSup]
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
    integral_condStat_standardExample_apply, probReal_singleton_const_false_eq_one_sub, hk,
    PiLp.smul_apply]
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
  simp [Fintype.sum_fun_of_unique, visibleLaw_real_singleton_of_isEmpty, funext_iff]

/-- **The point mass at `v = 1` needs no hidden unit**: it is the limit in relative entropy of
the visible laws of machines with one visible unit, no hidden unit and visible bias `b → ∞`. -/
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
  simp only [freeEnergy_addHidden, Fintype.sum_fun_of_unique, Fintype.sum_bool]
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
    rw [probReal_singleton_const_false_eq_one_sub, hq]
    norm_num
  -- The sum in the relative entropy from `q` to a law `p`, through `p {0}` and `p {1}`.
  have hsum (p : Measure (Unit → Bool)) : ∑ v, q.real {v} * log (q.real {v} / p.real {v}) =
      (log (1 / 4 / p.real {fun _ ↦ false}) + 3 * log (3 / 4 / p.real {fun _ ↦ true})) / 4 := by
    simp only [Fintype.sum_fun_of_unique, Fintype.sum_bool, hq, hq0]
    ring
  -- Such sums are compared by comparing `x * y ^ 3` for `x = 1/4 / p {0}` and `y = 3/4 / p {1}`.
  have hlog {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
      (h : a * b ^ 3 < c * d ^ 3) : (log a + 3 * log b) / 4 < (log c + 3 * log d) / 4 := by
    have h' := log_lt_log (by positivity) h
    rw [log_mul ha.ne' (by positivity), log_mul hc.ne' (by positivity), log_pow, log_pow,
      Nat.cast_ofNat] at h'
    linarith
  rw [klDiv_eq_ofReal_sum_log_singleton (absolutelyContinuous_of_forall_singleton_ne_zero
      fun v ↦ (visibleLaw_singleton_pos _ v).ne'),
    klDiv_eq_ofReal_sum_log_singleton (absolutelyContinuous_of_forall_singleton_ne_zero
      fun v ↦ (visibleLaw_singleton_pos _ v).ne'), hsum, hsum]
  simp only [probReal_univ, add_sub_cancel_right, visibleLaw_addHidden_log_two_real_singleton,
    visibleLaw_real_singleton_of_isEmpty, Bool.false_eq_true, ↓reduceIte, PiLp.zero_apply,
    neg_zero, sigmoid_zero]
  -- The relative entropies are `log (625/512) / 4` and `log (27/16) / 4`, and `625/512 < 27/16`.
  exact ENNReal.ofReal_lt_ofReal_iff'.2
    ⟨hlog (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      (hlog one_pos one_pos (by norm_num) (by norm_num) (by norm_num)).trans_eq' (by simp)⟩

/-! ### The parity law on two visible units -/

/-- The *parity law* on two visible units, giving mass `1/2` to each of the configurations `00` and
`11`. -/
def parityLaw : Measure (Fin 2 → Bool) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac ![false, false] + Measure.dirac ![true, true])

instance : IsProbabilityMeasure parityLaw := ⟨by
  simp only [parityLaw, smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

/-- The parity law gives mass `1/2` to each configuration whose two units agree, and `0` to the two
others. -/
@[simp]
theorem parityLaw_real_singleton (v : Fin 2 → Bool) :
    parityLaw.real {v} = if v 0 = v 1 then 1 / 2 else 0 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, v = ![a, b] := ⟨v 0, v 1, by ext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> simp [parityLaw, measureReal_def, ENNReal.toReal_inv]

/-- The mass that the parity law gives to a set of configurations: `1/2` for each of `00` and `11`
that it contains. -/
theorem parityLaw_real_apply (s : Set (Fin 2 → Bool)) :
    parityLaw.real s =
      (s.indicator 1 (fun _ ↦ true) + s.indicator 1 (fun _ ↦ false)) / 2 := by
  classical
  rw [← s.coe_toFinset, ← sum_measureReal_singleton, ← Finset.sum_ite_mem_eq,
    ← (finTwoArrowEquiv Bool).symm.sum_comp]
  simp [Fintype.sum_prod_type, Matrix.cons_fin_one, Matrix.vecCons_const, Set.indicator_apply,
    add_div, ite_div]

/-- Under the parity law, each unit is on with probability `1/2`. -/
@[simp]
theorem parityLaw_real_setOf_eq_true (i : Fin 2) :
    parityLaw.real {x | x i = true} = 1 / 2 := by
  simp [parityLaw_real_apply]

/-- Under the parity law, the two units are almost surely equal. -/
theorem ae_eq_parityLaw (i j : Fin 2) : ∀ᵐ x ∂parityLaw, x i = x j := by
  rw [ae_iff, ← measureReal_eq_zero_iff, parityLaw_real_apply]
  simp

/-- **A hidden unit is needed for the parity law.** On two visible units, the visible law of every
machine without hidden units is at relative entropy at least `log 2` from the parity law. One
hidden unit suffices (`tendsto_klDiv_parityLaw_visibleLaw_parityMachine`). -/
theorem ofReal_log_two_le_klDiv_parityLaw_visibleLaw_of_isEmpty {κ : Type*} [Fintype κ]
    [IsEmpty κ] (θ : Params (Fin 2) κ) :
    ENNReal.ofReal (log 2) ≤ klDiv parityLaw (visibleLaw θ) := by
  -- The parity law charges only `00` and `11`.
  have hq (v : Fin 2 → Bool) (ha : v ≠ ![false, false]) (hb : v ≠ ![true, true]) :
      parityLaw.real {v} = 0 := by
    simp [parityLaw, measureReal_def, ha.symm, hb.symm]
  set a : Fin 2 → Bool := ![false, false]
  set b : Fin 2 → Bool := ![true, true]
  have hab : a ≠ b := fun h ↦ by simpa [a, b] using congrFun h 0
  -- Without hidden units the visible law is a product of Bernoulli laws, with parameters `x 0`
  -- and `x 1`.
  set x : Fin 2 → ℝ := fun j ↦ sigmoid (θ (Sum.inr (Sum.inl j)))
  have hp (v : Fin 2 → Bool) : (visibleLaw θ).real {v} = ∏ j, if v j then x j else 1 - x j := by
    rw [visibleLaw_eq_pi_of_forall_weight_eq_zero fun i ↦ isEmptyElim i,
      Probability.measureReal_pi_bernoulliMeasure_singleton]
    simp [x, unitInterval.coe_sigmoid]
  rw [klDiv_eq_ofReal_sum_log_singleton (absolutelyContinuous_of_forall_singleton_ne_zero
    fun v ↦ (visibleLaw_singleton_pos θ v).ne'),
    Finset.sum_eq_add_of_mem a b (Finset.mem_univ a) (Finset.mem_univ b) hab
      fun v _ hv ↦ by rw [hq v hv.1 hv.2, zero_mul]]
  refine ENNReal.ofReal_le_ofReal ?_
  -- With `A = p(00)` and `B = p(11)`, the sum is `-log 2 - log (A * B) / 2`, and
  -- `A * B = x 0 (1 - x 0) x 1 (1 - x 1) ≤ 1 / 16`.
  have hx (j : Fin 2) : 0 < x j ∧ x j < 1 := ⟨sigmoid_pos _, sigmoid_lt_one _⟩
  have hA : (visibleLaw θ).real {a} = (1 - x 0) * (1 - x 1) := by simp [hp, a]
  have hB : (visibleLaw θ).real {b} = x 0 * x 1 := by simp [hp, b]
  have hA0 : 0 < (1 - x 0) * (1 - x 1) := hA ▸ visibleLaw_real_singleton_pos θ a
  have hB0 : 0 < x 0 * x 1 := hB ▸ visibleLaw_real_singleton_pos θ b
  have hAB : (1 - x 0) * (1 - x 1) * (x 0 * x 1) ≤ 1 / 16 := by
    have h0 : x 0 * (1 - x 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (x 0 - 1 / 2)]
    have h1 : x 1 * (1 - x 1) ≤ 1 / 4 := by nlinarith [sq_nonneg (x 1 - 1 / 2)]
    have := mul_le_mul h0 h1 (mul_nonneg (hx 1).1.le (sub_pos.2 (hx 1).2).le) (by norm_num)
    nlinarith
  have hlog : log 4 ≤ log (2⁻¹ / ((1 - x 0) * (1 - x 1))) + log (2⁻¹ / (x 0 * x 1)) := by
    rw [← log_mul (by positivity) (by positivity)]
    refine log_le_log (by norm_num) ?_
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat]
  simp only [parityLaw_real_singleton, hA, hB, a, b, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, probReal_univ]
  linarith

/-- A machine with two visible units and one hidden unit whose visible laws approach the parity
law as `a → ∞`: both visible biases are `-a`, both weights `3 * a` and the hidden bias `-4 * a`. -/
def parityMachine (a : ℝ) : Params (Fin 2) Unit :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ 3 * a) (Sum.elim (fun _ ↦ -a) fun _ ↦ -4 * a))

/-- The weights of `parityMachine a` are `3 * a`. -/
@[simp]
theorem parityMachine_inl (a : ℝ) (p : Unit × Fin 2) : parityMachine a (Sum.inl p) = 3 * a := by
  simp [parityMachine]

/-- The visible biases of `parityMachine a` are `-a`. -/
@[simp]
theorem parityMachine_inr_inl (a : ℝ) (j : Fin 2) :
    parityMachine a (Sum.inr (Sum.inl j)) = -a := by
  simp [parityMachine]

/-- The hidden bias of `parityMachine a` is `-4 * a`. -/
@[simp]
theorem parityMachine_inr_inr (a : ℝ) (i : Unit) :
    parityMachine a (Sum.inr (Sum.inr i)) = -4 * a := by
  simp [parityMachine]

/-- The unnormalised visible masses of `parityMachine a` are `exp (-a s) + exp (a (2 s - 4))`,
where `s` is the number of visible units that are on: `1 + exp (-4 a)` at `00`,
`exp (-a) + exp (-2 a)` at `01` and `10`, and `exp (-2 a) + 1` at `11`. -/
theorem exp_neg_freeEnergy_parityMachine (a : ℝ) (v : Fin 2 → Bool) :
    exp (-freeEnergy (parityMachine a) v) =
      exp (-(a * ∑ j, bit v j)) + exp (a * (2 * ∑ j, bit v j - 4)) := by
  simp only [freeEnergy_def, hiddenField_def, parityMachine_inl, parityMachine_inr_inl,
    parityMachine_inr_inr, Fintype.sum_unique, ← Finset.mul_sum]
  rw [neg_sub, sub_neg_eq_add, exp_add, exp_log (by positivity), add_mul, one_mul, ← exp_add]
  congr 1 <;> congr 1 <;> ring

/-- As `a → ∞`, the unnormalised visible masses of `parityMachine a` tend to `1` at `00` and `11`
and to `0` at `01` and `10`, that is, to twice the parity law. -/
theorem tendsto_exp_neg_freeEnergy_parityMachine (v : Fin 2 → Bool) :
    Tendsto (fun a ↦ exp (-freeEnergy (parityMachine a) v)) atTop
      (𝓝 (2 * parityLaw.real {v})) := by
  -- For `c ≤ 0`, `exp (a * c)` tends to `1` if `c = 0` and to `0` otherwise.
  have hexp {c : ℝ} (hc : c ≤ 0) :
      Tendsto (fun a ↦ exp (a * c)) atTop (𝓝 (if c = 0 then 1 else 0)) := by
    rcases hc.lt_or_eq with hc | rfl
    · simp only [hc.ne, ↓reduceIte]
      exact tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hc)
    · simp
  set s := ∑ j, bit v j
  have hs : s = bit v 0 + bit v 1 := Fin.sum_univ_two _
  have hL : 2 * parityLaw.real {v} =
      (if -s = 0 then 1 else 0) + if 2 * s - 4 = 0 then 1 else 0 := by
    rw [parityLaw_real_singleton, hs, bit_def, bit_def]
    cases v 0 <;> cases v 1 <;> norm_num
  simp_rw [exp_neg_freeEnergy_parityMachine, ← mul_neg, hL]
  exact (hexp (by linarith [hs, bit_nonneg v 0, bit_nonneg v 1])).add
    (hexp (by linarith [hs, bit_le_one v 0, bit_le_one v 1]))

/-- As `a → ∞`, the visible laws of `parityMachine a` converge pointwise to the parity law. -/
theorem tendsto_visibleLaw_parityMachine_real_singleton (v : Fin 2 → Bool) :
    Tendsto (fun a ↦ (visibleLaw (parityMachine a)).real {v}) atTop
      (𝓝 (parityLaw.real {v})) := by
  have hsum : ∑ v', 2 * parityLaw.real {v'} = 2 := by
    rw [← Finset.mul_sum, sum_measureReal_singleton, Finset.coe_univ, probReal_univ, mul_one]
  have h := (tendsto_exp_neg_freeEnergy_parityMachine v).div
    (tendsto_finsetSum Finset.univ fun v' _ ↦ tendsto_exp_neg_freeEnergy_parityMachine v')
    (by rw [hsum]; exact two_ne_zero)
  rw [hsum, mul_div_cancel_left₀ _ two_ne_zero] at h
  simpa only [visibleLaw_eq_gibbs_freeEnergy, gibbs_real_singleton, one_mul, Pi.div_def] using h

/-- **One hidden unit suffices for the parity law.** As `a → ∞`, the relative entropy from the
parity law to the visible law of `parityMachine a`, a machine with two visible units and one
hidden unit, tends to `0`. Without hidden units it stays at least `log 2`
(`ofReal_log_two_le_klDiv_parityLaw_visibleLaw_of_isEmpty`), so on two visible units the
`2 ^ (2 - 1) - 1 = 1` hidden unit of `exists_klDiv_lt` cannot be dispensed with. -/
theorem tendsto_klDiv_parityLaw_visibleLaw_parityMachine :
    Tendsto (fun a ↦ klDiv parityLaw (visibleLaw (parityMachine a))) atTop (𝓝 0) :=
  tendsto_klDiv_zero_of_tendsto_measureReal_singleton
    tendsto_visibleLaw_parityMachine_real_singleton

/-! ### Boosting an edge with one more hidden unit -/

/-- **Boosting the edge `{00, 01}` with one more hidden unit.** Add to any machine `θ` with two
visible units a hidden unit with weights `-a` and `log (g true) - log (g false)` and bias
`log (g false)`, for `g` positive. As `a → ∞` the visible laws converge pointwise to the visible
law of `θ` multiplied by `1 + g false` at `00`, by `1 + g true` at `01` and by `1` at `10` and
`11`, and renormalised. -/
theorem tendsto_visibleLaw_addHidden_fin_two_real_singleton {κ : Type*} [Fintype κ]
    (θ : Params (Fin 2) κ) {g : Bool → ℝ} (hg : ∀ b, 0 < g b) (v : Fin 2 → Bool) :
    Tendsto (fun a ↦
      (visibleLaw (addHidden θ ![-a, log (g true) - log (g false)] (log (g false)))).real {v})
      atTop (𝓝 ((visibleLaw θ).real {v} * (if v 0 then 1 else 1 + g (v 1)) /
        ∑ v', (visibleLaw θ).real {v'} * (if v' 0 then 1 else 1 + g (v' 1)))) := by
  -- The factor `1 + exp (c + w · v)` of the new unit tends to `1 + g (v 1)` on the edge
  -- `{00, 01}` and to `1` off it.
  have hfac (v : Fin 2 → Bool) : Tendsto (fun a ↦ 1 + exp (log (g false) +
      ∑ j, ![-a, log (g true) - log (g false)] j * bit v j)) atTop
      (𝓝 (if v 0 then 1 else 1 + g (v 1))) := by
    set B := log (g false) + (log (g true) - log (g false)) * bit v 1
    have hB (a : ℝ) : log (g false) + ∑ j, ![-a, log (g true) - log (g false)] j * bit v j =
        B - a * bit v 0 := by
      simp only [B, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    simp_rw [hB]
    cases h0 : v 0
    · -- On the edge the exponent is `log (g (v 1))`.
      have hB' : exp B = g (v 1) := by cases h1 : v 1 <;> simp [B, h1, exp_log (hg _)]
      simp [bit_of_false h0, hB']
    · -- Off the edge the exponent tends to `-∞`.
      simpa [bit_of_true h0, sub_eq_add_neg, exp_add] using
        (tendsto_exp_neg_atTop_nhds_zero.const_mul (exp B)).const_add 1
  simp_rw [visibleLaw_addHidden_real_singleton]
  refine ((hfac v).const_mul _).div (tendsto_finsetSum _ fun v' _ ↦ (hfac v').const_mul _)
    (Finset.sum_pos (fun v' _ ↦ mul_pos (visibleLaw_real_singleton_pos θ v') ?_)
      Finset.univ_nonempty).ne'
  split_ifs <;> linarith [hg (v' 1)]

end TauCeti.RestrictedBoltzmannMachine
