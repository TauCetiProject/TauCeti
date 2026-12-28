/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Gibbs.Basic
public import TauCeti.Probability.RestrictedBoltzmannMachine.Basic

import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Restricted Boltzmann machines: the joint, visible and hidden laws

The joint law of a restricted Boltzmann machine with parameters `θ` is the Gibbs law
`TauCeti.gibbs` of its energy at inverse temperature `1`: the pair of configurations `(v, h)` has
mass `exp (-E(v, h)) / Z`, where `Z = ∑ v', ∑ h', exp (-E(v', h'))`. Its images under the two
projections are the visible law and the hidden law. Every configuration has positive mass under
each of the three laws.

The conditional laws of one layer given the other, defined in
`TauCeti.Probability.RestrictedBoltzmannMachine.Basic` as products of Bernoulli laws, are the
disintegrations of the joint law: the joint law is the composition-product of the visible law
with the hidden kernel, and its image under the swap of coordinates is the composition-product of
the hidden law with the visible kernel. So, under the joint law, the hidden units are independent
given the visible configuration, unit `i` being on with probability
`sigmoid (hiddenField θ v i)`, and symmetrically. Summing the hidden layer out, the visible law
is the Gibbs law of the free energy, `p(v) ∝ exp (b ⬝ v) ∏ i, (1 + exp (hiddenField θ v i))`.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.jointLaw`: the joint law of the two layers.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw`, `TauCeti.RestrictedBoltzmannMachine.hiddenLaw`:
  its two marginals.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.jointLaw_real_singleton`,
  `TauCeti.RestrictedBoltzmannMachine.visibleLaw_real_singleton`,
  `TauCeti.RestrictedBoltzmannMachine.hiddenLaw_real_singleton`: the masses of points.
* `TauCeti.RestrictedBoltzmannMachine.jointLaw_singleton_pos`,
  `TauCeti.RestrictedBoltzmannMachine.visibleLaw_singleton_pos`,
  `TauCeti.RestrictedBoltzmannMachine.hiddenLaw_singleton_pos`: every point has positive mass.
* `TauCeti.RestrictedBoltzmannMachine.jointLaw_eq_compProd`: the joint law is
  `visibleLaw θ ⊗ₘ hiddenKernel θ`.
* `TauCeti.RestrictedBoltzmannMachine.map_swap_jointLaw_eq_compProd`: the image of the joint law
  under `Prod.swap` is `hiddenLaw θ ⊗ₘ visibleKernel θ`.
* `TauCeti.RestrictedBoltzmannMachine.hiddenKernel_eq_const_of_forall_weight_eq_zero`,
  `TauCeti.RestrictedBoltzmannMachine.visibleKernel_eq_const_of_forall_weight_eq_zero`: with all
  weights zero the two layers are independent, each conditional law being the marginal law.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_eq_gibbs_freeEnergy`: the visible law is the
  Gibbs law of the free energy.

## References

* A. Fischer and C. Igel, *Training restricted Boltzmann machines: an introduction*, Pattern
  Recognition **47** (2014), 25–39, eqs. (18)–(25).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The three laws -/

/-- The joint law of a restricted Boltzmann machine: the Gibbs law of the energy at inverse
temperature `1`, giving the pair `(v, h)` the mass `exp (-E(v, h)) / ∑ v', ∑ h', exp (-E(v', h'))`
(`TauCeti.RestrictedBoltzmannMachine.jointLaw_real_singleton`). -/
def jointLaw (θ : Params ι κ) : Measure ((ι → Bool) × (κ → Bool)) :=
  gibbs (Function.uncurry (energy θ)) 1

/-- The visible law of a restricted Boltzmann machine: the law of the visible configuration under
the joint law. -/
def visibleLaw (θ : Params ι κ) : Measure (ι → Bool) :=
  (jointLaw θ).map Prod.fst

/-- The hidden law of a restricted Boltzmann machine: the law of the hidden configuration under
the joint law. -/
def hiddenLaw (θ : Params ι κ) : Measure (κ → Bool) :=
  (jointLaw θ).map Prod.snd

theorem jointLaw_def (θ : Params ι κ) : jointLaw θ = gibbs (Function.uncurry (energy θ)) 1 :=
  (rfl)

theorem visibleLaw_def (θ : Params ι κ) : visibleLaw θ = (jointLaw θ).map Prod.fst :=
  (rfl)

theorem hiddenLaw_def (θ : Params ι κ) : hiddenLaw θ = (jointLaw θ).map Prod.snd :=
  (rfl)

instance (θ : Params ι κ) : IsProbabilityMeasure (jointLaw θ) := by
  rw [jointLaw_def]
  infer_instance

instance (θ : Params ι κ) : IsProbabilityMeasure (visibleLaw θ) := by
  rw [visibleLaw_def]
  infer_instance

instance (θ : Params ι κ) : IsProbabilityMeasure (hiddenLaw θ) := by
  rw [hiddenLaw_def]
  infer_instance

/-! ### Positivity -/

/-- Every pair of configurations has positive mass under the joint law. -/
theorem jointLaw_real_singleton_pos (θ : Params ι κ) (p : (ι → Bool) × (κ → Bool)) :
    0 < (jointLaw θ).real {p} :=
  gibbs_real_singleton_pos _ _ p

/-- Every pair of configurations has positive mass under the joint law. -/
theorem jointLaw_singleton_pos (θ : Params ι κ) (p : (ι → Bool) × (κ → Bool)) :
    0 < jointLaw θ {p} :=
  gibbs_singleton_pos _ _ p

/-- Every visible configuration has positive mass under the visible law. -/
theorem visibleLaw_singleton_pos (θ : Params ι κ) (v : ι → Bool) : 0 < visibleLaw θ {v} := by
  rw [visibleLaw_def, Measure.map_apply measurable_fst (measurableSet_singleton v)]
  exact (jointLaw_singleton_pos θ (v, fun _ ↦ false)).trans_le
    (measure_mono (Set.singleton_subset_iff.2 rfl))

/-- Every hidden configuration has positive mass under the hidden law. -/
theorem hiddenLaw_singleton_pos (θ : Params ι κ) (h : κ → Bool) : 0 < hiddenLaw θ {h} := by
  rw [hiddenLaw_def, Measure.map_apply measurable_snd (measurableSet_singleton h)]
  exact (jointLaw_singleton_pos θ (fun _ ↦ false, h)).trans_le
    (measure_mono (Set.singleton_subset_iff.2 rfl))

/-- Every visible configuration has positive mass under the visible law. -/
theorem visibleLaw_real_singleton_pos (θ : Params ι κ) (v : ι → Bool) :
    0 < (visibleLaw θ).real {v} :=
  ENNReal.toReal_pos (visibleLaw_singleton_pos θ v).ne' (measure_ne_top _ _)

/-- Every hidden configuration has positive mass under the hidden law. -/
theorem hiddenLaw_real_singleton_pos (θ : Params ι κ) (h : κ → Bool) :
    0 < (hiddenLaw θ).real {h} :=
  ENNReal.toReal_pos (hiddenLaw_singleton_pos θ h).ne' (measure_ne_top _ _)

/-! ### Masses of points -/

section Masses

variable [DecidableEq ι] [DecidableEq κ]

/-- The mass of a pair under the joint law is its Boltzmann weight divided by the partition
function: `p(v, h) = exp (-E(v, h)) / ∑ v', ∑ h', exp (-E(v', h'))`. -/
theorem jointLaw_real_singleton (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    (jointLaw θ).real {(v, h)} = exp (-energy θ v h) / ∑ v', ∑ h', exp (-energy θ v' h') := by
  rw [jointLaw_def, gibbs_real_singleton, Fintype.sum_prod_type]
  simp only [one_mul, Function.uncurry_apply_pair]

/-- The mass of a visible configuration under the visible law is its total Boltzmann weight
divided by the partition function: `p(v) = ∑ h, exp (-E(v, h)) / ∑ v', ∑ h', exp (-E(v', h'))`. -/
theorem visibleLaw_real_singleton (θ : Params ι κ) (v : ι → Bool) :
    (visibleLaw θ).real {v} =
      (∑ h, exp (-energy θ v h)) / ∑ v', ∑ h', exp (-energy θ v' h') := by
  rw [visibleLaw_def, Measure.map_fst_real_singleton]
  simp_rw [jointLaw_real_singleton, Finset.sum_div]

/-- The mass of a hidden configuration under the hidden law is its total Boltzmann weight
divided by the partition function: `p(h) = ∑ v, exp (-E(v, h)) / ∑ v', ∑ h', exp (-E(v', h'))`. -/
theorem hiddenLaw_real_singleton (θ : Params ι κ) (h : κ → Bool) :
    (hiddenLaw θ).real {h} =
      (∑ v, exp (-energy θ v h)) / ∑ v', ∑ h', exp (-energy θ v' h') := by
  rw [hiddenLaw_def, Measure.map_snd_real_singleton]
  simp_rw [jointLaw_real_singleton, Finset.sum_div]

end Masses

/-! ### Disintegration along the two layers -/

/-- The mass of a pair under the joint law is the visible mass of `v` times the conditional mass
of `h` given `v`: `p(v, h) = p(v) p(h | v)`. -/
private theorem jointLaw_real_singleton_eq_mul_hiddenKernel (θ : Params ι κ) (v : ι → Bool)
    (h : κ → Bool) :
    (jointLaw θ).real {(v, h)} = (visibleLaw θ).real {v} * (hiddenKernel θ v).real {h} := by
  classical
  have hZ : ∑ h', exp (-energy θ v h') ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ exp_pos _) Finset.univ_nonempty).ne'
  rw [jointLaw_real_singleton, visibleLaw_real_singleton, hiddenKernel_real_singleton_eq_exp_div]
  field_simp

/-- The mass of a pair under the joint law is the hidden mass of `h` times the conditional mass
of `v` given `h`: `p(v, h) = p(h) p(v | h)`. -/
private theorem jointLaw_real_singleton_eq_mul_visibleKernel (θ : Params ι κ) (v : ι → Bool)
    (h : κ → Bool) :
    (jointLaw θ).real {(v, h)} = (hiddenLaw θ).real {h} * (visibleKernel θ h).real {v} := by
  classical
  have hZ : ∑ v', exp (-energy θ v' h) ≠ 0 :=
    (Finset.sum_pos (fun _ _ ↦ exp_pos _) Finset.univ_nonempty).ne'
  rw [jointLaw_real_singleton, hiddenLaw_real_singleton, visibleKernel_real_singleton_eq_exp_div]
  field_simp

/-- **Conditional independence of the hidden units.** The joint law is the composition-product of
the visible law with the hidden kernel: given the visible configuration `v`, the hidden units are
independent, unit `i` being on with probability `sigmoid (hiddenField θ v i)`. -/
theorem jointLaw_eq_compProd (θ : Params ι κ) : jointLaw θ = visibleLaw θ ⊗ₘ hiddenKernel θ :=
  Measure.ext_of_measureReal_singleton fun ⟨v, h⟩ ↦ by
    rw [Measure.measureReal_compProd_singleton, jointLaw_real_singleton_eq_mul_hiddenKernel]

/-- The image of the joint law under the swap of coordinates gives the pair `(h, v)` the mass
that the joint law gives to `(v, h)`. -/
theorem map_swap_jointLaw_singleton (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    (jointLaw θ).map Prod.swap {(h, v)} = jointLaw θ {(v, h)} := by
  rw [Measure.map_apply measurable_swap (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Set.preimage_swap_prod, Set.singleton_prod_singleton]

/-- **Conditional independence of the visible units.** The image of the joint law under the swap
of coordinates is the composition-product of the hidden law with the visible kernel: given the
hidden configuration `h`, the visible units are independent, unit `j` being on with probability
`sigmoid (visibleField θ h j)`. -/
theorem map_swap_jointLaw_eq_compProd (θ : Params ι κ) :
    (jointLaw θ).map Prod.swap = hiddenLaw θ ⊗ₘ visibleKernel θ :=
  Measure.ext_of_measureReal_singleton fun ⟨h, v⟩ ↦ by
    rw [Measure.measureReal_compProd_singleton, measureReal_def, map_swap_jointLaw_singleton,
      ← measureReal_def, jointLaw_real_singleton_eq_mul_visibleKernel]

/-- The mass of a pair under the joint law is `p(v) p(h | v)`, as an extended real. -/
theorem jointLaw_singleton_eq_mul_hiddenKernel (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    jointLaw θ {(v, h)} = visibleLaw θ {v} * hiddenKernel θ v {h} := by
  rw [jointLaw_eq_compProd, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton v) (measurableSet_singleton h),
    lintegral_singleton, mul_comm]

/-- The mass of a pair under the joint law is `p(h) p(v | h)`, as an extended real. -/
theorem jointLaw_singleton_eq_mul_visibleKernel (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    jointLaw θ {(v, h)} = hiddenLaw θ {h} * visibleKernel θ h {v} := by
  rw [← map_swap_jointLaw_singleton, map_swap_jointLaw_eq_compProd, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton h) (measurableSet_singleton v),
    lintegral_singleton, mul_comm]

/-! ### Zero weights -/

/-- With all weights zero the hidden layer does not depend on the visible one: every row of the
hidden kernel is the hidden law. -/
theorem hiddenKernel_eq_const_of_forall_weight_eq_zero {θ : Params ι κ}
    (hθ : ∀ i j, θ (Sum.inl (i, j)) = 0) :
    hiddenKernel θ = Kernel.const _ (hiddenLaw θ) := by
  have hconst : hiddenKernel θ = Kernel.const _ (hiddenKernel θ fun _ ↦ false) := by
    ext1 v
    simp [hiddenKernel_apply, hiddenField_def, hθ]
  have hlaw : hiddenLaw θ = hiddenKernel θ fun _ ↦ false := by
    rw [hiddenLaw_def, ← Measure.snd, jointLaw_eq_compProd, Measure.snd_compProd]
    conv_lhs => rw [hconst]
    rw [Measure.const_comp, measure_univ, one_smul]
  rw [hconst, hlaw]

/-- With all weights zero the visible layer does not depend on the hidden one: every row of the
visible kernel is the visible law. -/
theorem visibleKernel_eq_const_of_forall_weight_eq_zero {θ : Params ι κ}
    (hθ : ∀ i j, θ (Sum.inl (i, j)) = 0) :
    visibleKernel θ = Kernel.const _ (visibleLaw θ) := by
  have hconst : visibleKernel θ = Kernel.const _ (visibleKernel θ fun _ ↦ false) := by
    ext1 h
    simp [visibleKernel_apply, visibleField_def, hθ]
  have hlaw : visibleLaw θ = visibleKernel θ fun _ ↦ false := by
    rw [visibleLaw_def, ← Measure.fst, ← Measure.snd_map_swap, map_swap_jointLaw_eq_compProd,
      Measure.snd_compProd]
    conv_lhs => rw [hconst]
    rw [Measure.const_comp, measure_univ, one_smul]
  rw [hconst, hlaw]

/-! ### The free energy -/

/-- **The visible law is the Gibbs law of the free energy**:
`p(v) = exp (-F(v)) / ∑ v', exp (-F(v'))`, that is,
`p(v) ∝ exp (b ⬝ v) ∏ i, (1 + exp (hiddenField θ v i))`. -/
theorem visibleLaw_eq_gibbs_freeEnergy (θ : Params ι κ) :
    visibleLaw θ = gibbs (freeEnergy θ) 1 :=
  Measure.ext_of_measureReal_singleton fun v ↦ by
    classical
    simp only [visibleLaw_real_singleton, gibbs_real_singleton, one_mul,
      sum_exp_neg_energy_eq_exp_neg_freeEnergy]

end TauCeti.RestrictedBoltzmannMachine
