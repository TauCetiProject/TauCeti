/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

import TauCeti.Combinatorics.Optimization.QuadraticBinary.Exp
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Restricted Boltzmann machines: energy, free energy and the conditional laws

A restricted Boltzmann machine with visible units `ι` and hidden units `κ` has binary
configurations `v : ι → Bool` and `h : κ → Bool`, read as `{0, 1}` vectors through
`TauCeti.bit`, and the energy
`E(v, h) = -∑ i, ∑ j, W i j * h i * v j - ∑ j, b j * v j - ∑ i, c i * h i`,
with weights `W`, visible biases `b` and hidden biases `c`; there is no coupling inside a layer.
All parameters form one vector of the Euclidean space `Params ι κ` indexed by
`(κ × ι) ⊕ ι ⊕ κ`. The machine's joint law is proportional to `exp (-E(v, h))`.

Because the energy is affine in each layer separately, it can be written as
`-(∑ j, b j * v j) - ∑ i, h i * hiddenField θ v i`, where
`hiddenField θ v i = c i + ∑ j, W i j * v j` is the input of hidden unit `i`, and symmetrically
with `visibleField θ h j = b j + ∑ i, W i j * h i`. Hence, for a fixed visible configuration,
the weights `exp (-E(v, h))` factor over the hidden units, and normalising each factor shows that
the hidden units are independent given `v`, unit `i` being on with probability
`sigmoid (hiddenField θ v i)`; symmetrically for the visible units given `h`. This file defines
these two conditional laws as the kernels `hiddenKernel θ` and `visibleKernel θ` (products of
Bernoulli laws) and identifies their masses with the normalised weights,
`hiddenKernel θ v {h} = exp (-E(v, h)) / ∑ h', exp (-E(v, h'))` and symmetrically. Summing the
weights over the hidden layer gives the free energy:
`∑ h, exp (-E(v, h)) = exp (-freeEnergy θ v)`, with
`freeEnergy θ v = -∑ j, b j * v j - ∑ i, log (1 + exp (hiddenField θ v i))`.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.Params`: the parameter space.
* `TauCeti.RestrictedBoltzmannMachine.energy`: the energy of a pair of configurations.
* `TauCeti.RestrictedBoltzmannMachine.suffStat`: the sufficient statistic, with
  `energy θ v h = -⟪θ, suffStat v h⟫`.
* `TauCeti.RestrictedBoltzmannMachine.hiddenField`,
  `TauCeti.RestrictedBoltzmannMachine.visibleField`: the inputs of the units of one layer given
  the other layer.
* `TauCeti.RestrictedBoltzmannMachine.hiddenKernel`,
  `TauCeti.RestrictedBoltzmannMachine.visibleKernel`: the conditional laws of one layer given the
  other, as Markov kernels.
* `TauCeti.RestrictedBoltzmannMachine.freeEnergy`: the free energy of a visible configuration.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.energy_eq_neg_inner_suffStat`: the energy is linear in the
  parameters.
* `TauCeti.RestrictedBoltzmannMachine.hiddenKernel_real_singleton`,
  `TauCeti.RestrictedBoltzmannMachine.hiddenKernel_real_setOf_eq_true`: the mass of a hidden
  configuration is `∏ i, sigmoid (±hiddenField θ v i)`, and unit `i` is on with probability
  `sigmoid (hiddenField θ v i)`; similarly for `visibleKernel`.
* `TauCeti.RestrictedBoltzmannMachine.hiddenKernel_real_singleton_eq_exp_div`,
  `TauCeti.RestrictedBoltzmannMachine.visibleKernel_real_singleton_eq_exp_div`: the kernels are
  the normalised Boltzmann weights of one layer with the other layer fixed.
* `TauCeti.RestrictedBoltzmannMachine.sum_exp_neg_energy_eq_exp_neg_freeEnergy`: the hidden
  layer sums out to the free energy.

## References

* A. Fischer and C. Igel, *Training restricted Boltzmann machines: an introduction*, Pattern
  Recognition **47** (2014), 25–39, eqs. (18)–(25).
* N. Le Roux and Y. Bengio, *Representational power of restricted Boltzmann machines and deep
  belief networks*, Neural Computation **20** (2008), 1631–1649, §1.1.1.

Prior formalization: M. Cipollina, M. Karatarakis and F. Wiedijk, *Formalized Hopfield Networks
and Boltzmann Machines*, LPAR-26, EPiC Series in Computing **112** (2026), 250–270,
doi:10.29007/25fj, arXiv:2512.07766, with the Lean 4 repository `mkaratarakis/HNBM`. That
development treats fully connected Boltzmann machines; its parameter space
`Θ U = EuclideanSpace ℝ (U × U ⊕ U)` has the shape of `Params ι κ` here, a Euclidean space indexed
by a sum type of weights and biases.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

/-- The parameters of a restricted Boltzmann machine with visible units `ι` and hidden units `κ`:
the weight between hidden unit `i` and visible unit `j` is the coordinate `Sum.inl (i, j)`, the
bias of visible unit `j` is `Sum.inr (Sum.inl j)` and the bias of hidden unit `i` is
`Sum.inr (Sum.inr i)`. -/
abbrev Params (ι κ : Type*) : Type _ :=
  EuclideanSpace ℝ ((κ × ι) ⊕ ι ⊕ κ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The energy and the fields -/

/-- The energy `E(v, h) = -∑ i, ∑ j, W i j * h i * v j - ∑ j, b j * v j - ∑ i, c i * h i` of a
visible configuration `v` and a hidden configuration `h`. -/
def energy (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) : ℝ :=
  -(∑ i, ∑ j, θ (Sum.inl (i, j)) * bit h i * bit v j) - ∑ j, θ (Sum.inr (Sum.inl j)) * bit v j
    - ∑ i, θ (Sum.inr (Sum.inr i)) * bit h i

/-- The sufficient statistic of a pair of configurations: `h i * v j` at the weight
`Sum.inl (i, j)`, `v j` at the visible bias of `j` and `h i` at the hidden bias of `i`. -/
def suffStat (v : ι → Bool) (h : κ → Bool) : Params ι κ :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ bit h p.1 * bit v p.2) (Sum.elim (bit v) (bit h)))

/-- The input `c i + ∑ j, W i j * v j` of hidden unit `i` given the visible configuration `v`. -/
def hiddenField (θ : Params ι κ) (v : ι → Bool) (i : κ) : ℝ :=
  θ (Sum.inr (Sum.inr i)) + ∑ j, θ (Sum.inl (i, j)) * bit v j

/-- The input `b j + ∑ i, W i j * h i` of visible unit `j` given the hidden configuration `h`. -/
def visibleField (θ : Params ι κ) (h : κ → Bool) (j : ι) : ℝ :=
  θ (Sum.inr (Sum.inl j)) + ∑ i, θ (Sum.inl (i, j)) * bit h i

/-- The free energy `F(v) = -∑ j, b j * v j - ∑ i, log (1 + exp (hiddenField θ v i))` of a
visible configuration: `exp (-F(v))` is the total weight `∑ h, exp (-E(v, h))` of `v`
(`sum_exp_neg_energy_eq_exp_neg_freeEnergy`). -/
def freeEnergy (θ : Params ι κ) (v : ι → Bool) : ℝ :=
  -(∑ j, θ (Sum.inr (Sum.inl j)) * bit v j) - ∑ i, log (1 + exp (hiddenField θ v i))

theorem energy_def (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    energy θ v h = -(∑ i, ∑ j, θ (Sum.inl (i, j)) * bit h i * bit v j)
      - ∑ j, θ (Sum.inr (Sum.inl j)) * bit v j - ∑ i, θ (Sum.inr (Sum.inr i)) * bit h i :=
  (rfl)

omit [Fintype κ] in
theorem hiddenField_def (θ : Params ι κ) (v : ι → Bool) (i : κ) :
    hiddenField θ v i = θ (Sum.inr (Sum.inr i)) + ∑ j, θ (Sum.inl (i, j)) * bit v j :=
  (rfl)

omit [Fintype ι] in
theorem visibleField_def (θ : Params ι κ) (h : κ → Bool) (j : ι) :
    visibleField θ h j = θ (Sum.inr (Sum.inl j)) + ∑ i, θ (Sum.inl (i, j)) * bit h i :=
  (rfl)

theorem freeEnergy_def (θ : Params ι κ) (v : ι → Bool) :
    freeEnergy θ v =
      -(∑ j, θ (Sum.inr (Sum.inl j)) * bit v j) - ∑ i, log (1 + exp (hiddenField θ v i)) :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem suffStat_inl (v : ι → Bool) (h : κ → Bool) (i : κ) (j : ι) :
    suffStat v h (Sum.inl (i, j)) = bit h i * bit v j :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem suffStat_inr_inl (v : ι → Bool) (h : κ → Bool) (j : ι) :
    suffStat v h (Sum.inr (Sum.inl j)) = bit v j :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem suffStat_inr_inr (v : ι → Bool) (h : κ → Bool) (i : κ) :
    suffStat v h (Sum.inr (Sum.inr i)) = bit h i :=
  (rfl)

/-- The energy is minus the inner product of the parameters with the sufficient statistic, so
the Boltzmann weight `exp (-E(v, h))` is `exp ⟪θ, suffStat v h⟫`, exponential-linear in the
parameters. -/
theorem energy_eq_neg_inner_suffStat (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    energy θ v h = -inner ℝ θ (suffStat v h) := by
  simp only [energy_def, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
    suffStat_inl, suffStat_inr_inl, suffStat_inr_inr, RCLike.inner_apply, conj_trivial]
  simp only [mul_assoc, mul_comm]
  ring

/-- With the visible configuration fixed, the energy is affine in the hidden units, with
coefficients the hidden fields. -/
theorem energy_eq_sub_sum_bit_mul_hiddenField (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    energy θ v h =
      -(∑ j, θ (Sum.inr (Sum.inl j)) * bit v j) - ∑ i, bit h i * hiddenField θ v i := by
  simp only [energy_def, hiddenField_def, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_comm, mul_left_comm]
  ring

/-- With the hidden configuration fixed, the energy is affine in the visible units, with
coefficients the visible fields. -/
theorem energy_eq_sub_sum_bit_mul_visibleField (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    energy θ v h =
      -(∑ i, θ (Sum.inr (Sum.inr i)) * bit h i) - ∑ j, bit v j * visibleField θ h j := by
  simp only [energy_def, visibleField_def, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ θ (Sum.inl (i, j)) * bit h i * bit v j)]
  simp only [mul_comm]
  ring

omit [Fintype ι] in
/-- Switching on a hidden unit `i` that is off adds the weight `W i j` to the field of every
visible unit `j`. -/
theorem visibleField_update_true [DecidableEq κ] (θ : Params ι κ) {h : κ → Bool} {i : κ}
    (hi : h i = false) (j : ι) :
    visibleField θ (Function.update h i true) j = visibleField θ h j + θ (Sum.inl (i, j)) := by
  have hbit (k : κ) : bit (Function.update h i true) k = bit h k + if k = i then 1 else 0 := by
    rcases eq_or_ne k i with rfl | hk
    · simp [hi]
    · simp [bit_def, hk]
  simp only [visibleField_def, hbit, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_assoc]

/-! ### Summing out one layer -/

/-- Summing the Boltzmann weights over the hidden layer: `∑ h, exp (-E(v, h))` is
`exp (∑ j, b j * v j)` times `∏ i, (1 + exp (hiddenField θ v i))`. -/
theorem sum_exp_neg_energy_eq_mul_prod_hiddenField [DecidableEq κ] (θ : Params ι κ)
    (v : ι → Bool) :
    ∑ h, exp (-energy θ v h) =
      exp (∑ j, θ (Sum.inr (Sum.inl j)) * bit v j) * ∏ i, (1 + exp (hiddenField θ v i)) := by
  simp_rw [energy_eq_sub_sum_bit_mul_hiddenField, neg_sub, sub_neg_eq_add, exp_add,
    ← Finset.sum_mul, ← sum_exp_sum_bit_mul, mul_comm]

/-- Summing the Boltzmann weights over the visible layer: `∑ v, exp (-E(v, h))` is
`exp (∑ i, c i * h i)` times `∏ j, (1 + exp (visibleField θ h j))`. -/
theorem sum_exp_neg_energy_eq_mul_prod_visibleField [DecidableEq ι] (θ : Params ι κ)
    (h : κ → Bool) :
    ∑ v, exp (-energy θ v h) =
      exp (∑ i, θ (Sum.inr (Sum.inr i)) * bit h i) * ∏ j, (1 + exp (visibleField θ h j)) := by
  simp_rw [energy_eq_sub_sum_bit_mul_visibleField, neg_sub, sub_neg_eq_add, exp_add,
    ← Finset.sum_mul, ← sum_exp_sum_bit_mul, mul_comm]

/-- The hidden layer sums out to the free energy: `∑ h, exp (-E(v, h)) = exp (-F(v))`. -/
theorem sum_exp_neg_energy_eq_exp_neg_freeEnergy [DecidableEq κ] (θ : Params ι κ)
    (v : ι → Bool) :
    ∑ h, exp (-energy θ v h) = exp (-freeEnergy θ v) := by
  have hprod :
      ∏ i, (1 + exp (hiddenField θ v i)) = exp (∑ i, log (1 + exp (hiddenField θ v i))) := by
    rw [exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ (exp_log (by positivity)).symm
  rw [sum_exp_neg_energy_eq_mul_prod_hiddenField, hprod, ← exp_add, freeEnergy_def]
  congr 1
  ring

/-! ### The conditional laws -/

/-- The conditional law of the hidden layer given the visible configuration `v`: the hidden units
are independent, unit `i` being on with probability `sigmoid (hiddenField θ v i)`. -/
def hiddenKernel (θ : Params ι κ) : Kernel (ι → Bool) (κ → Bool) :=
  Kernel.ofFunOfCountable fun v ↦
    Measure.pi fun i ↦ bernoulliMeasure true false (unitInterval.sigmoid (hiddenField θ v i))

/-- The conditional law of the visible layer given the hidden configuration `h`: the visible
units are independent, unit `j` being on with probability `sigmoid (visibleField θ h j)`. -/
def visibleKernel (θ : Params ι κ) : Kernel (κ → Bool) (ι → Bool) :=
  Kernel.ofFunOfCountable fun h ↦
    Measure.pi fun j ↦ bernoulliMeasure true false (unitInterval.sigmoid (visibleField θ h j))

theorem hiddenKernel_apply (θ : Params ι κ) (v : ι → Bool) :
    hiddenKernel θ v =
      Measure.pi fun i ↦ bernoulliMeasure true false (unitInterval.sigmoid (hiddenField θ v i)) :=
  (rfl)

theorem visibleKernel_apply (θ : Params ι κ) (h : κ → Bool) :
    visibleKernel θ h =
      Measure.pi fun j ↦ bernoulliMeasure true false (unitInterval.sigmoid (visibleField θ h j)) :=
  (rfl)

instance (θ : Params ι κ) : IsMarkovKernel (hiddenKernel θ) :=
  ⟨fun v ↦ by rw [hiddenKernel_apply]; infer_instance⟩

instance (θ : Params ι κ) : IsMarkovKernel (visibleKernel θ) :=
  ⟨fun h ↦ by rw [visibleKernel_apply]; infer_instance⟩

/-- Given `v`, the hidden configuration `h` has probability
`∏ i, sigmoid (±hiddenField θ v i)`, with sign `+` where `h i` is true. -/
theorem hiddenKernel_real_singleton (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    (hiddenKernel θ v).real {h} =
      ∏ i, sigmoid (if h i then hiddenField θ v i else -hiddenField θ v i) := by
  simp only [measureReal_def, hiddenKernel_apply, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦
    Probability.measureReal_bernoulliMeasure_sigmoid_singleton _ _

/-- Given `h`, the visible configuration `v` has probability
`∏ j, sigmoid (±visibleField θ h j)`, with sign `+` where `v j` is true. -/
theorem visibleKernel_real_singleton (θ : Params ι κ) (h : κ → Bool) (v : ι → Bool) :
    (visibleKernel θ h).real {v} =
      ∏ j, sigmoid (if v j then visibleField θ h j else -visibleField θ h j) := by
  simp only [measureReal_def, visibleKernel_apply, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ ↦
    Probability.measureReal_bernoulliMeasure_sigmoid_singleton _ _

/-- Given `v`, every hidden configuration has positive conditional probability. -/
theorem hiddenKernel_real_singleton_pos (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    0 < (hiddenKernel θ v).real {h} := by
  rw [hiddenKernel_real_singleton]
  exact Finset.prod_pos fun i _ ↦ sigmoid_pos _

/-- Given `h`, every visible configuration has positive conditional probability. -/
theorem visibleKernel_real_singleton_pos (θ : Params ι κ) (h : κ → Bool) (v : ι → Bool) :
    0 < (visibleKernel θ h).real {v} := by
  rw [visibleKernel_real_singleton]
  exact Finset.prod_pos fun j _ ↦ sigmoid_pos _

/-- Given `v`, every hidden configuration has positive conditional probability. -/
theorem hiddenKernel_singleton_pos (θ : Params ι κ) (v : ι → Bool) (h : κ → Bool) :
    0 < hiddenKernel θ v {h} :=
  (ENNReal.toReal_pos_iff.1 (hiddenKernel_real_singleton_pos θ v h)).1

/-- Given `h`, every visible configuration has positive conditional probability. -/
theorem visibleKernel_singleton_pos (θ : Params ι κ) (h : κ → Bool) (v : ι → Bool) :
    0 < visibleKernel θ h {v} :=
  (ENNReal.toReal_pos_iff.1 (visibleKernel_real_singleton_pos θ h v)).1

/-- Given `v`, hidden unit `i` is on with probability `sigmoid (hiddenField θ v i)`. -/
theorem hiddenKernel_real_setOf_eq_true (θ : Params ι κ) (v : ι → Bool) (i : κ) :
    (hiddenKernel θ v).real {h | h i = true} = sigmoid (hiddenField θ v i) := by
  rw [hiddenKernel_apply, Probability.measureReal_pi_bernoulliMeasure_eval_eq_true]
  simp [unitInterval.sigmoid]

/-- Given `h`, visible unit `j` is on with probability `sigmoid (visibleField θ h j)`. -/
theorem visibleKernel_real_setOf_eq_true (θ : Params ι κ) (h : κ → Bool) (j : ι) :
    (visibleKernel θ h).real {v | v j = true} = sigmoid (visibleField θ h j) := by
  rw [visibleKernel_apply, Probability.measureReal_pi_bernoulliMeasure_eval_eq_true]
  simp [unitInterval.sigmoid]

/-- The conditional law of the hidden layer is the normalised Boltzmann weight with `v` fixed:
`hiddenKernel θ v {h} = exp (-E(v, h)) / ∑ h', exp (-E(v, h'))`. -/
theorem hiddenKernel_real_singleton_eq_exp_div [DecidableEq κ] (θ : Params ι κ) (v : ι → Bool)
    (h : κ → Bool) :
    (hiddenKernel θ v).real {h} = exp (-energy θ v h) / ∑ h', exp (-energy θ v h') := by
  rw [hiddenKernel_real_singleton, prod_sigmoid_ite_eq_exp_div,
    sum_exp_neg_energy_eq_mul_prod_hiddenField, energy_eq_sub_sum_bit_mul_hiddenField]
  have : ∏ i, (1 + exp (hiddenField θ v i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ by positivity
  rw [neg_sub, sub_neg_eq_add, exp_add]
  field_simp

/-- The conditional law of the visible layer is the normalised Boltzmann weight with `h` fixed:
`visibleKernel θ h {v} = exp (-E(v, h)) / ∑ v', exp (-E(v', h))`. -/
theorem visibleKernel_real_singleton_eq_exp_div [DecidableEq ι] (θ : Params ι κ) (h : κ → Bool)
    (v : ι → Bool) :
    (visibleKernel θ h).real {v} = exp (-energy θ v h) / ∑ v', exp (-energy θ v' h) := by
  rw [visibleKernel_real_singleton, prod_sigmoid_ite_eq_exp_div,
    sum_exp_neg_energy_eq_mul_prod_visibleField, energy_eq_sub_sum_bit_mul_visibleField]
  have : ∏ j, (1 + exp (visibleField θ h j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ ↦ by positivity
  rw [neg_sub, sub_neg_eq_add, exp_add]
  field_simp

end TauCeti.RestrictedBoltzmannMachine
