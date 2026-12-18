/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Restricted Boltzmann machines: approximating a law on one edge of the cube

An edge of the cube `{0, 1}^ι` is a pair `{y, y'}` of configurations that differ at exactly one
unit `l`; equivalently, the set of configurations agreeing with `y` at every unit `j ≠ l`. This
file proves that every probability measure `q` on the visible configurations that is concentrated
on one edge is approximated arbitrarily well in relative entropy by visible laws of restricted
Boltzmann machines, whatever the hidden units (in particular with none). This is the case of one
edge, `r = 1`, of the edge-covering approximation theorem of Montúfar and Ay, and the base of its
induction on the number of edges.

The route is through products of Bernoulli laws. A machine whose weights all vanish has visible
units independent of the hidden layer and of one another, unit `j` being on with probability
`sigmoid (b j)`; as `sigmoid` takes every value in `(0, 1)`, these products approximate every
product of Bernoulli laws, degenerate factors included. A law concentrated on an edge is such a
product: all its coordinates but the `l`-th are almost surely constant. Finally, on a finite
space, relative entropy to `q` tends to `0` along measures whose point masses converge to those
of `q` (`TauCeti.tendsto_klDiv_zero_of_tendsto_measureReal_singleton`).

## Main results

* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_eq_pi_of_forall_weight_eq_zero`: with all
  weights zero, the visible law is the product of the Bernoulli laws with parameters
  `sigmoid (b j)`.
* `TauCeti.RestrictedBoltzmannMachine.exists_tendsto_visibleLaw_real_singleton_pi`: every product
  of Bernoulli laws on the visible units is a pointwise limit of visible laws.
* `TauCeti.RestrictedBoltzmannMachine.exists_tendsto_visibleLaw_real_singleton_of_ae_forall_ne_eq`:
  so is every law concentrated on one edge of the cube.
* `TauCeti.RestrictedBoltzmannMachine.exists_klDiv_lt_of_ae_forall_ne_eq`: such a law is the
  visible law of a machine up to any positive relative entropy.

## References

* G. Montúfar and N. Ay, *Refinements of universal approximation results for deep belief networks
  and restricted Boltzmann machines*, arXiv:1005.1593, version 2 (2010), Theorem 1 and its proof,
  pp. 4–7.
* N. Le Roux and Y. Bengio, *Representational power of restricted Boltzmann machines and deep
  belief networks*, Neural Computation **20** (2008), 1631–1649, Theorem 2.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter InformationTheory
open scoped ENNReal Topology

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A machine whose weights all vanish has independent visible units, unit `j` being on with
probability `sigmoid (b j)`: its visible law is the product of these Bernoulli laws. The hidden
units only rescale the weights `exp (-E(v, h))` by factors independent of `v`. -/
theorem visibleLaw_eq_pi_of_forall_weight_eq_zero {θ : Params ι κ}
    (hθ : ∀ i j, θ (Sum.inl (i, j)) = 0) :
    visibleLaw θ = Measure.pi fun j ↦
      bernoulliMeasure true false (unitInterval.sigmoid (θ (Sum.inr (Sum.inl j)))) := by
  have hker : visibleKernel θ = Kernel.const _ (Measure.pi fun j ↦
      bernoulliMeasure true false (unitInterval.sigmoid (θ (Sum.inr (Sum.inl j))))) := by
    ext1 h
    simp [visibleKernel_apply, visibleField_def, hθ]
  rw [visibleLaw_def, ← Measure.fst, ← Measure.snd_map_swap, map_swap_jointLaw_eq_compProd,
    Measure.snd_compProd, hker, Measure.const_comp, measure_univ, one_smul]

/-- **Products of Bernoulli laws are limits of visible laws.** For all success probabilities
`t j ∈ [0, 1]`, including the degenerate values `0` and `1`, some sequence of machines (with zero
weights) has visible laws whose point masses converge to those of the product of the Bernoulli
laws with parameters `t j`. -/
theorem exists_tendsto_visibleLaw_real_singleton_pi (t : ι → unitInterval) :
    ∃ θ : ℕ → Params ι κ, ∀ v, Tendsto (fun n ↦ (visibleLaw (θ n)).real {v}) atTop
      (𝓝 ((Measure.pi fun j ↦ bernoulliMeasure true false (t j)).real {v})) := by
  -- The parameters `s n j = (t j + 1 / (n + 1)) / (1 + 2 / (n + 1))` lie in `(0, 1)`, so they
  -- are values of `sigmoid`, and they tend to `t j`.
  set s : ℕ → ι → ℝ := fun n j ↦ ((t j : ℝ) + 1 / (n + 1)) / (1 + 2 * (1 / (n + 1))) with hs_def
  have hs (n : ℕ) (j : ι) : s n j ∈ Set.Ioo 0 1 := by
    have h0 : (0 : ℝ) ≤ t j := (t j).property.1
    have h1 : (t j : ℝ) ≤ 1 := (t j).property.2
    have hε : (0 : ℝ) < 1 / (n + 1) := by positivity
    constructor
    · positivity
    · rw [hs_def, div_lt_one (by positivity)]
      linarith
  choose b hb using fun n j ↦ (Real.range_sigmoid ▸ hs n j : s n j ∈ Set.range Real.sigmoid)
  -- The machines with zero weights, visible biases `b n` and hidden biases `0`.
  set θ : ℕ → Params ι κ := fun n ↦ WithLp.toLp 2 (Sum.elim 0 (Sum.elim (b n) 0)) with hθ
  refine ⟨θ, fun v ↦ ?_⟩
  have hlaw (n : ℕ) : (visibleLaw (θ n)).real {v} = ∏ j, if v j then s n j else 1 - s n j := by
    rw [visibleLaw_eq_pi_of_forall_weight_eq_zero fun _ _ ↦ by simp [hθ],
      Probability.measureReal_pi_bernoulliMeasure_singleton]
    simp [hθ, unitInterval.coe_sigmoid, hb]
  simp_rw [hlaw, Probability.measureReal_pi_bernoulliMeasure_singleton]
  have hε : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_finsetProd _ fun j _ ↦ ?_
  have hlim : Tendsto (fun n ↦ s n j) atTop (𝓝 (t j : ℝ)) := by
    have h := ((tendsto_const_nhds (x := (t j : ℝ))).add hε).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add (hε.const_mul 2)) (by norm_num)
    simpa [hs_def, Pi.div_def] using h
  cases v j
  · simpa using tendsto_const_nhds.sub hlim
  · simpa using hlim

/-- **Laws on one edge are limits of visible laws.** If a probability measure `q` on the visible
configurations is concentrated on the edge `{v | ∀ j ≠ l, v j = y j}` of the cube, some sequence of
machines, with any hidden units, has visible laws whose point masses converge to those of `q`.
The machines have zero weights, so they have the visible laws of machines without hidden units;
this is the first step of Montúfar and Ay's proof. -/
theorem exists_tendsto_visibleLaw_real_singleton_of_ae_forall_ne_eq {q : Measure (ι → Bool)}
    [IsProbabilityMeasure q] {y : ι → Bool} {l : ι} (hq : ∀ᵐ v ∂q, ∀ j, j ≠ l → v j = y j) :
    ∃ θ : ℕ → Params ι κ, ∀ v, Tendsto (fun n ↦ (visibleLaw (θ n)).real {v}) atTop
      (𝓝 (q.real {v})) := by
  rw [Probability.eq_pi_bernoulliMeasure_of_ae_forall_ne_eq hq]
  exact exists_tendsto_visibleLaw_real_singleton_pi _

/-- **One edge of the cube.** A probability measure `q` on the visible configurations that is
concentrated on one edge `{v | ∀ j ≠ l, v j = y j}` of the cube is the visible law of a machine
up to any positive relative entropy, whatever the hidden units, in particular with none. This is
the case `r = 1` of the theorem of Montúfar and Ay on laws supported in `r` edges, approximated
by machines with `r - 1` hidden units. -/
theorem exists_klDiv_lt_of_ae_forall_ne_eq {q : Measure (ι → Bool)} [IsProbabilityMeasure q]
    {y : ι → Bool} {l : ι} (hq : ∀ᵐ v ∂q, ∀ j, j ≠ l → v j = y j) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ θ : Params ι κ, klDiv q (visibleLaw θ) < ε := by
  obtain ⟨θ, hθ⟩ := exists_tendsto_visibleLaw_real_singleton_of_ae_forall_ne_eq (κ := κ) hq
  obtain ⟨n, hn⟩ :=
    ((tendsto_klDiv_zero_of_tendsto_measureReal_singleton hθ).eventually (gt_mem_nhds hε)).exists
  exact ⟨θ n, hn⟩

end TauCeti.RestrictedBoltzmannMachine
