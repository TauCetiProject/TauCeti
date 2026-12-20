/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Topology.Sequences
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Combinatorics.Optimization.QuadraticBinary.Exp
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.RestrictedBoltzmannMachine.AddHidden

/-!
# Restricted Boltzmann machines: universal approximation

An edge of the cube `{0, 1}^ι` is a pair `{y, y'}` of configurations that differ at exactly one
unit `l`; equivalently, the set of configurations agreeing with `y` at every unit `j ≠ l`. This
file proves the theorem of Montúfar and Ay: a probability measure `q` on the visible
configurations that is concentrated on the union of `r` edges is approximated arbitrarily well in
relative entropy by visible laws of restricted Boltzmann machines with `r - 1` hidden units. As
the `2 ^ (m - 1)` edges in the direction of one unit cover the cube, `m` the number of visible
units, every law on the cube is approximated by machines with `2 ^ (m - 1) - 1` hidden units.

*One edge.* A machine whose weights all vanish has visible units independent of the hidden layer
and of one another, unit `j` being on with probability `sigmoid (b j)`; as `sigmoid` takes every
value in `(0, 1)`, these products approximate every product of Bernoulli laws, degenerate factors
included. A law concentrated on an edge is such a product: all its coordinates but the `l`-th are
almost surely constant.

*One more edge with one more hidden unit.* Adding a hidden unit with weights `a * (2 * y j - 1)`
to the units `j ≠ l` and a suitable affine dependence on unit `l` multiplies, as `a → ∞`, the
mass of a point `v` of the edge through `y` by `1 + g (v l)` and leaves every other mass
unchanged, before renormalisation. With the right `g`, the visible laws of the larger machines
converge to the mixture `(1 - t) * p + t * ν` of the visible law `p` of the smaller one and any law
`ν` on the edge. The mixture depends continuously on `p`, so the same holds when `p` is only a
limit of visible laws.

*Induction on the edges.* The law of total probability writes a law on `r + 1` edges as a mixture
of its conditional laws on the last edge and off it, the latter living on the other `r` edges.

Finally, on a finite space, relative entropy to `q` tends to `0` along measures whose point
masses converge to those of `q` (`TauCeti.tendsto_klDiv_zero_of_tendsto_measureReal_singleton`).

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
* `TauCeti.RestrictedBoltzmannMachine.exists_tendsto_visibleLaw_real_singleton_one_sub_mul_add_mul`:
  one more hidden unit mixes a law on an edge into a limit of visible laws.
* `TauCeti.RestrictedBoltzmannMachine.exists_klDiv_lt_of_ae_exists_forall_ne_eq`, with the
  pointwise form `exists_tendsto_visibleLaw_real_singleton_of_ae_exists_forall_ne_eq`: a law on
  `r` edges is approximated by machines with `r - 1` hidden units.
* `TauCeti.RestrictedBoltzmannMachine.exists_klDiv_lt`: every law on the cube is approximated by
  machines with `2 ^ (m - 1) - 1` hidden units.
* `TauCeti.RestrictedBoltzmannMachine.exists_klDiv_lt_of_ae_mem`: a law with `s` support points is
  approximated by machines with `s - 1` hidden units.
* `TauCeti.RestrictedBoltzmannMachine.ofReal_log_two_le_klDiv_visibleLaw_of_isEmpty`: on two
  visible units, machines without hidden units stay at relative entropy at least `log 2` from
  the law giving mass `1 / 2` to each of `00` and `11`.

## References

* G. Montúfar and N. Ay, *Refinements of universal approximation results for deep belief networks
  and restricted Boltzmann machines*, arXiv:1005.1593, version 2 (2010), Theorem 1 and its proof,
  pp. 4–7, and Corollary 2, p. 5.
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
`t j ∈ [0, 1]`, including the degenerate values `0` and `1`, some sequence of machines has
visible laws whose point masses converge to those of the product of the Bernoulli laws with
parameters `t j`. -/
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
This is the first step of Montúfar and Ay's proof. -/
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

/-! ### Mixing in a law on an edge with one more hidden unit -/

/-- The point masses of the visible laws of the machines with hidden units `κ`, as vectors indexed
by the visible configurations. Its closure is the set of pointwise limits of visible laws. -/
private def massSet (ι κ : Type*) [Fintype ι] [Fintype κ] : Set ((ι → Bool) → ℝ) :=
  Set.range fun θ : Params ι κ ↦ fun v ↦ (visibleLaw θ).real {v}

/-- A vector lies in the closure of `massSet ι κ` exactly when it is a pointwise limit of point
masses of visible laws of machines with hidden units `κ`. -/
private theorem mem_closure_massSet_iff {p : (ι → Bool) → ℝ} :
    p ∈ closure (massSet ι κ) ↔ ∃ θ : ℕ → Params ι κ,
      ∀ v, Tendsto (fun n ↦ (visibleLaw (θ n)).real {v}) atTop (𝓝 (p v)) := by
  simp only [mem_closure_iff_seq_limit, massSet, Set.mem_range, tendsto_pi_nhds]
  constructor
  · rintro ⟨x, hx, hlim⟩
    choose θ hθ using hx
    exact ⟨θ, fun v ↦ by simpa [← hθ] using hlim v⟩
  · rintro ⟨θ, hθ⟩
    exact ⟨_, fun n ↦ ⟨θ n, rfl⟩, hθ⟩

/-- Machines with more hidden units have more visible laws. -/
private theorem massSet_subset_of_card_le {κ' : Type*} [Fintype κ']
    (h : Fintype.card κ ≤ Fintype.card κ') : massSet ι κ ⊆ massSet ι κ' := by
  rintro _ ⟨θ, rfl⟩
  obtain ⟨θ', hθ'⟩ := exists_visibleLaw_eq_of_card_le h θ
  exact ⟨θ', by simp [hθ']⟩

/-- One more hidden unit, added to a fixed machine `θ`, approaches every mixture
`(1 - t) * visibleLaw θ + t * ν` with `t < 1` of its visible law and a law `ν` on an edge. -/
private theorem one_sub_mul_add_mul_mem_closure_massSet (θ : Params ι κ)
    {ν : Measure (ι → Bool)} [IsProbabilityMeasure ν] {y : ι → Bool} {l : ι}
    (hν : ∀ᵐ v ∂ν, ∀ j, j ≠ l → v j = y j) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
    (fun v ↦ (1 - t) * (visibleLaw θ).real {v} + t * ν.real {v}) ∈
      closure (massSet ι (Option κ)) := by
  classical
  set p : (ι → Bool) → ℝ := fun v ↦ (visibleLaw θ).real {v}
  have hp (v : ι → Bool) : 0 < p v := visibleLaw_real_singleton_pos θ v
  have hp1 : ∑ v, p v = 1 := by simp [p]
  have hν1 : ∑ v, ν.real {v} = 1 := by simp
  have ht : 0 < 1 - t := sub_pos.2 ht₁
  -- `ν` vanishes off the edge.
  have hν0 (v : ι → Bool) (hv : ¬∀ j, j ≠ l → v j = y j) : ν.real {v} = 0 := by
    simp [measureReal_def, measure_mono_null (Set.singleton_subset_iff.2 hv) (ae_iff.1 hν)]
  -- The new unit multiplies the mass `p v` of a point `v` of the edge by `1 + g (v l)`, chosen so
  -- that the added mass is `t / (1 - t) * ν {v}`; every other mass is unchanged.
  set g : Bool → ℝ := fun b ↦
    t * ν.real {Function.update y l b} / ((1 - t) * p (Function.update y l b))
  have hg (b : Bool) : 0 ≤ g b :=
    div_nonneg (mul_nonneg ht₀ measureReal_nonneg) (mul_nonneg ht.le (hp _).le)
  obtain ⟨w, c, hwc⟩ := exists_tendsto_exp_add_sum_mul_bit y l hg
  set L : (ι → Bool) → ℝ := fun v ↦ if ∀ j, j ≠ l → v j = y j then g (v l) else 0
  have hL (v : ι → Bool) : p v * L v = t / (1 - t) * ν.real {v} := by
    by_cases hv : ∀ j, j ≠ l → v j = y j
    · have hyv : Function.update y l (v l) = v := by
        funext j
        by_cases hj : j = l
        · subst hj
          simp
        · simp [hj, hv j hj]
      rw [show L v = g (v l) from ite_eq_left hv]
      simp only [g, hyv]
      field_simp [(hp v).ne']
    · simp [L, hv, hν0 v hv]
  have hZ : ∑ v, p v * (1 + L v) = 1 / (1 - t) := by
    simp only [mul_add, mul_one, hL, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hν1]
    field_simp
    ring
  have hwc' (v : ι → Bool) : Tendsto (fun n ↦ Real.exp (c n + ∑ j, w n j * bit v j)) atTop
      (𝓝 (L v)) := hwc v
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun n v ↦ (visibleLaw (addHidden θ (w n) (c n))).real {v})
    (tendsto_pi_nhds.2 fun v ↦ ?_) (Eventually.of_forall fun n ↦ ⟨_, rfl⟩)
  simp_rw [visibleLaw_addHidden_real_singleton]
  have hlim := (((hwc' v).const_add 1).const_mul (p v)).div
    (tendsto_finsetSum Finset.univ fun v' _ ↦ ((hwc' v').const_add 1).const_mul (p v'))
    (by rw [hZ]; positivity)
  convert hlim using 2
  rw [hZ, mul_add, mul_one, hL]
  field_simp
  ring

/-- Laws on one edge are limits of visible laws, whatever the hidden units. -/
private theorem mem_closure_massSet_of_ae_forall_ne_eq {q : Measure (ι → Bool)}
    [IsProbabilityMeasure q] {y : ι → Bool} {l : ι} (hq : ∀ᵐ v ∂q, ∀ j, j ≠ l → v j = y j) :
    (fun v ↦ q.real {v}) ∈ closure (massSet ι κ) :=
  mem_closure_massSet_iff.2 (exists_tendsto_visibleLaw_real_singleton_of_ae_forall_ne_eq hq)

/-- One more hidden unit approaches every mixture `(1 - t) * p + t * ν` of a limit `p` of visible
laws and a law `ν` on an edge. -/
private theorem one_sub_mul_add_mul_mem_closure_massSet_of_mem_closure {p : (ι → Bool) → ℝ}
    (hp : p ∈ closure (massSet ι κ)) {ν : Measure (ι → Bool)} [IsProbabilityMeasure ν]
    {y : ι → Bool} {l : ι} (hν : ∀ᵐ v ∂ν, ∀ j, j ≠ l → v j = y j) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) :
    (fun v ↦ (1 - t) * p v + t * ν.real {v}) ∈ closure (massSet ι (Option κ)) := by
  rcases ht₁.lt_or_eq with ht₁ | rfl
  · -- The mixture depends continuously on `p`, and is reached from every point of `massSet`.
    rw [← closure_closure (s := massSet ι (Option κ))]
    refine map_mem_closure (f := fun p v ↦ (1 - t) * p v + t * ν.real {v}) (by fun_prop) hp ?_
    rintro _ ⟨θ, rfl⟩
    exact one_sub_mul_add_mul_mem_closure_massSet θ hν ht₀ ht₁
  · simpa using mem_closure_massSet_of_ae_forall_ne_eq (κ := Option κ) hν

/-- **One more hidden unit mixes in a law on an edge.** If the visible laws of machines `θ n` with
hidden units `κ` converge pointwise to `p`, then for every probability measure `ν` concentrated on
an edge `{v | ∀ j ≠ l, v j = y j}` of the cube and every `t ∈ [0, 1]`, the visible laws of some
machines with hidden units `Option κ` converge pointwise to the mixture `(1 - t) * p + t * ν`. -/
theorem exists_tendsto_visibleLaw_real_singleton_one_sub_mul_add_mul {p : (ι → Bool) → ℝ}
    (hp : ∃ θ : ℕ → Params ι κ,
      ∀ v, Tendsto (fun n ↦ (visibleLaw (θ n)).real {v}) atTop (𝓝 (p v)))
    {ν : Measure (ι → Bool)} [IsProbabilityMeasure ν] {y : ι → Bool} {l : ι}
    (hν : ∀ᵐ v ∂ν, ∀ j, j ≠ l → v j = y j) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ θ : ℕ → Params ι (Option κ), ∀ v, Tendsto (fun n ↦ (visibleLaw (θ n)).real {v}) atTop
      (𝓝 ((1 - t) * p v + t * ν.real {v})) :=
  mem_closure_massSet_iff.1 <| one_sub_mul_add_mul_mem_closure_massSet_of_mem_closure
    (mem_closure_massSet_iff.2 hp) hν ht₀ ht₁

/-! ### Laws on several edges -/

/-- **Mixing back an edge.** If the conditional law of `q` off an edge `E` of the cube is a limit
of visible laws of machines with hidden units `κ`, then `q` is a limit of visible laws of machines
with hidden units `Option κ`. -/
private theorem mem_closure_massSet_of_mem_closure_cond_compl {q : Measure (ι → Bool)}
    [IsProbabilityMeasure q] {y : ι → Bool} {l : ι}
    (hq : (fun v ↦ q[|{v | ∀ j, j ≠ l → v j = y j}ᶜ].real {v}) ∈ closure (massSet ι κ)) :
    (fun v ↦ q.real {v}) ∈ closure (massSet ι (Option κ)) := by
  set E : Set (ι → Bool) := {v | ∀ j, j ≠ l → v j = y j}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  -- The law of total probability writes `q` as a mixture of its two conditional laws.
  have hdecomp (v : ι → Bool) :
      q.real {v} = (1 - q.real E) * q[|Eᶜ].real {v} + q.real E * q[|E].real {v} := by
    have h := congrArg ENNReal.toReal (cond_add_cond_compl_eq hE q (t := {v}))
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul] at h
    rw [← probReal_compl_eq_one_sub hE, measureReal_def, ← h]
    simp only [measureReal_def]
    ring
  by_cases hE0 : q E = 0
  · have hq_eq : (fun v ↦ q.real {v}) = fun v ↦ q[|Eᶜ].real {v} := by
      funext v
      simp [hdecomp v, measureReal_def, hE0]
    rw [hq_eq]
    exact closure_mono (massSet_subset_of_card_le (by simp)) hq
  · have := cond_isProbabilityMeasure hE0
    rw [funext hdecomp]
    exact one_sub_mul_add_mul_mem_closure_massSet_of_mem_closure hq (ae_cond_mem hE)
      measureReal_nonneg measureReal_le_one

/-- **Induction on the edges.** A law concentrated on the union of the edges indexed by a finite
set `s` is a limit of visible laws of machines with `n` hidden units as soon as `#s ≤ n + 1`. -/
private theorem mem_closure_massSet_of_ae_exists_mem {ρ : Type*} (y : ρ → ι → Bool) (l : ρ → ι)
    (s : Finset ρ) :
    ∀ n : ℕ, s.card ≤ n + 1 → ∀ (q : Measure (ι → Bool)) [IsProbabilityMeasure q],
      (∀ᵐ v ∂q, ∃ k ∈ s, ∀ j, j ≠ l k → v j = y k j) →
        (fun v ↦ q.real {v}) ∈ closure (massSet ι (Fin n)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n _ q _ hq
    obtain ⟨v, k, hk, -⟩ := hq.exists
    simp at hk
  | insert k s hk ih =>
    intro n hn q _ hq
    rw [Finset.card_insert_of_notMem hk] at hn
    set E : Set (ι → Bool) := {v | ∀ j, j ≠ l k → v j = y k j}
    have hE : MeasurableSet E := (Set.toFinite E).measurableSet
    -- If `q` is concentrated on the edge `E`, the case of one edge applies.
    by_cases hEc : q Eᶜ = 0
    · exact mem_closure_massSet_of_ae_forall_ne_eq
        ((measure_eq_zero_iff_ae_notMem.1 hEc).mono fun v hv ↦ by simpa [E] using hv)
    -- Otherwise `q` conditioned on the complement of `E` lives on the edges indexed by `s`.
    have := cond_isProbabilityMeasure hEc
    have hq' : ∀ᵐ v ∂q[|Eᶜ], ∃ k' ∈ s, ∀ j, j ≠ l k' → v j = y k' j := by
      filter_upwards [cond_absolutelyContinuous.ae_le hq, ae_cond_mem hE.compl] with v hv hvE
      obtain ⟨k', hk', hv'⟩ := hv
      rcases Finset.mem_insert.1 hk' with rfl | hk'
      · exact absurd hv' hvE
      · exact ⟨k', hk', hv'⟩
    -- So `s` is nonempty, and there is at least one hidden unit.
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := by
      rcases s.eq_empty_or_nonempty with rfl | hs
      · obtain ⟨v, k', hk', -⟩ := hq'.exists
        simp at hk'
      · exact Nat.exists_eq_add_one.2 (by have := hs.card_pos; omega)
    exact closure_mono (massSet_subset_of_card_le (by simp))
      (mem_closure_massSet_of_mem_closure_cond_compl (ih n (by omega) q[|Eᶜ] hq'))

/-- **Laws on `r` edges are limits of visible laws of machines with `r - 1` hidden units**
(Montúfar–Ay, Theorem 1). If a probability measure `q` on the visible configurations is
concentrated on the union of the edges `{v | ∀ j ≠ l k, v j = y k j}` of the cube, `k : ρ`, and
the hidden units `κ` satisfy `Fintype.card ρ ≤ Fintype.card κ + 1`, some sequence of machines
with hidden units `κ` has visible laws whose point masses converge to those of `q`. -/
theorem exists_tendsto_visibleLaw_real_singleton_of_ae_exists_forall_ne_eq {ρ : Type*}
    [Fintype ρ] {q : Measure (ι → Bool)} [IsProbabilityMeasure q] {y : ρ → ι → Bool}
    {l : ρ → ι} (hq : ∀ᵐ v ∂q, ∃ k, ∀ j, j ≠ l k → v j = y k j)
    (hκ : Fintype.card ρ ≤ Fintype.card κ + 1) :
    ∃ θ : ℕ → Params ι κ, ∀ v, Tendsto (fun n ↦ (visibleLaw (θ n)).real {v}) atTop
      (𝓝 (q.real {v})) := by
  classical
  refine mem_closure_massSet_iff.1 (closure_mono (massSet_subset_of_card_le
    (κ := Fin (Fintype.card κ)) (by simp)) ?_)
  exact mem_closure_massSet_of_ae_exists_mem y l Finset.univ _ (by simpa using hκ) q
    (hq.mono fun v ⟨k, hk⟩ ↦ ⟨k, Finset.mem_univ k, hk⟩)

/-- **Laws on `r` edges of the cube** (Montúfar–Ay, Theorem 1). A probability measure `q` on the
visible configurations concentrated on the union of `r = Fintype.card ρ` edges
`{v | ∀ j ≠ l k, v j = y k j}` of the cube is the visible law of a machine with `r - 1` hidden
units up to any positive relative entropy; more generally of a machine with any hidden units `κ`
such that `r ≤ Fintype.card κ + 1`. -/
theorem exists_klDiv_lt_of_ae_exists_forall_ne_eq {ρ : Type*} [Fintype ρ]
    {q : Measure (ι → Bool)} [IsProbabilityMeasure q] {y : ρ → ι → Bool} {l : ρ → ι}
    (hq : ∀ᵐ v ∂q, ∃ k, ∀ j, j ≠ l k → v j = y k j) (hκ : Fintype.card ρ ≤ Fintype.card κ + 1)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ θ : Params ι κ, klDiv q (visibleLaw θ) < ε := by
  obtain ⟨θ, hθ⟩ := exists_tendsto_visibleLaw_real_singleton_of_ae_exists_forall_ne_eq hq hκ
  obtain ⟨n, hn⟩ :=
    ((tendsto_klDiv_zero_of_tendsto_measureReal_singleton hθ).eventually (gt_mem_nhds hε)).exists
  exact ⟨θ n, hn⟩

/-- **Universal approximation** (Montúfar–Ay, Corollary 2). Every probability measure `q` on the
visible configurations is the visible law of a machine with `2 ^ (m - 1) - 1` hidden units,
`m = Fintype.card ι`, up to any positive relative entropy; more generally of a machine with any
hidden units `κ` such that `2 ^ (m - 1) ≤ Fintype.card κ + 1`. -/
theorem exists_klDiv_lt (q : Measure (ι → Bool)) [IsProbabilityMeasure q]
    (hκ : 2 ^ (Fintype.card ι - 1) ≤ Fintype.card κ + 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ θ : Params ι κ, klDiv q (visibleLaw θ) < ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨l⟩⟩
  · -- With no visible unit there is one configuration, so `q` is a visible law.
    have huniv (v : ι → Bool) : ({v} : Set (ι → Bool)) = Set.univ :=
      Set.eq_univ_of_forall fun w ↦ Subsingleton.elim w v
    have hq : visibleLaw (0 : Params ι κ) = q :=
      Measure.ext_of_measureReal_singleton fun v ↦ by simp [huniv v]
    exact ⟨0, by rwa [hq, klDiv_self]⟩
  · classical
    -- The `2 ^ (m - 1)` edges in the direction of the unit `l` cover the cube.
    refine exists_klDiv_lt_of_ae_exists_forall_ne_eq (q := q) (ρ := {j // j ≠ l} → Bool)
      (y := fun k j ↦ if h : j = l then false else k ⟨j, h⟩) (l := fun _ ↦ l)
      (ae_of_all _ fun v ↦ ⟨fun j ↦ v j, fun j hj ↦ by simp [hj]⟩) ?_ hε
    simpa [Fintype.card_subtype_compl] using hκ

/-- **Laws with few support points** (Le Roux–Bengio, Theorem 2.4, with `s - 1` hidden units in
place of their `s + 1`). A probability measure `q` on the visible configurations concentrated on a
finite set `S` of `s` configurations is the visible law of a machine up to any positive relative
entropy as soon as the hidden units `κ` satisfy `s ≤ Fintype.card κ + 1`. -/
theorem exists_klDiv_lt_of_ae_mem (q : Measure (ι → Bool)) [IsProbabilityMeasure q]
    {S : Finset (ι → Bool)} (hq : ∀ᵐ v ∂q, v ∈ S) (hκ : S.card ≤ Fintype.card κ + 1)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ θ : Params ι κ, klDiv q (visibleLaw θ) < ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨l⟩⟩
  · exact exists_klDiv_lt q (by simp) hε
  · -- Every configuration `v` lies on the edge through `v` in the direction of the unit `l`.
    exact exists_klDiv_lt_of_ae_exists_forall_ne_eq (q := q) (ρ := S) (y := (↑)) (l := fun _ ↦ l)
      (hq.mono fun v hv ↦ ⟨⟨v, hv⟩, fun _ _ ↦ rfl⟩) (by simpa using hκ) hε

/-! ### A hidden unit is needed for the parity law -/

/-- **A hidden unit is needed for the parity law.** On two visible units, the law giving mass
`1 / 2` to each of the configurations `00` and `11` is at relative entropy at least `log 2` from
the visible law of every machine without hidden units. This law is concentrated on two edges of
the cube, so it is approximated arbitrarily well by machines with one hidden unit
(`exists_klDiv_lt_of_ae_exists_forall_ne_eq`). -/
theorem ofReal_log_two_le_klDiv_visibleLaw_of_isEmpty [IsEmpty κ] (θ : Params (Fin 2) κ) :
    ENNReal.ofReal (Real.log 2) ≤ klDiv ((2⁻¹ : ℝ≥0∞) •
      (Measure.dirac ![false, false] + Measure.dirac ![true, true])) (visibleLaw θ) := by
  set a : Fin 2 → Bool := ![false, false]
  set b : Fin 2 → Bool := ![true, true]
  have hab : a ≠ b := fun h ↦ by simpa [a, b] using congrFun h 0
  set q : Measure (Fin 2 → Bool) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac a + Measure.dirac b)
  have : IsProbabilityMeasure q := ⟨by
    simp only [q, smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have hq (v : Fin 2 → Bool) :
      q.real {v} = (if v = a then 2⁻¹ else 0) + if v = b then 2⁻¹ else 0 := by
    by_cases hva : v = a <;> by_cases hvb : v = b <;>
      simp [q, measureReal_def, hva, hvb, hab, hab.symm, ENNReal.toReal_inv]
  -- Without hidden units the visible law is a product of Bernoulli laws.
  set x : Fin 2 → ℝ := fun j ↦ Real.sigmoid (θ (Sum.inr (Sum.inl j)))
  have hp (v : Fin 2 → Bool) : (visibleLaw θ).real {v} = ∏ j, if v j then x j else 1 - x j := by
    rw [visibleLaw_eq_pi_of_forall_weight_eq_zero fun i ↦ isEmptyElim i,
      Probability.measureReal_pi_bernoulliMeasure_singleton]
    simp [x, unitInterval.coe_sigmoid]
  rw [klDiv_eq_ofReal_sum_log_singleton (absolutelyContinuous_of_forall_singleton_ne_zero
    fun v ↦ (visibleLaw_singleton_pos θ v).ne'), probReal_univ, probReal_univ,
    add_sub_cancel_right,
    Finset.sum_eq_add_of_mem a b (Finset.mem_univ a) (Finset.mem_univ b) hab
      fun v _ hv ↦ by simp [hq, hv.1, hv.2]]
  refine ENNReal.ofReal_le_ofReal ?_
  -- With `A = p(00)` and `B = p(11)`, the sum is `-log 2 - log (A * B) / 2`, and
  -- `A * B = x 0 (1 - x 0) x 1 (1 - x 1) ≤ 1 / 16`.
  have hx (j : Fin 2) : 0 < x j ∧ x j < 1 := ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  have hA : (visibleLaw θ).real {a} = (1 - x 0) * (1 - x 1) := by simp [hp, a]
  have hB : (visibleLaw θ).real {b} = x 0 * x 1 := by simp [hp, b]
  have hA0 : 0 < (1 - x 0) * (1 - x 1) := hA ▸ visibleLaw_real_singleton_pos θ a
  have hB0 : 0 < x 0 * x 1 := hB ▸ visibleLaw_real_singleton_pos θ b
  have hAB : (1 - x 0) * (1 - x 1) * (x 0 * x 1) ≤ 1 / 16 := by
    have h0 : x 0 * (1 - x 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (x 0 - 1 / 2)]
    have h1 : x 1 * (1 - x 1) ≤ 1 / 4 := by nlinarith [sq_nonneg (x 1 - 1 / 2)]
    have := mul_le_mul h0 h1 (mul_nonneg (hx 1).1.le (sub_pos.2 (hx 1).2).le) (by norm_num)
    nlinarith
  have hlog : Real.log 4 ≤ Real.log (2⁻¹ / ((1 - x 0) * (1 - x 1))) +
      Real.log (2⁻¹ / (x 0 * x 1)) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by norm_num) ?_
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  simp only [hq, hA, hB, ↓reduceIte, hab, hab.symm, add_zero, zero_add]
  linarith

end TauCeti.RestrictedBoltzmannMachine
