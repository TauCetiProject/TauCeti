/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PolyaUrn.Basic
public import TauCeti.Probability.Distributions.DirichletMultinomial.Aggregation
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Data.Nat.Choose.Multinomial

/-!
# Pólya urns: the laws of the colour counts

For the draw sequence `X` of a Pólya urn with positive initial weights `a`, the vector of colour
counts `c ↦ #{i < n | X i = c}` among the first `n` draws has the Dirichlet-multinomial law
`dirichletMultinomialMeasure n a`, and the number of draws among the first `n` with colour in a
nonempty proper set `s` of colours has the beta-binomial law with parameters
`∑ c ∈ s, a c` and `∑ c ∈ sᶜ, a c`.

## Main results

* `TauCeti.Probability.measurable_counts`: the count vector of measurable draws is measurable.
* `IsPolyaUrn.map_counts_eq_dirichletMultinomialMeasure`: the count vector has the
  Dirichlet-multinomial law.
* `IsPolyaUrn.map_card_eq_betaBinomialMeasure`: a block count has the beta-binomial law.

## References

* R. Pemantle, *A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
  §2.2.
* N. L. Johnson, S. Kotz, N. Balakrishnan, *Discrete Multivariate Distributions*, Wiley,
  1997, Chapter 40.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}

omit [Fintype ι] in
/-- For a sequence of measurable draws `X i` with values in a measurable space with measurable
singletons, the vector of colour counts `c ↦ #{i < n | X i = c}` among the first `n` draws is
measurable. -/
theorem measurable_counts (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable fun ω c => #{i ∈ range n | X i ω = c} := by
  refine measurable_pi_iff.2 fun c => ?_
  simp only [card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hX i (measurableSet_singleton c)) measurable_const measurable_const

/-- The vector of colour counts `c ↦ #{i < n | X i = c}` among the first `n` draws of a Pólya urn
with initial weights `a` has the Dirichlet-multinomial law with `n` trials and parameters `a`. -/
theorem IsPolyaUrn.map_counts_eq_dirichletMultinomialMeasure [Nonempty ι]
    (h : IsPolyaUrn μ X a) (n : ℕ) :
    μ.map (fun ω c => #{i ∈ range n | X i ω = c}) = dirichletMultinomialMeasure n a := by
  have := h.isProbabilityMeasure
  have := isProbabilityMeasure_dirichletMultinomialMeasure h.pos n
  refine Measure.ext_of_measureReal_singleton fun k => ?_
  rw [map_measureReal_apply (measurable_counts h.measurable n) (measurableSet_singleton k),
    dirichletMultinomialMeasure_real_singleton_eq_ascPochhammer h.pos]
  have hpre : (fun ω c => #{i ∈ range n | X i ω = c}) ⁻¹' {k} =
      {ω | (fun i : Fin n => X i ω) ∈ ({w | ∀ c, #{i | w i = c} = k c} : Finset _)} := by
    have hcount (ω : Ω) (c : ι) : #{i ∈ range n | X i ω = c} = #{i : Fin n | X i ω = c} := by
      rw [card_filter, card_filter, sum_range]
    ext ω
    simp [funext_iff, hcount]
  rw [hpre, h.measureReal_prefix_mem, sum_congr rfl fun w hw => by
    rw [polyaWordProb_eq, Fintype.prod_congr _ _ fun c => by rw [(mem_filter.1 hw).2 c]],
    sum_const, card_filter_forall_card_filter_eq, nsmul_eq_mul]
  split_ifs <;> simp

/-- For a nonempty set `s` of colours with nonempty complement, the number of draws among the
first `n` draws of a Pólya urn with colour in `s` has the beta-binomial law
`BetaBin(n, ∑ c ∈ s, a c, ∑ c ∈ sᶜ, a c)`. Both conditions on `s` are needed: for `s = ∅` the
count is `0`, while the beta-binomial measure with a vanishing shape is the zero measure. -/
theorem IsPolyaUrn.map_card_eq_betaBinomialMeasure (h : IsPolyaUrn μ X a) (n : ℕ)
    {s : Finset ι} (hs : s.Nonempty) (hsc : sᶜ.Nonempty) :
    μ.map (fun ω => #{i ∈ range n | X i ω ∈ s}) =
      betaBinomialMeasure n (∑ c ∈ s, a c) (∑ c ∈ sᶜ, a c) := by
  have : Nonempty ι := hs.to_type
  have hblock : (fun ω => #{i ∈ range n | X i ω ∈ s}) =
      (fun k : ι → ℕ => ∑ c ∈ s, k c) ∘ fun ω c => #{i ∈ range n | X i ω = c} := by
    funext ω
    rw [Function.comp_apply, card_eq_sum_card_fiberwise (f := fun i => X i ω)
      (s := {i ∈ range n | X i ω ∈ s}) (t := s) fun i hi => (mem_filter.1 hi).2]
    refine sum_congr rfl fun c hc => congrArg card ?_
    rw [filter_filter]
    exact filter_congr fun i _ => ⟨fun hi => hi.2, fun hi => ⟨hi ▸ hc, hi⟩⟩
  rw [hblock, ← Measure.map_map (measurable_of_countable _) (measurable_counts h.measurable n),
    h.map_counts_eq_dirichletMultinomialMeasure, map_sum_dirichletMultinomialMeasure h.pos n hs hsc]

end TauCeti.Probability
