/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Exchangeability.ConditionallyIID.CoinFlips
public import TauCeti.Probability.PolyaUrn.Limit
import TauCeti.Probability.Distributions.Dirichlet.Beta
import TauCeti.Probability.Distributions.Dirichlet.Marginal

/-!
# Pólya urns with two colours: coin flips with a Beta distributed bias

A Pólya urn with the two colours `true` and `false` and positive initial weights `a` is a sequence
of flips of a coin whose bias `Θ` has the law `Beta(a true, a false)`: the bias is the almost sure
limit of the proportion of `true`, and given `Θ` the draws are i.i.d. flips of a coin that shows
`true` with probability `Θ`. Conversely, flips of a coin with a `Beta(a true, a false)` distributed
bias form a Pólya urn. With the predictive rule `IsPolyaUrn.condExp_indicator_eq` this is the rule
of succession of Bayes and Laplace: after `k` heads in `n` flips, the next flip is a head with
conditional probability `(a true + k) / (a true + a false + n)`, which is `(k + 1) / (n + 2)` for a
uniform bias.

By `IsPolyaUrn.comp_surjective`, the results apply to every grouping of the colours of an urn into
two nonempty classes.

## Main results

* `TauCeti.Probability.isPolyaUrn_of_mixedIIDWith_coinKernel` and
  `TauCeti.Probability.isPolyaUrn_of_conditionallyIIDWith_coinKernel`: flips of a coin with a Beta
  distributed bias form a Pólya urn.
* `TauCeti.Probability.IsPolyaUrn.exists_tendsto_betaMeasure`: the proportion and the frequency of
  `true` converge almost surely to a random bias with a Beta law, given which the draws are i.i.d.
  coin flips.

## References

* R. Pemantle, *A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
  §2.1, Theorem 2.1, and §2.2, the paragraph after Lemma 2.5.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press,
  2019, §4.3.2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Finset Convexity ProbabilityTheory unitInterval
open scoped NNReal

namespace TauCeti.Probability

/-- The categorical law of a point `p` of the simplex on two colours is the law of a flip of a coin
with bias `t` exactly when `p` gives the colour `true` the weight `t`. -/
theorem categoricalMeasure_eq_coinKernel_iff {p : StdSimplex ℝ≥0 Bool} {t : I} :
    categoricalMeasure p = coinKernel t ↔ (p.weights true : ℝ) = t := by
  have htrue : categoricalMeasure p {true} = (coinKernel t : Measure Bool) {true} ↔
      (p.weights true : ℝ) = t := by
    rw [categoricalMeasure_singleton, coinKernel_apply_true, ENNReal.coe_inj, ← NNReal.coe_inj,
      coe_toNNReal]
  refine ⟨fun h => htrue.1 (by rw [h]), fun h => Measure.ext_of_singleton fun b => ?_⟩
  cases b with
  | true => exact htrue.2 h
  | false =>
    have hcompl : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton _),
      prob_compl_eq_one_sub (measurableSet_singleton _), htrue.2 h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Bool} {a : Bool → ℝ}

/-- **Coin flips with a Beta distributed bias form a Pólya urn.** If the measurable draws `X i` are,
on blocks, a mixture of i.i.d. flips of a coin with a random bias `Θ`, and `Θ` has law
`Beta(a true, a false)` with positive parameters, then `X` is the draw sequence of a Pólya urn with
initial weights `a`. -/
theorem isPolyaUrn_of_mixedIIDWith_coinKernel (ha : ∀ c, 0 < a c) (hX : ∀ i, Measurable (X i))
    {Θ : Ω → I} (hlaw : μ.map (fun ω => (Θ ω : ℝ)) = betaMeasure (a true) (a false))
    (h : MixedIIDWith μ X fun ω => coinKernel (Θ ω)) : IsPolyaUrn μ X a := by
  have hν := h.measurable_mixingRepresentative
  obtain ⟨p, hp, hpν⟩ := hν.exists_categoricalMeasure_eq
  have hpΘ (ω : Ω) : ((p ω).weights true : ℝ) = Θ ω :=
    categoricalMeasure_eq_coinKernel_iff.1 (hpν ω)
  have hΘ : Measurable fun ω => (Θ ω : ℝ) := by
    simp only [← hpΘ]
    exact measurable_coe_nnreal_real.comp <|
      (measurable_pi_apply true).comp (StdSimplex.measurable_toFun_comp_weights.comp hp)
  let _ : Unique {b : Bool // b ≠ false} := ⟨⟨⟨true, by decide⟩⟩, by decide⟩
  have hchart (ω : Ω) : (p ω).weightVector = dirichletChart false fun _ => (Θ ω : ℝ) := by
    ext b
    cases b with
    | true => rw [StdSimplex.weightVector_apply, hpΘ, dirichletChart_apply_of_ne _ _ (by decide)]
    | false =>
      have htotal := congrArg ((↑) : ℝ≥0 → ℝ) (p ω).total_of_fintype
      rw [Fintype.sum_bool, NNReal.coe_add, hpΘ, NNReal.coe_one] at htotal
      rw [StdSimplex.weightVector_apply, dirichletChart_apply_self, Fintype.sum_unique]
      linarith
  refine isPolyaUrn_of_mixedIIDWith (Θ := p) ha hX ?_ ?_
  · simp only [hchart]
    exact ((⟨hΘ.aemeasurable, hlaw⟩ : HasLaw (fun ω => (Θ ω : ℝ)) (betaMeasure (a true) (a false))
      μ).dirichletChart_betaMeasure_of_unique (i₀ := false) ha).map_eq
  · rwa [show (fun ω => ⟨categoricalMeasure (p ω), inferInstance⟩) = fun ω => coinKernel (Θ ω) from
      funext fun ω => Subtype.ext (hpν ω)]

/-- **The rule of succession.** If, given a random bias `Θ` with law `Beta(a true, a false)`, the
measurable draws `X i` are i.i.d. flips of a coin with bias `Θ`, then `X` is the draw sequence of a
Pólya urn with initial weights `a`. By `IsPolyaUrn.condExp_indicator_eq`, after `k` heads in `n`
flips the next flip is a head with conditional probability
`(a true + k) / (a true + a false + n)`. -/
theorem isPolyaUrn_of_conditionallyIIDWith_coinKernel (ha : ∀ c, 0 < a c)
    (hX : ∀ i, Measurable (X i)) {Θ : Ω → I}
    (hlaw : μ.map (fun ω => (Θ ω : ℝ)) = betaMeasure (a true) (a false))
    (hc : ConditionallyIIDWith μ X fun ω => coinKernel (Θ ω)) : IsPolyaUrn μ X a :=
  isPolyaUrn_of_mixedIIDWith_coinKernel ha hX hlaw (mixedIIDWith_of_conditionallyIIDWith hc)

/-- **The Beta limit of a two-colour Pólya urn.** The proportion and the frequency of `true`
converge almost surely to a random bias `Θ` with law `Beta(a true, a false)`, and given `Θ` the
draws are i.i.d. flips of a coin with bias `Θ`. -/
theorem IsPolyaUrn.exists_tendsto_betaMeasure (h : IsPolyaUrn μ X a) :
    ∃ Θ : Ω → I, Measurable Θ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => urnProportion a X true n ω) atTop (𝓝 (Θ ω : ℝ))) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (#{i ∈ range n | X i ω = true} : ℝ) / n) atTop
        (𝓝 (Θ ω : ℝ))) ∧
      μ.map (fun ω => (Θ ω : ℝ)) = betaMeasure (a true) (a false) ∧
      ConditionallyIIDWith μ X fun ω => coinKernel (Θ ω) := by
  obtain ⟨p, hp, hprop, hfreq, hlaw⟩ := h.exists_tendsto_dirichletMeasure
  let Θ : Ω → I := fun ω => ⟨(p ω).weights true, NNReal.coe_nonneg _,
    NNReal.coe_le_one.2 ((p ω).weights_apply_le_one true)⟩
  have hcoord : Measurable fun x : EuclideanSpace ℝ Bool => x true := by fun_prop
  refine ⟨Θ, ?_, hprop.mono fun ω hω => hω true, hfreq.mono fun ω hω => hω true, ?_, ?_⟩
  · exact (measurable_coe_nnreal_real.comp <| (measurable_pi_apply true).comp
      (StdSimplex.measurable_toFun_comp_weights.comp hp)).subtype_mk
  · have hw : Measurable fun ω => (p ω).weightVector := StdSimplex.measurable_weightVector.comp hp
    have hother : ∑ j with j ≠ true, a j = a false := by
      rw [show ({j | j ≠ true} : Finset Bool) = {false} by decide, sum_singleton]
    rw [← hother, ← map_eval_dirichletMeasure h.pos true, ← hlaw,
      Measure.map_map hcoord hw]
    simp only [Function.comp_def, StdSimplex.weightVector_apply, Θ]
  · have hc := h.conditionallyIIDWith_limit hp hprop
    rwa [show (fun ω => ⟨categoricalMeasure (p ω), inferInstance⟩) = fun ω => coinKernel (Θ ω) from
      funext fun ω => Subtype.ext (categoricalMeasure_eq_coinKernel_iff.2 rfl)] at hc

end TauCeti.Probability
