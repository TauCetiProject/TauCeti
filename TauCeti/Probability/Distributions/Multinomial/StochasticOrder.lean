/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Multinomial.Poisson
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Stochastic comparison of multinomial laws

More trials give larger counts, so multinomial laws with fixed weights increase with the number of
trials in the stochastic order (`Convexity.StdSimplex.stochasticLE_multinomialMeasure`). Hence, for
an increasing event, that is an upper set of count vectors, the multinomial law of `n` trials can
be compared with independent Poisson counts of total rate `r`. The Poisson probability exceeds the
multinomial one by at most the probability that a Poisson variable of rate `r` is larger than `n`
(`Convexity.StdSimplex.pi_poissonMeasure_le_multinomialMeasure_add`), and falls below it by at most
the probability that this variable is smaller than `n`
(`Convexity.StdSimplex.multinomialMeasure_le_pi_poissonMeasure_add`).

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (6.B.1)–(6.B.4), for the
  stochastic order of random vectors.
* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Chapter 3 (Poisson sampling).
-/

public section

open Convexity MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal

namespace Convexity.StdSimplex

variable {ι : Type*} [Fintype ι]

/-- **Multinomial laws increase with the number of trials.** For fixed weights and `m ≤ n`, every
upper set of count vectors has at most as much mass for `m` trials as for `n` trials. -/
theorem stochasticLE_multinomialMeasure (p : StdSimplex ℝ≥0 ι) {m n : ℕ} (hmn : m ≤ n) :
    StochasticLE (multinomialMeasure m p) (multinomialMeasure n p) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  -- Count the first `m` and the first `n` terms of one infinite categorical sample.
  have hlaw (k : ℕ) := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ categoricalMeasure p)
    (X := fun _ ↦ id) fun _ ↦ measurable_id).hasLaw_card_filter_multinomialMeasure
      (fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ categoricalMeasure p) j).hasLaw)
      (Finset.range k)
  simp only [Finset.card_range] at hlaw
  rw [← (hlaw m).map_eq, ← (hlaw n).map_eq]
  exact stochasticLE_map_of_ae_le (hlaw m).aemeasurable (hlaw n).aemeasurable <|
    ae_of_all _ fun x i ↦ Finset.card_le_card <|
      Finset.filter_subset_filter _ (Finset.range_subset_range.2 hmn)

/-- The mass of an upper set for `m` trials is at most its mass for `n` trials, plus `1` in the case
`n < m`. -/
private theorem multinomialMeasure_le_add_indicator (p : StdSimplex ℝ≥0 ι) (m n : ℕ)
    {s : Set (ι → ℕ)} (hs : IsUpperSet s) :
    multinomialMeasure m p s ≤ multinomialMeasure n p s + (Set.Ioi n).indicator 1 m := by
  rcases le_or_gt m n with hm | hm
  · exact ((p.stochasticLE_multinomialMeasure hm).measure_le .of_discrete hs).trans le_self_add
  · have := isProbabilityMeasure_multinomialMeasure m p
    rw [Set.indicator_of_mem (Set.mem_Ioi.2 hm), Pi.one_apply]
    exact prob_le_one.trans le_add_self

/-- **Poisson lower bound for an increasing event.** For an upper set `s` of count vectors, the
mass of `s` under independent Poisson counts of rates `r * pᵢ` is at most its mass under the
multinomial law of `n` trials plus the probability that a Poisson variable of rate `r` is larger
than `n`. -/
theorem pi_poissonMeasure_le_multinomialMeasure_add (p : StdSimplex ℝ≥0 ι) (r : ℝ≥0) (n : ℕ)
    {s : Set (ι → ℕ)} (hs : IsUpperSet s) :
    Measure.pi (fun i ↦ poissonMeasure (r * p.weights i)) s ≤
      multinomialMeasure n p s + poissonMeasure r (Set.Ioi n) := by
  rw [← bind_poissonMeasure_multinomialMeasure, Measure.bind_apply .of_discrete .of_discrete]
  refine (lintegral_mono fun m ↦ multinomialMeasure_le_add_indicator p m n hs).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_one measurableSet_Ioi]

/-- **Poisson upper bound for an increasing event.** For an upper set `s` of count vectors, the
mass of `s` under the multinomial law of `n` trials is at most its mass under independent Poisson
counts of rates `r * pᵢ` plus the probability that a Poisson variable of rate `r` is smaller
than `n`. -/
theorem multinomialMeasure_le_pi_poissonMeasure_add (p : StdSimplex ℝ≥0 ι) (r : ℝ≥0) (n : ℕ)
    {s : Set (ι → ℕ)} (hs : IsUpperSet s) :
    multinomialMeasure n p s ≤
      Measure.pi (fun i ↦ poissonMeasure (r * p.weights i)) s + poissonMeasure r (Set.Iio n) := by
  rw [← bind_poissonMeasure_multinomialMeasure, Measure.bind_apply .of_discrete .of_discrete]
  calc multinomialMeasure n p s = ∫⁻ _, multinomialMeasure n p s ∂poissonMeasure r := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ m, (multinomialMeasure m p s + (Set.Iio n).indicator 1 m) ∂poissonMeasure r := by
        refine lintegral_mono fun m ↦ ?_
        simpa only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Iio, Pi.one_apply] using
          multinomialMeasure_le_add_indicator p n m hs
    _ = _ := by
        rw [lintegral_add_left .of_discrete, lintegral_indicator_one measurableSet_Iio]

end Convexity.StdSimplex
