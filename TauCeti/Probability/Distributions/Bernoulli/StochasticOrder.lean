/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Bernoulli.Uniform

/-!
# Stochastic order of Bernoulli laws

The Bernoulli law `Ber(a, b, p)` takes the value `a` with probability `p` and the value `b`
otherwise. If `b ≤ a`, it increases with `p` in the usual stochastic order. Finite products of
such laws are then ordered by `TauCeti.StochasticLE.pi`. In particular, the probability of an
increasing event under independent indicators is monotone in their success probabilities.
Moreover, such an event is positively correlated with the success of each indicator. The
corresponding statements for sums of independent indicators are
`TauCeti.Probability.stochasticLE_binomial` and those of
`TauCeti.Probability.Distributions.PoissonBinomial.StochasticOrder`.

## Main statements

* `TauCeti.Probability.stochasticLE_bernoulliMeasure`: `Ber(a, b, p) ≤st Ber(a, b, q)` for `b ≤ a`
  and `p ≤ q`.
* `TauCeti.Probability.monotone_measureReal_pi_bernoulliMeasure`: the probability of an increasing
  event under independent indicators is monotone in the success probabilities.
* `TauCeti.Probability.measureReal_pi_bernoulliMeasure_mul_le_measureReal_inter`:
  `P(U) P(xᵢ = true) ≤ P(U ∩ {xᵢ = true})` for an increasing event `U` of independent indicators.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, Section 1.A.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace TauCeti.Probability

/-- Raising the probability of the larger value increases a Bernoulli law in the usual stochastic
order. -/
theorem stochasticLE_bernoulliMeasure {α : Type*} [MeasurableSpace α] [Preorder α] {a b : α}
    (hab : b ≤ a) {p q : I} (hpq : p ≤ q) :
    StochasticLE (bernoulliMeasure a b p) (bernoulliMeasure a b q) := by
  have hm (r : I) : Measurable fun x : I ↦ if r < x then b else a :=
    .ite measurableSet_Ioi measurable_const measurable_const
  rw [← map_volume_ite_lt_eq_bernoulliMeasure, ← map_volume_ite_lt_eq_bernoulliMeasure]
  refine stochasticLE_map_of_ae_le (hm p).aemeasurable (hm q).aemeasurable (ae_of_all _ fun x ↦ ?_)
  split_ifs with h₁ h₂ h₂
  exacts [le_rfl, hab, absurd (hpq.trans_lt h₂) h₁, le_rfl]

variable {ι : Type*} [Fintype ι] {U : Set (ι → Bool)}

/-- The probability of an increasing event under independent indicators is monotone in the success
probabilities. -/
theorem monotone_measureReal_pi_bernoulliMeasure (hU : IsUpperSet U) :
    Monotone fun q : ι → I ↦ (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real U :=
  fun _ _ h ↦ ENNReal.toReal_mono (measure_ne_top _ _) <|
    (StochasticLE.pi fun j ↦ stochasticLE_bernoulliMeasure Bool.false_lt_true.le (h j)).measure_le
      (Set.toFinite _).measurableSet hU

/-- For independent indicators with success probabilities `q`, an increasing event `U` and the
success of the `i`-th indicator are positively correlated:
`P(U) P(xᵢ = true) ≤ P(U ∩ {xᵢ = true})`, where `P(xᵢ = true) = q i`. -/
theorem measureReal_pi_bernoulliMeasure_mul_le_measureReal_inter (q : ι → I) (i : ι)
    (hU : IsUpperSet U) :
    (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real U * q i ≤
      (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real (U ∩ {x | x i = true}) := by
  classical
  set P := fun j ↦ bernoulliMeasure true false (q j)
  have hmp := measurePreserving_update_prod_pi P i
  have hq : (P i).real {true} = q i := by simp [P]
  rw [← hq, ← measureReal_prod_prod,
    ← hmp.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  refine measureReal_mono ?_
  rintro ⟨x, b⟩ ⟨hx, rfl⟩
  exact ⟨hU (le_update_self_iff.2 (Bool.le_true _)) hx, by simp⟩

end TauCeti.Probability
