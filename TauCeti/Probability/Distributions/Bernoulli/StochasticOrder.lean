/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.StochasticOrder.UpperSets
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Bernoulli.Uniform
import TauCeti.Probability.ProductMeasure.Harris

/-!
# Stochastic order of Bernoulli laws

The Bernoulli law `Ber(a, b, p)` takes the value `a` with probability `p` and the value `b`
otherwise. If `b ≤ a`, it increases with `p` in the usual stochastic order. Finite products of
such laws are then ordered by `TauCeti.StochasticLE.pi`. In particular, the probability of an
increasing event under independent indicators is monotone in their success probabilities.
Moreover, two such events are positively correlated, by Harris's inequality. The corresponding
statements on the stochastic order for sums of independent indicators are
`TauCeti.Probability.stochasticLE_binomial` and those of
`TauCeti.Probability.Distributions.PoissonBinomial.StochasticOrder`.

## Main statements

* `TauCeti.Probability.stochasticLE_bernoulliMeasure`: `Ber(a, b, p) ≤st Ber(a, b, q)` for `b ≤ a`
  and `p ≤ q`.
* `TauCeti.Probability.monotone_measureReal_pi_bernoulliMeasure`: the probability of an increasing
  event under independent indicators is monotone in the success probabilities.
* `TauCeti.Probability.measureReal_pi_bernoulliMeasure_mul_le_of_isUpperSet`: Harris's
  inequality `P(U) P(V) ≤ P(U ∩ V)` for increasing events `U` and `V` of independent indicators.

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

variable {ι : Type*} [Fintype ι] {U V : Set (ι → Bool)}

/-- The probability of an increasing event under independent indicators is monotone in the success
probabilities. -/
theorem monotone_measureReal_pi_bernoulliMeasure (hU : IsUpperSet U) :
    Monotone fun q : ι → I ↦ (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real U :=
  fun _ _ h ↦ ENNReal.toReal_mono (measure_ne_top _ _) <|
    (StochasticLE.pi fun j ↦ stochasticLE_bernoulliMeasure Bool.false_lt_true.le (h j)).measure_le
      (Set.toFinite _).measurableSet hU

/-- **Harris's inequality for independent indicators.** Two increasing events `U` and `V` of
independent indicators are positively correlated: `P(U) P(V) ≤ P(U ∩ V)`. This is
`TauCeti.infinitePi_mul_le_of_isUpperSet` for indicators with values in `Bool` instead of `Prop`. -/
theorem measureReal_pi_bernoulliMeasure_mul_le_of_isUpperSet (q : ι → I) (hU : IsUpperSet U)
    (hV : IsUpperSet V) :
    (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real U *
        (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real V ≤
      (Measure.pi fun j ↦ bernoulliMeasure true false (q j)).real (U ∩ V) := by
  classical
  let φ : (ι → Prop) → ι → Bool := fun x j ↦ decide (x j)
  have hφ : Monotone φ := fun x y h j ↦ by simpa [φ, Bool.le_iff_imp] using h j
  have hmap : (Measure.pi fun j ↦ bernoulliMeasure True False (q j)).map φ =
      Measure.pi fun j ↦ bernoulliMeasure true false (q j) := by
    simpa [φ] using map_pi_bernoulliMeasure (fun _ ↦ True) (fun _ ↦ False) q
      (f := fun _ P ↦ decide P) fun _ ↦ measurable_of_finite _
  have hm (s : Set (ι → Bool)) : MeasurableSet s := (Set.toFinite s).measurableSet
  have hφm : Measurable φ := measurable_of_finite φ
  have h := infinitePi_mul_le_of_isUpperSet (fun j ↦ bernoulliMeasure True False (q j))
    (hφm (hm U)) (hφm (hm V)) (hU.preimage hφ) (hV.preimage hφ)
  rw [Measure.infinitePi_eq_pi, ← Set.preimage_inter, ← Measure.map_apply hφm (hm U),
    ← Measure.map_apply hφm (hm V), ← Measure.map_apply hφm (hm _), hmap] at h
  simpa only [measureReal_def, ENNReal.toReal_mul] using
    ENNReal.toReal_mono (measure_ne_top _ _) h

end TauCeti.Probability
