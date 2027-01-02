/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Exchangeability.Basic
import TauCeti.MeasureTheory.Measure.Bool.Basic
import TauCeti.Probability.DeFinetti.Theorem

/-!
# De Finetti's theorem for indicators

The joint law of finitely many members of an exchangeable sequence of indicators is a mixture of
laws of independent indicators with a common success probability `q`, and the random variable `q`
can be chosen for all finite selections at once. This is de Finetti's original theorem, obtained
here from the mixture form `TauCeti.Probability.exchangeable_iff_mixedIID` for standard Borel
spaces, since a probability measure on `Bool` is a Bernoulli law.

## Main statements

* `TauCeti.Probability.Exchangeable.exists_map_eq_bind_pi_bernoulliMeasure`: the mixture
  representation of the finite-dimensional laws of an exchangeable sequence of indicators.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace TauCeti.Probability

/-- **De Finetti's theorem for indicators.** For an exchangeable sequence `X₀, X₁, …` of indicators
there is a random success probability `q` such that the joint law of any finitely many distinct
members is the mixture over `q` of the laws of independent indicators with success probability `q`.
The same mixing representative `q` serves for every selection. This is an identity between
unconditional laws. -/
theorem Exchangeable.exists_map_eq_bind_pi_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → Bool} (hX : Exchangeable μ X)
    (hXm : ∀ n, AEMeasurable (X n) μ) :
    ∃ q : Ω → I, Measurable q ∧ ∀ (n : ℕ) (k : Fin n → ℕ), Function.Injective k →
      (μ.map fun ω i ↦ X (k i) ω) =
        μ.bind fun ω ↦ Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false (q ω) := by
  obtain ⟨ν, hν⟩ := ((exchangeable_iff_mixedIID hXm).mp hX).exists_mixingRepresentative
  refine ⟨fun ω ↦ ⟨(ν ω : Measure Bool).real {true}, measureReal_nonneg, measureReal_le_one⟩,
    ((Measure.measurable_coe (measurableSet_singleton true)).comp
      (measurable_subtypeVal.comp hν.measurable_mixingRepresentative)).ennreal_toReal.subtype_mk,
    fun n k hk ↦ ?_⟩
  rw [← blockLaw_def, hν.blockLaw_eq_mixture k hk]
  congr 1
  funext ω
  rw [ProbabilityMeasure.toMeasure_pi]
  congr 1
  funext _
  refine ext_iff_measureReal_singleton.2 fun b ↦ ?_
  cases b
  · rw [measureReal_singleton_false, measureReal_singleton_false, probReal_univ, probReal_univ]
    simp
  · simp

end TauCeti.Probability
