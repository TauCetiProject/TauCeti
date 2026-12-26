/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Uniqueness of a probability through its components

Suppose that every probability with a property `P` is an average of probabilities that have both `P`
and a second property `Q`. Then a unique probability has `P` exactly when a unique one has both
(`TauCeti.Probability.existsUnique_iff_existsUnique_and`). With `P` invariance, or invariance
together with maximality of some affine functional, and `Q` ergodicity, this reduces uniqueness to
the ergodic measures.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {X : Type*} [MeasurableSpace X]

/-- **Uniqueness through components.** If every probability `ν` with the property `P` is the average
over `ν` of a Markov kernel whose fibres almost surely have both `P` and `Q`, then there is a unique
probability with `P` exactly when there is a unique one with both `P` and `Q`. -/
theorem existsUnique_iff_existsUnique_and {P Q : ProbabilityMeasure X → Prop}
    (h : ∀ ν, P ν → ∃ (κ : Kernel X X) (_ : IsMarkovKernel κ), κ ∘ₘ (ν : Measure X) = ν ∧
      ∀ᵐ x ∂(ν : Measure X), P (κ.probabilityMeasure x) ∧ Q (κ.probabilityMeasure x)) :
    (∃! ν, P ν) ↔ ∃! ν, P ν ∧ Q ν := by
  constructor
  · rintro ⟨ν, hν, huniq⟩
    obtain ⟨κ, _, -, hκ⟩ := h ν hν
    obtain ⟨x, hx⟩ := hκ.exists
    exact ⟨_, hx, fun η hη ↦ (huniq η hη.1).trans (huniq _ hx.1).symm⟩
  · rintro ⟨ν, hν, huniq⟩
    refine ⟨ν, hν.1, fun η hη ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
    obtain ⟨κ, _, hcomp, hκ⟩ := h η hη
    have hconst : ∀ᵐ x ∂(η : Measure X), κ x = Kernel.const X (ν : Measure X) x :=
      hκ.mono fun x hx ↦ by
        rw [Kernel.const_apply, ← huniq _ hx, Kernel.probabilityMeasure_toMeasure]
    rw [← hcomp, Measure.comp_congr hconst, Measure.const_comp, measure_univ, one_smul]

end TauCeti.Probability
