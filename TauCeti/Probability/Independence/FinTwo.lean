/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic

/-!
# Independent families of two random variables

A family of two random variables is independent, in the sense of `ProbabilityTheory.iIndepFun`,
exactly when its two members are independent in the sense of `ProbabilityTheory.IndepFun`. This
lets a theorem about finite independent families be applied to an independent pair.

## Main results

* `TauCeti.Probability.iIndepFun_fin_two_iff`: the equivalence, for families indexed by `Fin 2`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- A family of random variables indexed by `Fin 2` on a probability space is independent if and
only if its two members are independent. -/
theorem iIndepFun_fin_two_iff {Ω : Type*} {β : Fin 2 → Type*} {mΩ : MeasurableSpace Ω}
    {mβ : ∀ i, MeasurableSpace (β i)} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ∀ i, Ω → β i} : iIndepFun f P ↔ f 0 ⟂ᵢ[P] f 1 := by
  refine ⟨fun h ↦ h.indepFun zero_ne_one, fun h ↦ ?_⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hS
  have hcases : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
  obtain rfl | rfl | rfl | rfl := hcases S
  · simp
  · simp
  · simp
  · simpa using h.measure_inter_preimage_eq_mul _ _ (hS 0 (by simp)) (hS 1 (by simp))

end TauCeti.Probability
