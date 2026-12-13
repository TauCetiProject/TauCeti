/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLawExists

/-!
# Independent fair bits

`TauCeti.exists_independent_fair_bits` realizes a family of measurable independent Boolean
variables, indexed by any type, on an auxiliary probability space. Each bit has probability
one half of taking either value.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- Independent measurable fair bits can be realized on an auxiliary probability space,
with any index type. -/
theorem exists_independent_fair_bits (ι : Type u) :
    ∃ Ω : Type u, ∃ _ : MeasurableSpace Ω, ∃ μ : Measure Ω, ∃ r : ι → Ω → Bool,
      (∀ i, Measurable (r i)) ∧ iIndepFun r μ ∧
        (∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) ∧ IsProbabilityMeasure μ := by
  obtain ⟨Ω, m, μ, r, hr, hlaw, hind, hμ⟩ :=
    exists_iid ι (uniformOn (Set.univ : Set Bool))
  refine ⟨Ω, m, μ, r, hr, hind, ?_, hμ⟩
  intro i b
  have h := (hlaw i).measure_eq (measurableSet_singleton b)
  rw [uniformOn_univ] at h
  simpa only [Set.preimage, Set.mem_singleton_iff] using h.trans (by simp)

end TauCeti
