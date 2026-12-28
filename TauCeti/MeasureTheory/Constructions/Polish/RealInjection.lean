/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.SpecialFunctions.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Bounded measurable injections to the real line

Every countably separated measurable space, for instance every standard Borel space, has a bounded
measurable injection to `ℝ` (`TauCeti.exists_measurable_injective_norm_le`). It is the composition
of a measurable injection to `ℕ → Bool`, a measurable embedding of `ℕ → Bool` into `ℝ`, and the
arctangent.
-/

public section

open MeasureTheory Function

namespace TauCeti

/-- A countably separated measurable space has a bounded measurable injection to `ℝ`. -/
theorem exists_measurable_injective_norm_le (Z : Type*) [MeasurableSpace Z]
    [MeasurableSpace.CountablySeparated Z] :
    ∃ i : Z → ℝ, Measurable i ∧ Injective i ∧ ∃ c, ∀ z, ‖i z‖ ≤ c := by
  obtain ⟨f, hfm, hfi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  exact ⟨fun z ↦ Real.arctan (embeddingReal (ℕ → Bool) (f z)),
    Real.measurable_arctan.comp ((measurable_embeddingReal _).comp hfm),
    Real.arctan_injective.comp ((measurableEmbedding_embeddingReal _).injective.comp hfi),
    Real.pi / 2, fun z ↦ (Real.abs_arctan_lt_pi_div_two _).le⟩

end TauCeti
