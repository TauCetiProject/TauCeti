/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Spans of families rescaled by units

Rescaling each vector of an indexed family by a unit preserves the span of every subfamily.
-/

public section

namespace Submodule

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Rescaling an arbitrary family by units preserves the span of the vectors indexed by `S`. -/
theorem span_image_units_smul (v : ι → M) (u : ι → Rˣ) (S : Set ι) :
    span R ((fun i ↦ u i • v i) '' S) = span R (v '' S) := by
  apply le_antisymm <;> rw [span_le] <;> rintro _ ⟨i, hi, rfl⟩
  · exact smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
  · have hv : v i = (u i)⁻¹ • (u i • v i) := (inv_smul_smul (u i) (v i)).symm
    rw [hv, Units.smul_def]
    exact smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)

end Submodule
