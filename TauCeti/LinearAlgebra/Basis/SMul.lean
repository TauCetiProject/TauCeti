/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Spans of rescaled basis vectors

Rescaling the vectors of a basis by units, as in `Module.Basis.unitsSMul`, changes no span of a
subfamily of basis vectors.

## Main results

* `Module.Basis.span_image_unitsSMul`: the vectors of `v.unitsSMul u` indexed by a set `S` span
  the same submodule as the vectors of `v` indexed by `S`.
-/

public section

namespace Module.Basis

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

open Submodule in
/-- Rescaling the vectors of a basis by units does not change the span of the vectors indexed by
any set `S`. -/
theorem span_image_unitsSMul (v : Basis ι R M) (u : ι → Rˣ) (S : Set ι) :
    span R (v.unitsSMul u '' S) = span R (v '' S) := by
  apply le_antisymm <;> rw [span_le] <;> rintro _ ⟨i, hi, rfl⟩
  · rw [unitsSMul_apply, Units.smul_def]
    exact smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)
  · have hv : v i = ((u i)⁻¹ : Rˣ) • v.unitsSMul u i := by
      rw [unitsSMul_apply, smul_smul, inv_mul_cancel, one_smul]
    rw [hv, Units.smul_def]
    exact smul_mem _ _ (subset_span ⟨i, hi, rfl⟩)

end Module.Basis
