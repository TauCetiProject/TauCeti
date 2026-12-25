/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Linearly independent spanning families under linear equivalences

A linear equivalence carries a family to a linearly independent spanning family exactly when the
family itself is one (`LinearEquiv.linearIndependent_and_top_le_span_range_comp_iff`). The two
conditions are those of `Module.Basis.mk`, so this transports the property of being a basis without
choosing one.
-/

public section

/-- Let `L` be a linear equivalence. A family `L ∘ v` is linearly independent and spanning if and
only if the family `v` is. -/
theorem LinearEquiv.linearIndependent_and_top_le_span_range_comp_iff {ι R M M' : Type*}
    [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] (L : M ≃ₗ[R] M')
    (v : ι → M) :
    (LinearIndependent R (L ∘ v) ∧ ⊤ ≤ Submodule.span R (Set.range (L ∘ v))) ↔
      LinearIndependent R v ∧ ⊤ ≤ Submodule.span R (Set.range v) := by
  refine and_congr ((L : M →ₗ[R] M').linearIndependent_iff_of_injOn L.injective.injOn) ?_
  rw [Set.range_comp, Submodule.span_image_linearEquiv, top_le_iff, top_le_iff,
    Submodule.map_eq_top_iff]

/-- The basis transport criterion in the normal form produced by `top_le_iff`. -/
@[simp]
theorem LinearEquiv.linearIndependent_and_span_range_comp_eq_top_iff {ι R M M' : Type*}
    [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] (L : M ≃ₗ[R] M')
    (v : ι → M) :
    (LinearIndependent R (L ∘ v) ∧ Submodule.span R (Set.range (L ∘ v)) = ⊤) ↔
      LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤ := by
  simpa only [top_le_iff] using L.linearIndependent_and_top_le_span_range_comp_iff v
