/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.BigOperators
public import TauCeti.Algebra.Polynomial.Lifts
public import TauCeti.FieldTheory.Galois.FixedField
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Descent of linear factors to a fixed field

If a subgroup of automorphisms preserves a finite set, the polynomial with that set of roots
has coefficients in the fixed field. This gives the descent step for a finite orbit
(`Finset.prod_X_sub_C_mem_lifts_fixedField`).
-/

public section

open Polynomial IntermediateField
open scoped Pointwise

namespace Finset

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq L]

/-- If every element of a group `U` of automorphisms of `L / K` maps `s` to itself, then the
product of `X - y` over `s` has its coefficients in the fixed field of `U`. -/
theorem prod_X_sub_C_mem_lifts_fixedField (s : Finset L) {U : Subgroup (L ≃ₐ[K] L)}
    (hs : ∀ σ ∈ U, σ • s = s) : ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap (fixedField U) L) := by
  refine mem_lifts_of_forall_map_eq (S := (fun σ : L ≃ₐ[K] L ↦ (σ : L →+* L)) '' (U : Set _))
    (fun c hc ↦ ⟨⟨c, (mem_fixedField_iff _ _).mpr fun σ hσ ↦ hc _ ⟨σ, hσ, rfl⟩⟩, rfl⟩) ?_
  rintro _ ⟨σ, hσ, rfl⟩
  rw [s.map_prod_X_sub_C_smul, hs σ hσ]

end Finset
