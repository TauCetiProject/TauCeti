/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.BigOperators
public import TauCeti.Algebra.Polynomial.Lifts
public import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.RingTheory.Invariant.Basic

/-!
# Descent of linear factors to a fixed field

If a subgroup of automorphisms preserves a finite set, the polynomial with that set of roots
has coefficients in the fixed field. This gives the descent step for a finite orbit
(`Finset.prod_X_sub_C_mem_lifts_fixedField`). If the base field is the fixed field of all
automorphisms and they preserve the set, the polynomial descends to the base field
(`Finset.prod_X_sub_C_mem_lifts_of_forall_smul_eq`).

## References

* M. Bhargava, B. H. Gross, X. Wang, *A positive proportion of locally soluble hyperelliptic
  curves over ℚ have no point over any odd degree extension*, §1, arXiv:1310.7692.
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
  have : Algebra.IsInvariant (fixedField U) L U := by
    refine ⟨fun x hx ↦ ⟨⟨x, (mem_fixedField_iff _ _).mpr ?_⟩, rfl⟩⟩
    intro σ hσ
    simpa only [Subgroup.mk_smul, AlgEquiv.smul_def] using hx ⟨σ, hσ⟩
  refine TauCeti.Algebra.IsInvariant.mem_lifts (G := U) fun σ ↦ ?_
  rw [Polynomial.smul_eq_map]
  -- The subgroup action on coefficients is the ring map of the underlying automorphism.
  exact (s.map_prod_X_sub_C_smul σ.val).trans (by rw [hs σ.val σ.property])

/-- If the fixed field of all automorphisms of `L / K` is `K` and every such automorphism
preserves `s`, the product of `X - y` over `s` has its coefficients in `K`. -/
theorem prod_X_sub_C_mem_lifts_of_forall_smul_eq [IsGaloisGroup (L ≃ₐ[K] L) K L]
    (s : Finset L) (hs : ∀ σ : L ≃ₐ[K] L, σ • s = s) :
    ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap K L) := by
  refine TauCeti.Algebra.IsInvariant.mem_lifts (G := L ≃ₐ[K] L) fun σ ↦ ?_
  rw [Polynomial.smul_eq_map]
  exact (s.map_prod_X_sub_C_smul σ).trans (by rw [hs σ])

end Finset
