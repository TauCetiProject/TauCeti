/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.BigOperators
public import TauCeti.FieldTheory.Galois.FixedField
public import TauCeti.RingTheory.Invariant.Basic
import TauCeti.FieldTheory.Galois.IsGaloisGroup

/-!
# Descent of products of linear factors

For an invariant extension, the product over a stable finite set descends to the base
(`Finset.prod_X_sub_C_mem_lifts_of_forall_smul_eq`). Applied to a subgroup of field
automorphisms, it descends to its fixed field (`Finset.prod_X_sub_C_mem_lifts_fixedField`).

## References

* M. Bhargava, B. H. Gross, X. Wang, *A positive proportion of locally soluble hyperelliptic
  curves over ℚ have no point over any odd degree extension*, §1, arXiv:1310.7692.
-/

public section

open Polynomial IntermediateField
open scoped Pointwise

namespace Finset

/-- If a group preserves a finite set and every invariant coefficient comes from the
base, the product of the linear factors over the set lifts from the base. -/
theorem prod_X_sub_C_mem_lifts_of_forall_smul_eq {R B G : Type*} [CommSemiring R]
    [CommRing B] [Algebra R B] [Group G] [MulSemiringAction G B] [Algebra.IsInvariant R B G]
    [DecidableEq B] (s : Finset B) (hs : ∀ g : G, g • s = s) :
    ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap R B) := by
  refine TauCeti.Algebra.IsInvariant.mem_lifts (G := G) fun g ↦ ?_
  rw [Polynomial.smul_eq_map, s.map_prod_X_sub_C_smul, hs g]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq L]

/-- If every element of a group `U` of automorphisms of `L / K` maps `s` to itself, then the
product of `X - y` over `s` has its coefficients in the fixed field of `U`. -/
theorem prod_X_sub_C_mem_lifts_fixedField (s : Finset L) {U : Subgroup (L ≃ₐ[K] L)}
    (hs : ∀ σ ∈ U, σ • s = s) : ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap (fixedField U) L) := by
  refine s.prod_X_sub_C_mem_lifts_of_forall_smul_eq (G := U) fun σ ↦ ?_
  -- The action of a subgroup element on the finite set is the restricted action.
  exact hs σ.val σ.property

end Finset
