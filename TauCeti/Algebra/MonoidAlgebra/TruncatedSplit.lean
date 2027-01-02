/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Truncated

import Mathlib.Algebra.Module.Projective

/-!
# Splitting a monomial truncation

The quotient map by a monomial admits a linear section over the coefficient ring.
The difference between the identity and the resulting projection lifts linearly through
multiplication by that monomial, even if the exponent monoid lacks cancellation.
-/

public section

namespace AddMonoidAlgebra.Truncated

/-- A section of the truncation map together with a linear choice of quotient for
the part divisible by the truncating monomial. -/
theorem exists_split (A : Type*) [CommRing A] {M : Type*} [AddCommMonoid M] (x : M) :
    let π := (Ideal.Quotient.mkₐ A (Ideal.span {of' A M x})).toLinearMap
    let L := LinearMap.mulLeft A (of' A M x)
    ∃ (s : Truncated A x →ₗ[A] AddMonoidAlgebra A M)
      (t : AddMonoidAlgebra A M →ₗ[A] AddMonoidAlgebra A M),
      π.comp s = LinearMap.id ∧ s.comp π + L.comp t = LinearMap.id := by
  intro π L
  have : Module.Free A (Truncated A x) := Module.Free.of_basis (quotientBasis A x)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id
    (Ideal.Quotient.mkₐ_surjective A _)
  let u : AddMonoidAlgebra A M →ₗ[A] AddMonoidAlgebra A M := LinearMap.id - s.comp π
  have h (p : AddMonoidAlgebra A M) : u p ∈ LinearMap.range L := by
    have hp : π (p - s (π p)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    exact ⟨q, hq.symm⟩
  have : Module.Free A (AddMonoidAlgebra A M) := Module.Free.of_basis (basis M A)
  obtain ⟨t, ht⟩ := Module.projective_lifting_property L.rangeRestrict
    (u.codRestrict _ h) L.surjective_rangeRestrict
  refine ⟨s, t, hs, ?_⟩
  have ht' : L.comp t = LinearMap.id - s.comp π :=
    LinearMap.ext fun p ↦ congrArg Subtype.val (LinearMap.congr_fun ht p)
  rw [ht', add_comm, sub_add_cancel]

end AddMonoidAlgebra.Truncated
