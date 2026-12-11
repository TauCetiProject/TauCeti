/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Coset.Defs

/-!
# Coefficients of a group algebra on left cosets

For a subgroup `U` of a group `G`, pushing the coefficients of `b ∈ A[G]` forward along
`G → G ⧸ U` gives the coset function `g U ↦ ∑_{h ∈ g U} b(h)` of `b`. This file records how left
multiplication by a monomial acts on coset functions.

## Main results

* `MonoidAlgebra.mapDomain_coeff_single_mul_apply`: left multiplication by `r [x]` multiplies the
  coset function by `r` and translates it by `x⁻¹`.
-/

public section

open scoped MonoidAlgebra

namespace MonoidAlgebra

/-- Left multiplication by `r [x]` multiplies the coset function of `b ∈ A[G]` by `r` and
translates it by `x⁻¹`: the coset function of `r [x] * b` at `g U` is `r` times that of `b` at
`x⁻¹ g U`. -/
theorem mapDomain_coeff_single_mul_apply {A G : Type*} [Semiring A] [Group G]
    {U : Subgroup G} (x : G) (r : A) (b : MonoidAlgebra A G) (g : G) :
    Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ U) (single x r * b).coeff (g : G ⧸ U) =
      r * Finsupp.mapDomain QuotientGroup.mk b.coeff ((x⁻¹ * g : G) : G ⧸ U) := by
  classical
  refine induction_linear b (by simp)
    (fun b₁ b₂ h₁ h₂ ↦ by simp [mul_add, Finsupp.mapDomain_add, h₁, h₂]) fun y s ↦ ?_
  simp only [single_mul_single, coeff_single, Finsupp.mapDomain_single, Finsupp.single_apply,
    mul_ite, mul_zero]
  have h_eq : ((x * y : G) : G ⧸ U) = (g : G ⧸ U) ↔
      (y : G ⧸ U) = ((x⁻¹ * g : G) : G ⧸ U) := by simp [QuotientGroup.eq, mul_assoc]
  simp [h_eq]

end MonoidAlgebra
