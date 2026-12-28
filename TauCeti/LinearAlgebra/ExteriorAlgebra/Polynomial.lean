/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Polynomials over the exterior algebra

A polynomial over the exterior algebra whose coefficients are vectors squares to zero, like a vector
(`ExteriorAlgebra.polynomial_mul_self_eq_zero`). By the universal property of the exterior algebra,
a linear map from a module `M` to such polynomials therefore extends to an algebra homomorphism from
the exterior algebra of `M`.
-/

public section

namespace ExteriorAlgebra

open Finset Polynomial

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A polynomial over the exterior algebra whose coefficients are vectors squares to zero. -/
theorem polynomial_mul_self_eq_zero {f : (ExteriorAlgebra R M)[X]}
    (hf : ∀ i, f.coeff i ∈ LinearMap.range (ι R : M →ₗ[R] ExteriorAlgebra R M)) : f * f = 0 := by
  choose v hv using hf
  ext n
  rw [coeff_mul, coeff_zero]
  -- The terms with indices `(i, j)` and `(j, i)` cancel, and those with indices `(i, i)` vanish.
  refine sum_involution (fun ij _ ↦ ij.swap) (fun ij _ ↦ ?_) (fun ij _ h hij ↦ h ?_)
    (fun ij h ↦ by simpa [add_comm] using h) fun ij _ ↦ ij.swap_swap
  · simp [← hv]
  · rw [show ij.2 = ij.1 from congrArg Prod.fst hij, ← hv, ι_sq_zero]

end ExteriorAlgebra
