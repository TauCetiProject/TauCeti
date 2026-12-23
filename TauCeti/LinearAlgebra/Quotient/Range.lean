/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Linear maps with a specified kernel

A quotient by a specified submodule is linearly equivalent to the range of a map whose kernel
is that submodule.
-/

public section

namespace LinearMap

variable {R A M : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]

/-- A linear map with kernel `p` identifies the quotient by `p` with its range. -/
noncomputable def quotEquivRangeOfEqKer
    (f : A →ₗ[R] M) (p : Submodule R A) (h : p = f.ker) : (A ⧸ p) ≃ₗ[R] f.range :=
  (Submodule.quotEquivOfEq p f.ker h).trans f.quotKerEquivRange

/-- On a quotient representative, the range equivalence evaluates the original map. -/
@[simp]
theorem quotEquivRangeOfEqKer_apply_mk
    (f : A →ₗ[R] M) (p : Submodule R A) (h : p = f.ker) (a : A) :
    (quotEquivRangeOfEqKer f p h (Submodule.Quotient.mk a) : M) = f a := by
  rw [quotEquivRangeOfEqKer, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivRange_apply_mk]

end LinearMap
