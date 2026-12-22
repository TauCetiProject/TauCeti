/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Linear maps on subalgebras and their underlying submodules

A linear map preserving a subalgebra restricts to its underlying submodule.
The coercion formula identifies its value with the ambient linear map.

Mathlib's `Subalgebra.toSubmoduleEquiv` identifies a subalgebra with its underlying submodule. The
coercion formulas say that it and its inverse do not change the element of the ambient algebra.
-/

public section

namespace Subalgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Restricting a linear map to an invariant subalgebra preserves its ambient value. -/
@[simp]
theorem coe_linearMapRestrict_apply (T : Subalgebra R A) (f : A →ₗ[R] A)
    (hf : ∀ a ∈ T, f a ∈ T) (a : T) :
    ((f.restrict (p := T.toSubmodule) (q := T.toSubmodule) hf a : T) : A) = f a :=
  LinearMap.coe_restrict_apply (f := f) (p := T.toSubmodule) (q := T.toSubmodule) hf a

/-- The identification of the underlying submodule of a subalgebra with the subalgebra preserves
the element of the ambient algebra. -/
@[simp]
theorem coe_toSubmoduleEquiv_apply (S : Subalgebra R A) (x : S.toSubmodule) :
    (S.toSubmoduleEquiv x : A) = x := (rfl)

/-- The identification of a subalgebra with its underlying submodule preserves the element of the
ambient algebra. -/
@[simp]
theorem coe_toSubmoduleEquiv_symm_apply (S : Subalgebra R A) (x : S) :
    (S.toSubmoduleEquiv.symm x : A) = x := (rfl)

end Subalgebra
