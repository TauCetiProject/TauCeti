/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Restricting linear maps to invariant subalgebras

A linear map preserving a subalgebra restricts to its underlying submodule.
The coercion formula identifies its value with the ambient linear map.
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

end Subalgebra
