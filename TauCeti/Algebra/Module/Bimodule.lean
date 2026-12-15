/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Bimodule

/-!
# Membership in the one-sided submodules of a subbimodule

Mathlib's `Subbimodule.toSubmodule` and `Subbimodule.toSubmodule'` forget one of the two actions
on a submodule over `A ⊗[R] B`, keeping its elements. This file records the corresponding
membership lemmas, `Subbimodule.mem_toSubmodule` and `Subbimodule.mem_toSubmodule'`, which Mathlib
does not state.
-/

public section

open scoped TensorProduct

attribute [local instance] TensorProduct.Algebra.module

namespace Subbimodule

variable {R A B M : Type*}
variable [CommSemiring R] [AddCommMonoid M] [Module R M]
variable [Semiring A] [Semiring B] [Module A M] [Module B M]
variable [Algebra R A] [Algebra R B]
variable [IsScalarTower R A M] [IsScalarTower R B M]
variable [SMulCommClass A B M]

/-- Forgetting the `B` action keeps the elements of a subbimodule. -/
@[simp]
theorem mem_toSubmodule {p : Submodule (A ⊗[R] B) M} {x : M} : x ∈ toSubmodule p ↔ x ∈ p :=
  Iff.rfl

/-- Forgetting the `A` action keeps the elements of a subbimodule. -/
@[simp]
theorem mem_toSubmodule' {p : Submodule (A ⊗[R] B) M} {x : M} : x ∈ toSubmodule' p ↔ x ∈ p :=
  Iff.rfl

end Subbimodule
