/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Linear transport of additive homomorphisms

Changing the source by an additive equivalence commutes with scalar multiplication
on the target. `AddEquiv.addMonoidHomCongrLeftLinearEquiv` is the linear version of
`AddEquiv.addMonoidHomCongrLeft`. It applies in particular to transport between
a character lattice and its additive presentation.
-/

public section

namespace AddEquiv

variable {X Y : Type*} [AddMonoid X] [AddMonoid Y] (e : X ≃+ Y)
  (R : Type*) {B : Type*} [Semiring R] [AddCommMonoid B] [Module R B]

/-- Precomposition by the inverse of an additive equivalence is linear on
additive maps with values in a module. -/
def addMonoidHomCongrLeftLinearEquiv : (X →+ B) ≃ₗ[R] (Y →+ B) :=
  (e.addMonoidHomCongrLeft (N := B)).toLinearEquiv fun c f ↦ by
    ext y
    simp only [addMonoidHomCongrLeft_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply]

@[simp]
theorem addMonoidHomCongrLeftLinearEquiv_apply (f : X →+ B) (y : Y) :
    e.addMonoidHomCongrLeftLinearEquiv R f y = f (e.symm y) := by
  simp [addMonoidHomCongrLeftLinearEquiv]

@[simp]
theorem addMonoidHomCongrLeftLinearEquiv_symm_apply (f : Y →+ B) (x : X) :
    (e.addMonoidHomCongrLeftLinearEquiv R).symm f x = f (e x) := by
  simp [addMonoidHomCongrLeftLinearEquiv]

end AddEquiv
