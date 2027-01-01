/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.Algebra.Group.FreeAbelianCharacter.Basic

/-!
# Characters of a lattice in terms of a basis

A homomorphism from a free `ℤ`-module, written multiplicatively, to a commutative group is
determined by its values on a basis, and these can be prescribed. This is
`TauCeti.freeAbelianCharEquiv` transported along the coordinates of the basis.

## Main definitions

* `Module.Basis.charEquiv`: homomorphisms from a lattice with basis `v` indexed by `S` to `M` are
  families `S → M`.
-/

public section

namespace Module.Basis

open Multiplicative

variable {Y S : Type*} [AddCommGroup Y] (v : Module.Basis S ℤ Y) (M : Type*) [CommGroup M]

/-- **Homomorphisms from a lattice to a commutative group are families of values on a basis.** -/
noncomputable def charEquiv : (Multiplicative Y →* M) ≃* (S → M) :=
  v.repr.toAddEquiv.toMultiplicative.monoidHomCongrLeft.trans TauCeti.freeAbelianCharEquiv

variable {M}

@[simp]
theorem charEquiv_apply (χ : Multiplicative Y →* M) (s : S) :
    v.charEquiv M χ s = χ (ofAdd (v s)) := by
  simp [charEquiv]

/-- The homomorphism with prescribed values on the basis, evaluated at a general element of the
lattice through its coordinates. -/
theorem charEquiv_symm_apply_ofAdd (c : S → M) (y : Y) :
    (v.charEquiv M).symm c (ofAdd y) = (v.repr y).prod fun s n ↦ c s ^ n := by
  rw [← TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd]
  simp [charEquiv]

/-- The homomorphism with prescribed values takes these values on the basis. -/
@[simp]
theorem charEquiv_symm_apply_ofAdd_self (c : S → M) (s : S) :
    (v.charEquiv M).symm c (ofAdd (v s)) = c s := by
  rw [← charEquiv_apply, MulEquiv.apply_symm_apply]

end Module.Basis
