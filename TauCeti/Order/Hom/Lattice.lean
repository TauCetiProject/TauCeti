/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.Lattice

/-!
# Injectivity of bundled lattice homomorphisms

Mathlib states the coercion of `LatticeHom.id`, `LatticeHom.comp` and `OrderIso.toLatticeHom` to a
function as equations. This file gives the injectivity of these coercions, so that a proof of it can
be passed to a statement about an injective lattice homomorphism.

## Main results

* `LatticeHom.injective_coe_id`: the identity lattice homomorphism is injective.
* `LatticeHom.injective_coe_comp`: a composite of injective lattice homomorphisms is injective.
* `OrderIso.injective_coe_toLatticeHom`: an order isomorphism is injective as a lattice
  homomorphism.
-/

public section

namespace LatticeHom

variable {α β γ : Type*} [Lattice α] [Lattice β] [Lattice γ]

variable (α) in
/-- The identity lattice homomorphism is injective. -/
theorem injective_coe_id : Function.Injective (LatticeHom.id α) := by
  rw [coe_id]
  exact Function.injective_id

/-- A composite of injective lattice homomorphisms is injective. -/
theorem injective_coe_comp {f : LatticeHom β γ} {g : LatticeHom α β} (hf : Function.Injective f)
    (hg : Function.Injective g) : Function.Injective (f.comp g) := by
  rw [coe_comp]
  exact hf.comp hg

end LatticeHom

namespace OrderIso

variable {α β : Type*} [Lattice α] [Lattice β]

/-- An order isomorphism is injective as a lattice homomorphism. -/
theorem injective_coe_toLatticeHom (e : α ≃o β) : Function.Injective e.toLatticeHom := by
  rw [coe_toLatticeHom]
  exact e.injective

end OrderIso
