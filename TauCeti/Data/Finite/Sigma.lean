/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite sigma types over an arbitrary index type

Mathlib's `Finite` instance on sigma types says that a sigma type over a finite index type with
finite fibres is finite. Over an arbitrary index type the sigma type `Σ i, β i` of finite types is
still finite when all fibres outside a finite set are empty (`Finite.sigma_of_forall_mem`).
-/

public section

namespace Finite

/-- **A sigma type with finitely many nonempty fibres is finite**, if every fibre is finite: here
every fibre outside the finite set `s` is empty. -/
theorem sigma_of_forall_mem {ι : Type*} {β : ι → Type*} [∀ i, Finite (β i)] {s : Set ι}
    (hs : s.Finite) (h : ∀ i, β i → i ∈ s) : Finite (Σ i, β i) :=
  have := hs.to_subtype
  .of_surjective (fun x : Σ i : s, β i ↦ ⟨x.1, x.2⟩) fun x ↦ ⟨⟨⟨x.1, h x.1 x.2⟩, x.2⟩, rfl⟩

end Finite
