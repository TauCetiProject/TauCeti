/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenspaces of an action given as a ring homomorphism

Let `ρ : S →+* Module.End K V` be an action of a semiring `S` on a module `V` over a commutative
ring `K`, and let `χ : S →+* K` be a ring homomorphism. The eigenspace of `ρ` at `χ` is the largest
submodule `V(χ)` of `V` on which every `a : S` acts as the scalar `χ a`.

No `S`-module structure on `V` is needed, and `S` need not be an algebra over `K`. For an algebra
that acts through a module structure, and an augmentation of it, see `AlgHom.jointEigenspace`.

## Main definitions

* `RingHom.actionEigenspace ρ χ`: the eigenspace `V(χ)`.

## Main results

* `RingHom.actionEigenspace_le_comap`, `RingHom.map_actionEigenspace`: a linear map that commutes
  with two actions sends `V(χ)` into `W(χ)`, and an isomorphism sends it onto `W(χ)`.
* `RingHom.actionEigenspace_ne_bot_iff_of_linearEquiv`: isomorphic actions have nonzero eigenspaces
  at the same `χ`.
-/

public section

namespace RingHom

variable {S K V : Type*} [NonAssocSemiring S] [CommRing K] [AddCommGroup V] [Module K V]

/-- The **eigenspace** `V(χ)` of an action `ρ` of `S` on a `K`-module `V` at a ring homomorphism
`χ : S →+* K`: the largest submodule on which every `a : S` acts as the scalar `χ a`. -/
def actionEigenspace (ρ : S →+* Module.End K V) (χ : S →+* K) : Submodule K V :=
  ⨅ a : S, Module.End.eigenspace (ρ a) (χ a)

@[simp]
theorem mem_actionEigenspace (ρ : S →+* Module.End K V) {χ : S →+* K} {v : V} :
    v ∈ ρ.actionEigenspace χ ↔ ∀ a : S, ρ a v = χ a • v := by
  simp only [actionEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

variable {W : Type*} [AddCommGroup W] [Module K W] (ρ : S →+* Module.End K V)
  {ρ' : S →+* Module.End K W}

/-- **Functoriality**: a linear map that commutes with the actions sends `V(χ)` into `W(χ)`. -/
theorem actionEigenspace_le_comap (f : V →ₗ[K] W) (hf : ∀ a v, f (ρ a v) = ρ' a (f v))
    (χ : S →+* K) : ρ.actionEigenspace χ ≤ (ρ'.actionEigenspace χ).comap f := fun v hv ↦
  ρ'.mem_actionEigenspace.2 fun a ↦ by rw [← hf, ρ.mem_actionEigenspace.1 hv a, map_smul]

/-- An isomorphism that commutes with the actions sends `V(χ)` onto `W(χ)`. -/
theorem map_actionEigenspace (e : V ≃ₗ[K] W) (he : ∀ a v, e (ρ a v) = ρ' a (e v))
    (χ : S →+* K) : (ρ.actionEigenspace χ).map (e : V →ₗ[K] W) = ρ'.actionEigenspace χ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (ρ.actionEigenspace_le_comap _ he χ)) ?_
  rw [Submodule.map_equiv_eq_comap_symm]
  exact ρ'.actionEigenspace_le_comap _ (fun a w ↦ e.injective (by simp [he])) χ

/-- Isomorphic actions have nonzero eigenspaces at the same ring homomorphisms. -/
theorem actionEigenspace_ne_bot_iff_of_linearEquiv (e : V ≃ₗ[K] W)
    (he : ∀ a v, e (ρ a v) = ρ' a (e v)) (χ : S →+* K) :
    ρ.actionEigenspace χ ≠ ⊥ ↔ ρ'.actionEigenspace χ ≠ ⊥ := by
  rw [← ρ.map_actionEigenspace e he, Ne, Ne, Submodule.map_eq_bot_iff]

end RingHom
