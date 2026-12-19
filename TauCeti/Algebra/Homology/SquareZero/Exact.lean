/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero

/-!
# Computing the homology of a square-zero endomorphism by a class map

Let `d` be a square-zero linear endomorphism of a module `M`. A linear map `φ : M → N` computes the
homology `ker d ⧸ im d` of `d` when it vanishes on the boundaries, its zeros among the cycles are
exactly the boundaries, and every element of `N` is the value of a cycle. Then `φ` induces an
isomorphism from the homology to `N` (`LinearMap.homologyEquivOfExact`), sending the class of a
cycle `z` to `φ z` (`LinearMap.homologyEquivOfExact_mk`).

The hypotheses are stated elementwise, in terms of `d z = 0` and `d m = z`, so that they can be
checked on a concrete complex without naming its submodules of cycles and boundaries.

## Main definitions

* `LinearMap.homologyEquivOfExact`: the isomorphism from the homology to `N` induced by `φ`.
-/

public section

namespace LinearMap

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  (d : M →ₗ[S] M) (hd : d ∘ₗ d = 0) (φ : M →ₗ[S] N)

/-- The boundaries of `d` are the cycles killed by `φ`, when `φ` kills the boundaries and every
cycle killed by `φ` is a boundary. -/
private theorem boundariesInKer_eq_ker_comp_subtype (hφd : ∀ m, φ (d m) = 0)
    (hexact : ∀ z, d z = 0 → φ z = 0 → ∃ m, d m = z) :
    d.boundariesInKer = ker (φ ∘ₗ (ker d).subtype) := by
  ext z
  rw [mem_boundariesInKer, mem_ker, comp_apply, Submodule.subtype_apply]
  exact ⟨fun ⟨m, hm⟩ => hm ▸ hφd m, fun h => hexact z (mem_ker.mp z.property) h⟩

/-- **The homology computed by a class map.** A linear map `φ : M → N` that kills the boundaries
of a square-zero endomorphism `d`, whose zeros among the cycles are exactly the boundaries, and
which is onto from the cycles, induces an isomorphism from the homology of `d` to `N`. -/
noncomputable def homologyEquivOfExact (hφd : ∀ m, φ (d m) = 0)
    (hexact : ∀ z, d z = 0 → φ z = 0 → ∃ m, d m = z) (hsurj : ∀ n, ∃ z, d z = 0 ∧ φ z = n) :
    d.homology hd ≃ₗ[S] N :=
  (Submodule.quotEquivOfEq _ _ (boundariesInKer_eq_ker_comp_subtype d φ hφd hexact)).trans
    ((φ ∘ₗ (ker d).subtype).quotKerEquivOfSurjective fun n => by
      obtain ⟨z, hz, rfl⟩ := hsurj n
      exact ⟨⟨z, hz⟩, rfl⟩)

/-- `homologyEquivOfExact` sends the class of a cycle `z` to `φ z`. -/
@[simp]
theorem homologyEquivOfExact_mk (hφd : ∀ m, φ (d m) = 0)
    (hexact : ∀ z, d z = 0 → φ z = 0 → ∃ m, d m = z) (hsurj : ∀ n, ∃ z, d z = 0 ∧ φ z = n)
    (z : ker d) :
    d.homologyEquivOfExact hd φ hφd hexact hsurj (Submodule.Quotient.mk z) = φ z :=
  (rfl)

end LinearMap
