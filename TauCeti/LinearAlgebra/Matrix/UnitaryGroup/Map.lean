/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Entrywise maps of unitary matrices

A ring hom `σ : R →+* S` of commutative star rings that commutes with `star` maps unitary
matrices over `R` to unitary matrices over `S` when applied to their entries, and this is a monoid
hom from the unitary group of `Matrix n n R` to that of `Matrix n n S`.

## Main definitions and results

* `Matrix.unitaryMap σ hσ`: `σ` applied to the entries of a unitary matrix, as a monoid hom
  `unitary (Matrix n n R) →* unitary (Matrix n n S)`.
* `Matrix.coe_unitaryMap`: the matrix of `unitaryMap σ hσ g` is `g` with `σ` applied to its
  entries.
* `Matrix.map_mem_unitary_iff`: an injective ring hom commuting with `star`, applied entrywise,
  also reflects unitarity, over any semirings.

## Provenance

Ported from `New.U.mapEnd` in `src/Lib/GaloisRep/BaseChange/Defs.lean` of the Riemann Hypothesis
repository (<https://github.com/leanprover-community/riemann-hypothesis>, commit `bc0e48a9c6`,
Apache 2.0, descended from <https://github.com/lsernau/grh-lean>). Here it is `Unitary.map` of
`RingHom.mapMatrix σ`.
-/

public section

namespace Matrix

/-- An injective ring hom `σ : R →+* S` commuting with `star`, applied to the entries of a square
matrix, preserves and reflects unitarity: `M.map σ` is unitary exactly when `M` is. -/
theorem map_mem_unitary_iff {R S n : Type*} [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    [Fintype n] [DecidableEq n] {σ : R →+* S} (hσi : Function.Injective σ)
    (hσ : ∀ x, σ (star x) = star (σ x)) {M : Matrix n n R} :
    M.map σ ∈ unitary (Matrix n n S) ↔ M ∈ unitary (Matrix n n R) := by
  have h1 : (1 : Matrix n n S) = (1 : Matrix n n R).map σ :=
    (Matrix.map_one _ σ.map_zero σ.map_one).symm
  simp only [Unitary.mem_iff, star_eq_conjTranspose, ← conjTranspose_map σ hσ, ← Matrix.map_mul,
    h1, (map_injective hσi).eq_iff]

variable {R S n : Type*} [CommRing R] [StarRing R] [CommRing S] [StarRing S] [Fintype n]
  [DecidableEq n]

/-- A ring hom `σ : R →+* S` commuting with `star`, applied to the entries of a unitary
matrix. -/
def unitaryMap (σ : R →+* S) (hσ : ∀ x, σ (star x) = star (σ x)) :
    unitary (Matrix n n R) →* unitary (Matrix n n S) :=
  let f : Matrix n n R →⋆* Matrix n n S :=
    { toMonoidHom := (RingHom.mapMatrix (m := n) σ).toMonoidHom
      map_star' := fun M ↦ by
        simp [star_eq_conjTranspose, conjTranspose_map σ hσ] }
  (Unitary.map f).toMonoidHom

/-- The matrix of `unitaryMap σ hσ g` is `g` with `σ` applied to its entries. -/
@[simp]
theorem coe_unitaryMap (σ : R →+* S) (hσ : ∀ x, σ (star x) = star (σ x))
    (g : unitary (Matrix n n R)) :
    (unitaryMap σ hσ g : Matrix n n S) = (g : Matrix n n R).map σ :=
  (rfl)

end Matrix
