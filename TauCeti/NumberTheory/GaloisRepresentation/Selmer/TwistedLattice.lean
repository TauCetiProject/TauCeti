/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Inertia.Cyclotomic
public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
public import TauCeti.RepresentationTheory.Matrix.Lattice

/-!
# Twisted lattices

Let `E` be a field, `Ω / E` a field extension, `ℓ` a prime, `ψ` a character and `R` a
matrix representation of `Gal(Ω/E)`, both with values in `PadicAlgCl ℓ`, and `γ ∈ Gal(Ω/E)`.
Over a coefficient ring `O ⊆ PadicAlgCl ℓ` (`PadicAlgCl.CoeffRing ℓ`), a *twisted lattice* for
`(ψ, R, γ)` is a lattice `u` of `R` over `O` together with a model `ψ'` of `ψ` with values in `O`
such that `γ` acts on the twisted lattice `ψ' u` by a scalar `ζ ∈ O` with `ζ - 1` a unit, and `γ`
lies in an inertia group above a place of `E` not dividing `ℓ`. Then `γ` fixes no nonzero vector of
the twisted lattice modulo any power of `ℓ`, which is what normalises the Selmer cocycles at `γ`.

## Main definitions

* `TauCeti.GaloisRep.IsTwistedLattice ψ R γ u ψ' ζ`: `(u, ψ')` is a twisted lattice for
  `(ψ, R, γ)` on which `γ` acts by `ζ`.
* `TauCeti.GaloisRep.HasTwistedLattice ψ R γ`: over all large coefficient rings `O`, there is a
  twisted lattice for `(ψ, R, γ)`.

## Main results

* `TauCeti.GaloisRep.IsTwistedLattice.cyclotomicCharacter_eq_one`: the `ℓ`-adic cyclotomic
  character is trivial at `γ`.
* `TauCeti.GaloisRep.IsTwistedLattice.apply_smul_sub_one_isUnit`: `ψ' γ • u γ - 1` is invertible.

## Provenance

Adapted from `New.Selmer.IsTwistedLattice`, `New.Selmer.IsTwistedLattice.cyclotomicChar_eq_one`
and `New.Selmer.HasTwistedLattice` in
`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`), stated here for
matrix representations of `Gal(Ω/E)` for any field extension `Ω / E`, with the twist written as the
scalar `ψ' g • u g`.
-/

public section

open IsDedekindDomain NumberField Matrix

namespace TauCeti.GaloisRep

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]
  {ℓ : ℕ} [Fact ℓ.Prime] {n : Type*} [Fintype n] [DecidableEq n]

/-- `(u, ψ')` is a *twisted lattice* for `(ψ, R, γ)` over the coefficient ring `O`: `u` is a lattice
in `R`, `ψ'` is `ψ` with values in `O`, `γ` acts on the twist `ψ' u` by the scalar `ζ` with `ζ - 1`
a unit, and `γ` lies in an inertia group above a place of `E` not dividing `ℓ`. -/
structure IsTwistedLattice (ψ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ)
    (R : (Ω ≃ₐ[E] Ω) →* Matrix n n (PadicAlgCl ℓ)) (γ : Ω ≃ₐ[E] Ω)
    {O : PadicAlgCl.CoeffRing ℓ} (u : (Ω ≃ₐ[E] Ω) →* Matrix n n O.val)
    (ψ' : (Ω ≃ₐ[E] Ω) →* O.val) (ζ : O.val) : Prop where
  /-- `u` is a lattice in `R`. -/
  isLatticeIn : u.IsLatticeIn R
  /-- `ψ'` is `ψ` with values in `O`. -/
  twist_eq (g : Ω ≃ₐ[E] Ω) : (ψ' g : PadicAlgCl ℓ) = ψ g
  /-- `γ` acts on the twisted lattice `ψ' u` by the scalar `ζ`. -/
  apply_eq_smul : ψ' γ • u γ = ζ • (1 : Matrix n n O.val)
  /-- `ζ - 1` is a unit. -/
  isUnit_sub_one : IsUnit (ζ - 1)
  /-- `γ` lies in an inertia group above a place of `E` that does not divide `ℓ`. -/
  mem_inertiaAbove : γ ∈ inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∉ v.asIdeal}

variable {ψ : (Ω ≃ₐ[E] Ω) →* PadicAlgCl ℓ} {R : (Ω ≃ₐ[E] Ω) →* Matrix n n (PadicAlgCl ℓ)}
  {γ : Ω ≃ₐ[E] Ω} {O : PadicAlgCl.CoeffRing ℓ} {u : (Ω ≃ₐ[E] Ω) →* Matrix n n O.val}
  {ψ' : (Ω ≃ₐ[E] Ω) →* O.val} {ζ : O.val}

/-- The `ℓ`-adic cyclotomic character is trivial at the element `γ` of a twisted lattice, which
lies in inertia at a place not dividing `ℓ`. -/
theorem IsTwistedLattice.cyclotomicCharacter_eq_one (h : IsTwistedLattice ψ R γ u ψ' ζ) :
    cyclotomicCharacter Ω ℓ γ.toRingEquiv = 1 :=
  cyclotomicCharacter_eq_one_of_mem_inertiaAbove (fun _ hv ↦ hv) h.mem_inertiaAbove

/-- On a twisted lattice, `ψ' γ • u γ - 1` is invertible: it is the scalar `ζ - 1`. -/
theorem IsTwistedLattice.apply_smul_sub_one_isUnit (h : IsTwistedLattice ψ R γ u ψ' ζ) :
    IsUnit (ψ' γ • u γ - 1) := by
  rw [h.apply_eq_smul, ← Algebra.algebraMap_eq_smul_one, ← map_one (algebraMap O.val _),
    ← map_sub]
  exact h.isUnit_sub_one.map _

variable (ψ R γ) in
/-- `R` *has a twisted lattice* for `(ψ, γ)`: over all large coefficient rings `O` there is a
twisted lattice for `(ψ, R, γ)` (`IsTwistedLattice`). -/
def HasTwistedLattice : Prop :=
  ∀ᶠ O : PadicAlgCl.CoeffRing ℓ in Filter.atTop,
    ∃ (u : (Ω ≃ₐ[E] Ω) →* Matrix n n O.val) (ψ' : (Ω ≃ₐ[E] Ω) →* O.val) (ζ : O.val),
      IsTwistedLattice ψ R γ u ψ' ζ

end TauCeti.GaloisRep
