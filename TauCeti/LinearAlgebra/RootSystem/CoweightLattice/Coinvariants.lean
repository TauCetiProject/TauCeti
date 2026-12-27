/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
import TauCeti.RepresentationTheory.Coinvariants.Quotient

/-!
# The coinvariants of `P∨ / Q∨`

Let `P` be a root pairing with coweight lattice `P∨` and coroot lattice `Q∨`, and let a monoid `Γ`
act on it by `μ : Γ →* P.Aut`. The automorphisms of `P` act on `P∨ / (P∨ ∩ Q∨)`
(`RootPairing.coweightQuotientHom`), which is `P∨ / Q∨` for a crystallographic pairing. This file
records the representations of `Γ` on `P∨` and on this quotient, and the class of a coweight in the
coinvariants of the quotient. For the coinvariants of a single automorphism `σ` take
`Γ = Subgroup.zpowers σ` with its inclusion.

The coinvariants are Mathlib's `Representation.Coinvariants`, so linear maps out of them are
constructed with `Representation.Coinvariants.lift` and compared with
`Representation.Coinvariants.hom_ext`. Over `ℤ`, the analogue for all of `N` in place of `P∨` is
`RootPairing.hodgeSharp`.

## Main definitions

* `RootPairing.coweightLatticeRepresentation`: the representation of `Γ` on `P∨`.
* `RootPairing.coweightQuotientRepresentation`: the representation of `Γ` on `P∨ / (P∨ ∩ Q∨)`.
* `RootPairing.coweightCoinvariantsMk`: the class of an element of `P∨` in the coinvariants of
  `P∨ / (P∨ ∩ Q∨)`.

## Main results

* `RootPairing.ker_coweightCoinvariantsMk`: a coweight has the class zero exactly when it is the sum
  of an element of `Q∨` and of differences `γ z - z` with `z` in `P∨`.
* `RootPairing.coweightCoinvariantsMk_eq_of_sub_mem_corootSpan`: two coweights whose difference is
  such a sum, for a single `γ`, have the same class.
-/

public section

open Representation

namespace RootPairing

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Monoid Γ] (P : RootPairing ι R M N) (μ : Γ →* P.Aut)

/-- The representation of `Γ` on the coweight lattice `P∨` induced by an action `μ` of `Γ` on the
root pairing. -/
noncomputable def coweightLatticeRepresentation : Representation ℤ Γ P.coweightLattice :=
  P.coweightLatticeHom.comp μ

/-- An element `γ` of `Γ` acts on `P∨` as the automorphism `μ γ` does. -/
@[simp]
theorem coweightLatticeRepresentation_apply (γ : Γ) (x : P.coweightLattice) :
    P.coweightLatticeRepresentation μ γ x = P.coweightLatticeHom (μ γ) x :=
  (rfl)

/-- The representation of `Γ` on `P∨ / (P∨ ∩ Q∨)` induced by an action `μ` of `Γ` on the root
pairing. -/
noncomputable def coweightQuotientRepresentation :
    Representation ℤ Γ (P.coweightLattice ⧸ (P.corootSpan ℤ).comap P.coweightLattice.subtype) :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp P.coweightQuotientHom).comp μ

/-- An element `γ` of `Γ` acts on `P∨ / (P∨ ∩ Q∨)` as the automorphism `μ γ` does. -/
@[simp]
theorem coweightQuotientRepresentation_apply (γ : Γ)
    (q : P.coweightLattice ⧸ (P.corootSpan ℤ).comap P.coweightLattice.subtype) :
    P.coweightQuotientRepresentation μ γ q = P.coweightQuotientHom (μ γ) q :=
  (rfl)

/-- **The class of a coweight in the coinvariants** of `Γ` on `P∨ / (P∨ ∩ Q∨)`. -/
noncomputable def coweightCoinvariantsMk :
    P.coweightLattice →ₗ[ℤ] Coinvariants (P.coweightQuotientRepresentation μ) :=
  Coinvariants.mk _ ∘ₗ ((P.corootSpan ℤ).comap P.coweightLattice.subtype).mkQ

/-- The class of a coweight in the coinvariants is the coinvariant class of its class modulo
coroots. -/
theorem coweightCoinvariantsMk_apply (x : P.coweightLattice) :
    P.coweightCoinvariantsMk μ x =
      Coinvariants.mk (P.coweightQuotientRepresentation μ) (Submodule.Quotient.mk x) :=
  (rfl)

/-- Every class in the coinvariants is the class of a coweight. -/
theorem coweightCoinvariantsMk_surjective : Function.Surjective (P.coweightCoinvariantsMk μ) :=
  (Coinvariants.mk_surjective _).comp (Submodule.mkQ_surjective _)

/-- An element of `Γ` acts on the class of a coweight in `P∨ / (P∨ ∩ Q∨)` through any
representative. -/
theorem coweightQuotientRepresentation_mk (γ : Γ) (x : P.coweightLattice) :
    P.coweightQuotientRepresentation μ γ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (P.coweightLatticeRepresentation μ γ x) := by
  rw [coweightQuotientRepresentation_apply, coweightQuotientHom_mk,
    coweightLatticeRepresentation_apply]

variable {μ} in
/-- An automorphism `g` that is the action of an element of `Γ` does not change the class of a
coweight in the coinvariants. -/
@[simp]
theorem coweightCoinvariantsMk_coweightLatticeHom {g : P.Aut} (hg : g ∈ MonoidHom.mrange μ)
    (x : P.coweightLattice) :
    P.coweightCoinvariantsMk μ (P.coweightLatticeHom g x) = P.coweightCoinvariantsMk μ x := by
  obtain ⟨γ, rfl⟩ := hg
  rw [← coweightLatticeRepresentation_apply, coweightCoinvariantsMk_apply,
    ← coweightQuotientRepresentation_mk, Coinvariants.mk_self_apply, coweightCoinvariantsMk_apply]

/-- **The kernel of the class map**: a coweight has the class zero in the coinvariants exactly when
it is the sum of an element of the coroot lattice and of differences `γ z - z` with `z` in the
coweight lattice. -/
theorem ker_coweightCoinvariantsMk :
    LinearMap.ker (P.coweightCoinvariantsMk μ) =
      (P.corootSpan ℤ).comap P.coweightLattice.subtype ⊔
        Coinvariants.ker (P.coweightLatticeRepresentation μ) := by
  let f :=
    ((P.corootSpan ℤ).comap P.coweightLattice.subtype).mkQ.intertwiningMap_of_isIntertwiningMap
      (P.coweightLatticeRepresentation μ) (P.coweightQuotientRepresentation μ)
      fun γ x ↦ (P.coweightQuotientRepresentation_mk μ γ x).symm
  -- The linear map underlying `f` is the one it is constructed from, by definition.
  have hf : f.toLinearMap = ((P.corootSpan ℤ).comap P.coweightLattice.subtype).mkQ := rfl
  have h := f.ker_coinvariantsMk_comp_of_surjective (Submodule.mkQ_surjective _)
  rw [hf, Submodule.ker_mkQ] at h
  ext x
  rw [← h, LinearMap.mem_ker, LinearMap.mem_ker, coweightCoinvariantsMk_apply,
    LinearMap.comp_apply, Submodule.mkQ_apply]

variable {P} in
/-- The elements of the coroot lattice have the class zero in the coinvariants. -/
theorem coweightCoinvariantsMk_eq_zero_of_mem_corootSpan {x : P.coweightLattice}
    (hx : (x : N) ∈ P.corootSpan ℤ) : P.coweightCoinvariantsMk μ x = 0 := by
  rw [← LinearMap.mem_ker, ker_coweightCoinvariantsMk]
  exact Submodule.mem_sup_left hx

variable {P μ} in
/-- **Coweights congruent up to a coboundary have the same class.** If `g` is the action of an
element of `Γ` and `z` is congruent to `x + (g⁻¹ r - r)` modulo the coroot lattice, for `x`, `z` and
`r` in the coweight lattice, then `z` and `x` have the same class in the coinvariants. -/
theorem coweightCoinvariantsMk_eq_of_sub_mem_corootSpan {g : P.Aut} (hg : g ∈ MonoidHom.mrange μ)
    {x z r : N} (hx : x ∈ P.coweightLattice) (hz : z ∈ P.coweightLattice)
    (hr : r ∈ P.coweightLattice) (h : z - (x + (g.coweightEquiv r - r)) ∈ P.corootSpan ℤ) :
    P.coweightCoinvariantsMk μ ⟨z, hz⟩ = P.coweightCoinvariantsMk μ ⟨x, hx⟩ := by
  let r' : P.coweightLattice := ⟨_, g.coweightEquiv_apply_mem_coweightLattice hr⟩
  -- The class of `g⁻¹ r` is that of `r`.
  have hr' : P.coweightCoinvariantsMk μ r' = P.coweightCoinvariantsMk μ ⟨r, hr⟩ := by
    rw [← P.coweightCoinvariantsMk_coweightLatticeHom hg r']
    exact congrArg _ (Subtype.ext (by simp [r']))
  have h' := coweightCoinvariantsMk_eq_zero_of_mem_corootSpan μ
    (x := ⟨z, hz⟩ - (⟨x, hx⟩ + (r' - ⟨r, hr⟩))) (by simpa [r'] using h)
  rwa [map_sub, map_add, map_sub, hr', sub_self, add_zero, sub_eq_zero] at h'

end RootPairing
