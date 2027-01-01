/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Basic
public import TauCeti.NumberTheory.ArtinRepresentation.LocalPolynomial.Basic
public import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification

import TauCeti.Algebra.Polynomial.Reverse.Involution
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.ArtinRepresentation.Semisimple
import TauCeti.NumberTheory.GaloisRepresentation.GlobalRamification.OpenKernel
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Chebotarev
import TauCeti.RepresentationTheory.Charpoly

/-!
# Local polynomials of Artin representations at unramified places

Let `ρ` be an Artin representation of a number field `F` on `V`. The kernel of `ρ` is open, so `ρ`
is unramified at almost all finite places. At such a place the inertia invariants are all of `V`,
and the local polynomial `det(1 - T Φ | Vᴵ)` is the reversed characteristic polynomial of `ρ(Φ)`,
for every arithmetic Frobenius element `Φ` above the place.

It follows that `ρ` is determined up to equivalence by its local polynomials at almost all places,
or at the places of any set of Dirichlet density one: the Frobenius elements above such a set are
dense in the absolute Galois group, by the Chebotarev density theorem, and Artin representations
with the same character are equivalent.

## Main results

* `TauCeti.ArtinRep.eventually_isUnramifiedAt`: an Artin representation is unramified at almost all
  finite places.
* `TauCeti.ArtinRep.inertiaInvariants_eq_top_iff`: the inertia invariants at a prime are the whole
  space exactly if the inertia group acts trivially.
* `TauCeti.ArtinRep.localPolynomial_eq_reverse_charpoly_toRepresentation`: the local polynomial at
  an unramified place.
* `TauCeti.ArtinRep.localPolynomial_eq_iff_charpoly_eq`: at a place where two Artin representations
  are unramified, their local polynomials agree exactly if the characteristic polynomials of a
  Frobenius element do.
* `TauCeti.ArtinRep.nonempty_equiv_of_localPolynomial_eq`,
  `TauCeti.ArtinRep.nonempty_equiv_iff_eventually_localPolynomial_eq`: recognition of Artin
  representations by their local polynomials.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §10.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ENS 7 (1974), Lemme 3.2.
-/

public section

open Filter IsDedekindDomain NumberField Polynomial

namespace TauCeti.ArtinRep

variable {F : Type*} [Field F] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : ArtinRep F V} {v : HeightOneSpectrum (𝓞 F)}

/-- The inertia invariants at a prime are the whole space exactly if the inertia group at that prime
acts trivially. -/
theorem inertiaInvariants_eq_top_iff
    {Q : Ideal (integralClosure (𝓞 F) (AlgebraicClosure F))} :
    ρ.inertiaInvariants Q = ⊤ ↔ GaloisRep.inertiaGroup F Q ≤ ρ.ker := by
  simp only [Submodule.eq_top_iff', mem_inertiaInvariants_iff, ← ker_toRepresentation,
    IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_ker, LinearMap.ext_iff, one_apply_eq_self]
  exact ⟨fun h _ hs x ↦ h x _ hs, fun h x _ hs ↦ h hs x⟩

variable [NumberField F]

/-- **An Artin representation is unramified at almost all finite places**, since its kernel is
open. -/
theorem eventually_isUnramifiedAt (ρ : ArtinRep F V) :
    ∀ᶠ v in cofinite, ρ.toContinuousRep.IsUnramifiedAt v := by
  have h := ContinuousRep.finite_ramificationSet_of_isOpen_ker (ρ := ρ.toContinuousRep) <| by
    rw [toRepresentation_toContinuousRep, ker_toRepresentation]
    exact ρ.isOpen_ker
  exact h.eventually_cofinite_notMem.mono fun _ ↦ ContinuousRep.notMem_ramificationSet_iff.1

/-- **The local polynomial at an unramified place** is `det(1 - T ρ(Φ))`, for every arithmetic
Frobenius element `Φ` above the place. -/
theorem localPolynomial_eq_reverse_charpoly_toRepresentation
    (hv : ρ.toContinuousRep.IsUnramifiedAt v) {σ : Field.absoluteGaloisGroup F}
    (hσ : σ ∈ GaloisRep.frobeniusSet {v}) :
    ρ.localPolynomial v = (ρ.toRepresentation σ).charpoly.reverse := by
  obtain ⟨_, rfl, Q, hQ, hQv, hσ⟩ := GaloisRep.mem_frobeniusSet.1 hσ
  have := hQ.isPrime
  have htop : ρ.inertiaInvariants Q = ⊤ := by
    rw [inertiaInvariants_eq_top_iff, ← ker_toRepresentation, ← toRepresentation_toContinuousRep]
    exact ContinuousRep.isUnramifiedAt_iff.1 hv Q hQ hQv
  rw [ρ.localPolynomial_eq_reverse_charpoly _ hQv hσ,
    ← (LinearEquiv.ofTop _ htop).charpoly_conj (ρ.frobeniusOnInertiaInvariants hσ)]
  congr 2
  ext x
  simp [LinearEquiv.conj_apply]

/-- Two Artin representations that are unramified at `v` have the same local polynomial at `v`
exactly if a given arithmetic Frobenius element above `v` has the same characteristic polynomial in
both. -/
theorem localPolynomial_eq_iff_charpoly_eq {τ : ArtinRep F W}
    (hρ : ρ.toContinuousRep.IsUnramifiedAt v) (hτ : τ.toContinuousRep.IsUnramifiedAt v)
    {σ : Field.absoluteGaloisGroup F} (hσ : σ ∈ GaloisRep.frobeniusSet {v}) :
    ρ.localPolynomial v = τ.localPolynomial v ↔
      (ρ.toRepresentation σ).charpoly = (τ.toRepresentation σ).charpoly := by
  rw [localPolynomial_eq_reverse_charpoly_toRepresentation hρ hσ,
    localPolynomial_eq_reverse_charpoly_toRepresentation hτ hσ]
  exact reverse_inj_of_coeff_zero_ne_zero
    (LinearMap.isUnit_iff_coeff_zero_charpoly_ne_zero.1 ((Group.isUnit σ).map _))
    (LinearMap.isUnit_iff_coeff_zero_charpoly_ne_zero.1 ((Group.isUnit σ).map _))

/-- **Recognition of Artin representations by local polynomials**: two Artin representations with
the same local polynomial at every place of a set of Dirichlet density one are equivalent. -/
theorem nonempty_equiv_of_localPolynomial_eq {τ : ArtinRep F W} {S : Set (HeightOneSpectrum (𝓞 F))}
    (hS : NumberField.Set.HasDirichletDensity S 1)
    (h : ∀ v ∈ S, ρ.localPolynomial v = τ.localPolynomial v) :
    Nonempty (ρ.toRepresentation.Equiv τ.toRepresentation) := by
  have hU := hS.inter_of_hasDirichletDensity_one <|
    NumberField.Set.hasDirichletDensity_one_of_finite_compl
      (S := {v | ρ.toContinuousRep.IsUnramifiedAt v ∧ τ.toContinuousRep.IsUnramifiedAt v}) <|
      eventually_cofinite.1 (ρ.eventually_isUnramifiedAt.and τ.eventually_isUnramifiedAt)
  refine (nonempty_equiv_iff_character_eq ρ τ).2 <| DFunLike.coe_injective <|
    ρ.character.continuous.ext_on (GaloisRep.dense_frobeniusSet hU) τ.character.continuous
      fun σ hσ ↦ ?_
  obtain ⟨v, ⟨hvS, hρ, hτ⟩, hσ⟩ := GaloisRep.mem_frobeniusSet.1 hσ
  rw [character_apply, character_apply, ← toRepresentation_apply_eq_coe,
    ← toRepresentation_apply_eq_coe]
  exact LinearMap.trace_eq_of_charpoly_eq <| (localPolynomial_eq_iff_charpoly_eq hρ hτ
    (GaloisRep.mem_frobeniusSet.2 ⟨v, rfl, hσ⟩)).1 (h v hvS)

/-- **An Artin representation is determined by its local polynomials at almost all places**: two
Artin representations are equivalent exactly if their local polynomials agree at almost all finite
places. -/
theorem nonempty_equiv_iff_eventually_localPolynomial_eq {τ : ArtinRep F W} :
    Nonempty (ρ.toRepresentation.Equiv τ.toRepresentation) ↔
      ∀ᶠ v in cofinite, ρ.localPolynomial v = τ.localPolynomial v := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ nonempty_equiv_of_localPolynomial_eq
    (S := {v | ρ.localPolynomial v = τ.localPolynomial v})
    (NumberField.Set.hasDirichletDensity_one_of_finite_compl (eventually_cofinite.1 h))
    fun _ hv ↦ hv⟩
  filter_upwards [ρ.eventually_isUnramifiedAt, τ.eventually_isUnramifiedAt] with v hρ hτ
  obtain ⟨σ, hσ⟩ := GaloisRep.exists_mem_frobeniusSet_singleton v
  exact (localPolynomial_eq_iff_charpoly_eq hρ hτ hσ).2 (e.charpoly_apply_eq σ)

end TauCeti.ArtinRep
