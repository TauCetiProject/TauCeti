/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# Character lattices of products of split tori

The character lattice of a finite product of split tori is the product of the character lattices of
the factors. This file presents it as a standard lattice, by an isomorphism `φ`, and gives the maps
of character groups of the projections to the factors and of the embeddings of the factors.

## Main definitions

* `TauCeti.SplitTorus.piInclusion` and `TauCeti.SplitTorus.piProjection`: the character maps of the
  projection of a product of split tori to a factor, and of the embedding of a factor.
* `TauCeti.SplitTorus.piLatticeEquiv`: a product of standard lattices is a standard lattice.

## Main results

* `TauCeti.SplitTorus.piInclusion_injective`: the character groups of the factors embed in that of
  the product.
* `TauCeti.SplitTorus.pairwise_disjoint_range_piInclusion`: the images of the character groups of
  two different factors meet only in the trivial character.
-/

public section

open CategoryTheory

universe u

namespace TauCeti

namespace SplitTorus

variable {κ : Type*} [DecidableEq κ] {r : κ → ℕ} {n : ℕ}
  (φ : (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- Let `φ` present the standard lattice of rank `n` as the product of the standard lattices of
ranks `r k`. This is the inclusion of the factor `k`, on character groups: the character group map
of the projection of a product of split tori to its factor `k`. -/
noncomputable def piInclusion (k : κ) :
    characterGroup (ULift.{u} (Fin (r k))) ⟶ characterGroup (ULift.{u} (Fin n)) :=
  FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative
    (φ.toAddMonoidHom.comp (AddMonoidHom.single (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k)))

/-- The inclusion of the factor `k` extends a character by `0` to the other factors. -/
@[simp]
theorem piInclusion_ofAdd (k : κ) (χ : ULift.{u} (Fin (r k)) →₀ ℤ) :
    (piInclusion φ k).hom.hom (.ofAdd χ) = .ofAdd (φ (Pi.single k χ)) :=
  (rfl)

/-- Pullback along the projection to a factor is injective on character groups. -/
theorem piInclusion_injective (k : κ) : Function.Injective (piInclusion φ k).hom.hom := by
  intro (χ : Multiplicative (_ →₀ ℤ)) (ψ : Multiplicative (_ →₀ ℤ)) h
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  obtain ⟨ψ, rfl⟩ := Multiplicative.ofAdd.surjective ψ
  have h := (piInclusion_ofAdd φ k χ).symm.trans (h.trans (piInclusion_ofAdd φ k ψ))
  exact congrArg _ (Pi.single_injective k (φ.injective (Multiplicative.ofAdd.injective h)))

/-- The images of the character groups of two different factors meet only in the trivial
character. -/
theorem pairwise_disjoint_range_piInclusion :
    Pairwise fun j k ↦
      Disjoint (piInclusion φ j).hom.hom.range (piInclusion φ k).hom.hom.range := by
  refine fun j k hjk ↦ Subgroup.disjoint_def.2 ?_
  rintro _ ⟨(χ : Multiplicative (_ →₀ ℤ)), rfl⟩ ⟨(ψ : Multiplicative (_ →₀ ℤ)), h⟩
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  obtain ⟨ψ, rfl⟩ := Multiplicative.ofAdd.surjective ψ
  have h := (piInclusion_ofAdd φ k ψ).symm.trans (h.trans (piInclusion_ofAdd φ j χ))
  have hχ : 0 = χ := by
    simpa [hjk] using congrFun (φ.injective (Multiplicative.ofAdd.injective h)) j
  rw [← hχ, ofAdd_zero]
  exact map_one _

/-- A reparametrization `ψ` of the standard lattice composes with the inclusion of a factor. -/
theorem piInclusion_trans (ψ : (ULift.{u} (Fin n) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ)) (k : κ) :
    piInclusion (φ.trans ψ) k = piInclusion φ k ≫ (FGCommGrpCat.ofHom (AddEquiv.toMultiplicative ψ :
      Multiplicative (ULift.{u} (Fin n) →₀ ℤ) →* Multiplicative (ULift.{u} (Fin n) →₀ ℤ)) :
        characterGroup (ULift.{u} (Fin n)) ⟶ characterGroup (ULift.{u} (Fin n))) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  rw [FGCommGrpCat.hom_hom_comp, MonoidHom.comp_apply]
  refine (piInclusion_ofAdd (φ.trans ψ) k χ).trans
    (.trans ?_ (congrArg _ (piInclusion_ofAdd φ k χ)).symm)
  rw [AddEquiv.trans_apply]
  exact (AddEquiv.toMultiplicative_apply_apply ψ _).symm

omit [DecidableEq κ] in
/-- The projection to the factor `k`, on character groups: the character group map of the embedding
of the factor `k` in a product of split tori. -/
noncomputable def piProjection (k : κ) :
    characterGroup (ULift.{u} (Fin n)) ⟶ characterGroup (ULift.{u} (Fin (r k))) :=
  FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative
    ((Pi.evalAddMonoidHom (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k).comp φ.symm.toAddMonoidHom))

omit [DecidableEq κ] in
/-- The projection to the factor `k` takes the component at `k` of a character. -/
@[simp]
theorem piProjection_ofAdd (k : κ) (χ : ULift.{u} (Fin n) →₀ ℤ) :
    (piProjection φ k).hom.hom (.ofAdd χ) = .ofAdd (φ.symm χ k) :=
  (rfl)

/-- The standard lattice of rank `n` as the product of the standard lattices of ranks `r k`, for a
bijection `e` of the coordinates. -/
noncomputable def piLatticeEquiv {κ : Type*} [Fintype κ] {r : κ → ℕ} {n : ℕ}
    (e : (Σ k, Fin (r k)) ≃ Fin n) :
    (∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) ≃ₗ[ℤ] (ULift.{u} (Fin n) →₀ ℤ) :=
  (Finsupp.sigmaFinsuppLEquivPiFinsupp ℤ).symm ≪≫ₗ
    Finsupp.domLCongr ((Equiv.sigmaCongrRight fun _ ↦ Equiv.ulift).trans (e.trans Equiv.ulift.symm))

/-- The coordinate at `e ⟨k, i⟩` of a tuple of lattice elements is the coordinate at `i` of its
component at `k`. -/
@[simp]
theorem piLatticeEquiv_apply {κ : Type*} [Fintype κ] {r : κ → ℕ} {n : ℕ}
    (e : (Σ k, Fin (r k)) ≃ Fin n) (χ : ∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) (k : κ)
    (i : Fin (r k)) : piLatticeEquiv e χ ⟨e ⟨k, i⟩⟩ = χ k ⟨i⟩ := by
  simp only [piLatticeEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.ulift_apply, Equiv.symm_apply_apply, Finsupp.sigmaFinsuppLEquivPiFinsupp_symm_apply]
  -- What is left is that `Equiv.sigmaCongrRight` acts on the second component.
  rfl

/-- The coordinate at `i` of the component at `k` of an element of the standard lattice is its
coordinate at `e ⟨k, i⟩`. -/
@[simp]
theorem piLatticeEquiv_symm_apply {κ : Type*} [Fintype κ] {r : κ → ℕ} {n : ℕ}
    (e : (Σ k, Fin (r k)) ≃ Fin n) (χ : ULift.{u} (Fin n) →₀ ℤ) (k : κ) (i : Fin (r k)) :
    (piLatticeEquiv e).symm χ k ⟨i⟩ = χ ⟨e ⟨k, i⟩⟩ := by
  rw [← piLatticeEquiv_apply, LinearEquiv.apply_symm_apply]

end SplitTorus

end TauCeti
