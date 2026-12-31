/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.SumProd
import TauCeti.LinearAlgebra.Pi.Prod

/-!
# Character lattices of products of split tori

The character lattice of a finite product of split tori is the product of the character lattices of
the factors. This file presents it as a standard lattice, by an isomorphism `φ`, and gives the maps
of character groups of the projections to the factors and of the embeddings of the factors.

The product `(∏ k, S k) × 𝔾ₘᵐ` of split tori with one more split torus is the product, over
`Option κ`, of the family with the member `𝔾ₘᵐ` at `none` and `S k` at `some k`. The isomorphism `φ`
for this family is obtained from one on the product of the two lattices.

## Main definitions

* `TauCeti.SplitTorus.piInclusion` and `TauCeti.SplitTorus.piProjection`: the character maps of the
  projection of a product of split tori to a factor, and of the embedding of a factor.
* `TauCeti.SplitTorus.piLatticeEquiv`: a product of standard lattices is a standard lattice.
* `AddEquiv.prodTorusLatticeEquiv`: an isomorphism `φ` for `(∏ k, S k) × 𝔾ₘᵐ`, as one for the family
  over `Option κ`.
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

/-! ### Products with a split torus -/

/-- The ranks of the factors of `(∏ k, S k) × 𝔾ₘᵐ`, indexed by `Option κ`, for split tori `S k` of
ranks `r k`: the rank `m` at `none` and `r k` at `some k`. -/
abbrev prodTorusFactorRank (m : ℕ) (r : κ → ℕ) : Option κ → ℕ
  | none => m
  | some k => r k

end SplitTorus

end TauCeti

namespace AddEquiv

open TauCeti TauCeti.SplitTorus

variable {κ : Type*} {r : κ → ℕ} {m n : ℕ}
  (φ : ((∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) × (ULift.{u} (Fin m) →₀ ℤ)) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- The isomorphism `φ` for the family over `Option κ`: the presentation of the product, over
`Option κ`, of the character lattices of the factors of `(∏ k, S k) × 𝔾ₘᵐ` as the standard lattice
of rank `n`. -/
noncomputable def prodTorusLatticeEquiv :
    (∀ o, ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ) :=
  ((LinearEquiv.piOptionEquivProd ℤ).trans (LinearEquiv.prodComm ℤ _ _)).toAddEquiv.trans φ

@[simp]
theorem prodTorusLatticeEquiv_apply (x : ∀ o, ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) :
    φ.prodTorusLatticeEquiv x = φ (fun k ↦ x (some k), x none) := by
  simp [prodTorusLatticeEquiv]

/-- The component at `some k` of a character of the product torus is its restriction to `S k`. -/
@[simp]
theorem prodTorusLatticeEquiv_symm_apply_some (χ : ULift.{u} (Fin n) →₀ ℤ) (k : κ) :
    φ.prodTorusLatticeEquiv.symm χ (some k) = (φ.symm χ).1 k := by
  simp [prodTorusLatticeEquiv]

/-- The component at `none` of a character of the product torus is its restriction to `𝔾ₘᵐ`. -/
@[simp]
theorem prodTorusLatticeEquiv_symm_apply_none (χ : ULift.{u} (Fin n) →₀ ℤ) :
    φ.prodTorusLatticeEquiv.symm χ none = (φ.symm χ).2 := by
  simp [prodTorusLatticeEquiv]

/-- The character map of the embedding of `S k` in `(∏ k, S k) × 𝔾ₘᵐ`. -/
@[simp]
theorem piProjection_prodTorusLatticeEquiv_some (k : κ) :
    piProjection φ.prodTorusLatticeEquiv (some k) =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative
        (((Pi.evalAddMonoidHom (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k).comp
          (AddMonoidHom.fst _ _)).comp φ.symm.toAddMonoidHom)) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  exact (piProjection_ofAdd φ.prodTorusLatticeEquiv (some k) χ).trans
    (congrArg Multiplicative.ofAdd (prodTorusLatticeEquiv_symm_apply_some φ χ k))

/-- The character map of the embedding of `𝔾ₘᵐ` in `(∏ k, S k) × 𝔾ₘᵐ`. -/
@[simp]
theorem piProjection_prodTorusLatticeEquiv_none :
    piProjection φ.prodTorusLatticeEquiv none =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative
        ((AddMonoidHom.snd _ _).comp φ.symm.toAddMonoidHom)) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  exact (piProjection_ofAdd φ.prodTorusLatticeEquiv none χ).trans
    (congrArg Multiplicative.ofAdd (prodTorusLatticeEquiv_symm_apply_none φ χ))

variable [DecidableEq κ]

/-- A character of `S k` as a character of the product torus. This is not a simp lemma:
`AddEquiv.prodTorusLatticeEquiv_apply` already rewrites its left-hand side. -/
theorem prodTorusLatticeEquiv_single_some (k : κ) (χ : ULift.{u} (Fin (r k)) →₀ ℤ) :
    φ.prodTorusLatticeEquiv (Pi.single (some k) χ) = φ (Pi.single k χ, 0) := by
  simp [prodTorusLatticeEquiv, LinearEquiv.piOptionEquivProd_single_some,
    -LinearEquiv.piOptionEquivProd_apply]

/-- A character of `𝔾ₘᵐ` as a character of the product torus. This is not a simp lemma:
`AddEquiv.prodTorusLatticeEquiv_apply` already rewrites its left-hand side. -/
theorem prodTorusLatticeEquiv_single_none (χ : ULift.{u} (Fin m) →₀ ℤ) :
    φ.prodTorusLatticeEquiv (Pi.single none χ) = φ (0, χ) := by
  simp [prodTorusLatticeEquiv, LinearEquiv.piOptionEquivProd_single_none,
    -LinearEquiv.piOptionEquivProd_apply]

/-- The character map of the projection of `(∏ k, S k) × 𝔾ₘᵐ` to `S k`. -/
@[simp]
theorem piInclusion_prodTorusLatticeEquiv_some (k : κ) :
    piInclusion φ.prodTorusLatticeEquiv (some k) =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
        ((AddMonoidHom.inl _ _).comp
          (AddMonoidHom.single (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k)))) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  exact (piInclusion_ofAdd φ.prodTorusLatticeEquiv (some k) χ).trans
    (congrArg Multiplicative.ofAdd (prodTorusLatticeEquiv_single_some φ k χ))

/-- The character map of the projection of `(∏ k, S k) × 𝔾ₘᵐ` to `𝔾ₘᵐ`. -/
@[simp]
theorem piInclusion_prodTorusLatticeEquiv_none :
    piInclusion φ.prodTorusLatticeEquiv none =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
        (AddMonoidHom.inr _ _))) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  exact (piInclusion_ofAdd φ.prodTorusLatticeEquiv none χ).trans
    (congrArg Multiplicative.ofAdd (prodTorusLatticeEquiv_single_none φ χ))

end AddEquiv
