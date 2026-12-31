/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Product
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Torus
public import TauCeti.LinearAlgebra.RootSystem.Empty
public import TauCeti.LinearAlgebra.RootSystem.ProdTorus
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.LinearAlgebra.Pi.Prod
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# The split maximal torus of a product with a split torus

Let `G k`, for `k` in a finite type, be affine groups over a ring `R`, each with a split maximal
torus `T k`. This file treats the product `(∏ k, G k) × 𝔾ₘᵐ` with a split torus. Its split maximal
torus is the product of the `T k` and `𝔾ₘᵐ`. If `P k` is a root datum on the character lattice of
`T k`, then the root datum of the product is the product of the orthogonal sum of the `P k` with the
root datum of a torus (`RootPairing.prodTorus`).

The group is the product, over `Option κ`, of the family with the member `𝔾ₘᵐ` at `none` and `G k`
at `some k`, so its projections and embeddings are those of `CommHopfAlgCat.iteratedTensorProduct`.
The tori, lattices and root data of this family are given in the same way, and
`TauCeti.SplitMaximalTorus.prodTorus_eq_pi` reduces statements to
`TauCeti.SplitMaximalTorus.pi`.

## Main definitions

* `TauCeti.SplitMaximalTorus.prodTorusFactor`: the family of factors of `(∏ k, G k) × 𝔾ₘᵐ`.
* `TauCeti.SplitMaximalTorus.prodTorus`: the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ`.
* `TauCeti.SplitMaximalTorus.prodTorusFactorTorus` and
  `TauCeti.SplitMaximalTorus.prodTorusFactorRootDatum`: the split maximal tori and the root data of
  the factors.
* `TauCeti.SplitMaximalTorus.prodTorusRootDatumEquiv`: the root datum of `(∏ k, G k) × 𝔾ₘᵐ` as the
  orthogonal sum of those of the factors.

## Main results

* `TauCeti.SplitMaximalTorus.smooth_iteratedTensorProduct_prodTorusFactor`: the product is smooth if
  the `G k` are.
* `TauCeti.SplitMaximalTorus.includeFactor_some_prodTorus_coordinateMap` and
  `TauCeti.SplitMaximalTorus.includeFactor_none_prodTorus_coordinateMap`: the projections of the
  split maximal torus to the factors.
* `TauCeti.SplitMaximalTorus.eq_prodTorus_iff`: the torus is determined by its projections.
* `TauCeti.SplitMaximalTorus.definingIdeal_prodTorus`: the ideal of the torus.
* `TauCeti.SplitMaximalTorus.corootPoints_prodTorus`: the coroot of a root of a factor is the coroot
  of this factor, followed by its embedding.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13 (split
  reductive groups).
-/

public section

open CategoryTheory

universe u v w x

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] {κ : Type*}

/-! ### The group -/

/-- **The factors of `(∏ k, G k) × 𝔾ₘᵐ`**, indexed by `Option κ`: the split torus of rank `m` at
`none` and `G k` at `some k`. The product is `CommHopfAlgCat.iteratedTensorProduct` of this
family. -/
noncomputable abbrev prodTorusFactor (H : κ → CommHopfAlgCat.{u} R) (m : ℕ) :
    Option κ → CommHopfAlgCat.{u} R
  | none => (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin m)))).obj
  | some k => H k

variable (H : κ → CommHopfAlgCat.{u} R) (m : ℕ)

instance finiteType_prodTorusFactor [∀ k, Algebra.FiniteType R (H k)] :
    ∀ o, Algebra.FiniteType R (prodTorusFactor H m o)
  | none => (DiagonalizableGroup.coordinateRing R
      (SplitTorus.characterGroup (ULift.{u} (Fin m)))).property
  | some k => inferInstanceAs (Algebra.FiniteType R (H k))

/-- The product of smooth affine groups with a split torus is smooth. -/
theorem smooth_iteratedTensorProduct_prodTorusFactor [Finite κ] (h : ∀ k, Algebra.Smooth R (H k)) :
    Algebra.Smooth R (CommHopfAlgCat.iteratedTensorProduct.{u, u} R (prodTorusFactor H m)) :=
  CommHopfAlgCat.smooth_iteratedTensorProduct.{u, u} R _ fun
    | none => SplitTorus.algebraSmooth_coordinateRing R _
    | some k => h k

/-! ### The split maximal torus -/

variable {H m} [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}
  (T : ∀ k, SplitMaximalTorus R (H k) (r k))
  (φ : ((∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) × (ULift.{u} (Fin m) →₀ ℤ)) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- The ranks of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
abbrev prodTorusFactorRank (m : ℕ) (r : κ → ℕ) : Option κ → ℕ
  | none => m
  | some k => r k

/-- The split maximal tori of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
noncomputable abbrev prodTorusFactorTorus :
    ∀ o : Option κ, SplitMaximalTorus R (prodTorusFactor H m o) (prodTorusFactorRank m r o)
  | none => SplitTorus.splitMaximalTorus R m
  | some k => T k

/-- The isomorphism `φ` for the family `TauCeti.SplitMaximalTorus.prodTorusFactor`: the presentation
of the product, over `Option κ`, of the character lattices of the factors as the standard lattice of
rank `n`. -/
noncomputable def prodTorusLatticeEquiv :
    (∀ o, ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ) :=
  ((LinearEquiv.piOptionEquivProd ℤ).trans (LinearEquiv.prodComm ℤ _ _)).toAddEquiv.trans φ

@[simp]
theorem prodTorusLatticeEquiv_apply (x : ∀ o, ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) :
    prodTorusLatticeEquiv φ x = φ (fun k ↦ x (some k), x none) := by
  simp [prodTorusLatticeEquiv]

variable [DecidableEq κ]

/-- A character of `T k` as a character of the product torus. This is not a simp lemma:
`TauCeti.SplitMaximalTorus.prodTorusLatticeEquiv_apply` already rewrites its left-hand side. -/
theorem prodTorusLatticeEquiv_single_some (k : κ) (χ : ULift.{u} (Fin (r k)) →₀ ℤ) :
    prodTorusLatticeEquiv φ (Pi.single (some k) χ) = φ (Pi.single k χ, 0) := by
  simpa [prodTorusLatticeEquiv] using congrArg (φ ∘ Prod.swap)
    (LinearEquiv.piOptionEquivProd_single_some ℤ
      (M := fun o ↦ ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) k χ)

/-- A character of `𝔾ₘᵐ` as a character of the product torus. This is not a simp lemma:
`TauCeti.SplitMaximalTorus.prodTorusLatticeEquiv_apply` already rewrites its left-hand side. -/
theorem prodTorusLatticeEquiv_single_none (χ : ULift.{u} (Fin m) →₀ ℤ) :
    prodTorusLatticeEquiv φ (Pi.single none χ) = φ (0, χ) := by
  simpa [prodTorusLatticeEquiv] using congrArg (φ ∘ Prod.swap)
    (LinearEquiv.piOptionEquivProd_single_none ℤ
      (M := fun o ↦ ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) χ)

private theorem piInclusion_prodTorusLatticeEquiv_some (k : κ) :
    SplitTorus.piInclusion (prodTorusLatticeEquiv φ) (some k) =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
        ((AddMonoidHom.inl _ _).comp
          (AddMonoidHom.single (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k)))) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  exact (SplitTorus.piInclusion_ofAdd (prodTorusLatticeEquiv φ) (some k) χ).trans
    (congrArg Multiplicative.ofAdd (prodTorusLatticeEquiv_single_some φ k χ))

private theorem piInclusion_prodTorusLatticeEquiv_none :
    SplitTorus.piInclusion (prodTorusLatticeEquiv φ) none =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
        (AddMonoidHom.inr _ _))) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  exact (SplitTorus.piInclusion_ofAdd (prodTorusLatticeEquiv φ) none χ).trans
    (congrArg Multiplicative.ofAdd (prodTorusLatticeEquiv_single_none φ χ))

variable [Finite κ]

/-- **The split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ`**: the product of the split maximal tori `T k`
and the split torus of rank `m`. The isomorphism `φ` presents its character lattice as the standard
lattice of rank `n`. -/
noncomputable def prodTorus : SplitMaximalTorus R
    (CommHopfAlgCat.iteratedTensorProduct.{u, u} R (prodTorusFactor H m)) n :=
  .pi (prodTorusFactorTorus T) (prodTorusLatticeEquiv φ)

/-- The split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ` is the product, over `Option κ`, of those of its
factors. -/
theorem prodTorus_eq_pi :
    prodTorus T φ = .pi (prodTorusFactorTorus T) (prodTorusLatticeEquiv φ) :=
  (rfl)

/-- The projection of the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ` to `G k` is the projection of
split tori given by the inclusion of the character lattice of `T k`. -/
@[reassoc (attr := simp)]
theorem includeFactor_some_prodTorus_coordinateMap (k : κ) :
    CommHopfAlgCat.includeFactor.{u, u} R (prodTorusFactor H m) (some k) ≫
        (prodTorus T φ).coordinateMap =
      (T k).coordinateMap ≫ (DiagonalizableGroup.coordinateMap R
        (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
          ((AddMonoidHom.inl _ _).comp
            (AddMonoidHom.single (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k)))) :
          SplitTorus.characterGroup (ULift.{u} (Fin (r k))) ⟶
            SplitTorus.characterGroup (ULift.{u} (Fin n)))).hom := by
  refine (includeFactor_pi_coordinateMap (prodTorusFactorTorus T) (prodTorusLatticeEquiv φ)
    (some k)).trans ?_
  rw [piInclusion_prodTorusLatticeEquiv_some]

/-- The projection of the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ` to `𝔾ₘᵐ` is given by the
inclusion of the standard lattice of rank `m` in the character lattice. -/
@[reassoc (attr := simp)]
theorem includeFactor_none_prodTorus_coordinateMap :
    CommHopfAlgCat.includeFactor.{u, u} R (prodTorusFactor H m) none ≫
        (prodTorus T φ).coordinateMap =
      (DiagonalizableGroup.coordinateMap R
        (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
          (AddMonoidHom.inr _ _))) :
          SplitTorus.characterGroup (ULift.{u} (Fin m)) ⟶
            SplitTorus.characterGroup (ULift.{u} (Fin n)))).hom := by
  refine (includeFactor_pi_coordinateMap (prodTorusFactorTorus T) (prodTorusLatticeEquiv φ)
    none).trans ?_
  rw [piInclusion_prodTorusLatticeEquiv_none]
  exact (congrArg (· ≫ _) (SplitTorus.splitMaximalTorus_coordinateMap R m)).trans
    (Category.id_comp _)

/-- The ideal of the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ` is generated by the ideals of the
`T k`: the factor `𝔾ₘᵐ` contributes the zero ideal. -/
theorem definingIdeal_prodTorus :
    (prodTorus T φ).definingIdeal = ⨆ k, (T k).definingIdeal.map
      (CommHopfAlgCat.includeFactor.{u, u} R (prodTorusFactor H m) (some k)).hom := by
  rw [prodTorus_eq_pi, definingIdeal_pi]
  refine HopfIdeal.ext fun x ↦ ?_
  rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal, HopfIdeal.iSup_toIdeal,
    HopfIdeal.iSup_toIdeal, iSup_option, SplitTorus.definingIdeal_splitMaximalTorus,
    HopfIdeal.map_bot, HopfIdeal.bot_toIdeal, bot_sup_eq]

/-- The split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ` is the only one whose projections to the `G k` are
the `T k` with their coordinates and whose projection to `𝔾ₘᵐ` is the standard one. -/
theorem eq_prodTorus_iff {S : SplitMaximalTorus R
    (CommHopfAlgCat.iteratedTensorProduct.{u, u} R (prodTorusFactor H m)) n} :
    S = prodTorus T φ ↔
      (∀ k, CommHopfAlgCat.includeFactor.{u, u} R (prodTorusFactor H m) (some k) ≫
          S.coordinateMap =
        (T k).coordinateMap ≫ (DiagonalizableGroup.coordinateMap R
          (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
            ((AddMonoidHom.inl _ _).comp
              (AddMonoidHom.single (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k)))) :
            SplitTorus.characterGroup (ULift.{u} (Fin (r k))) ⟶
              SplitTorus.characterGroup (ULift.{u} (Fin n)))).hom) ∧
      CommHopfAlgCat.includeFactor.{u, u} R (prodTorusFactor H m) none ≫ S.coordinateMap =
        (DiagonalizableGroup.coordinateMap R
          (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
            (AddMonoidHom.inr _ _))) :
            SplitTorus.characterGroup (ULift.{u} (Fin m)) ⟶
              SplitTorus.characterGroup (ULift.{u} (Fin n)))).hom := by
  refine ⟨?_, fun ⟨h, h₀⟩ ↦ ext <|
    CommHopfAlgCat.iteratedTensorProduct_hom_ext.{u, u} R (prodTorusFactor H m) fun
      | none => h₀.trans (includeFactor_none_prodTorus_coordinateMap T φ).symm
      | some k => (h k).trans (includeFactor_some_prodTorus_coordinateMap T φ k).symm⟩
  rintro rfl
  exact ⟨includeFactor_some_prodTorus_coordinateMap T φ,
    includeFactor_none_prodTorus_coordinateMap T φ⟩

/-- A reparametrization of the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ` changes the presentation of
the character lattice. -/
@[simp]
theorem reindex_prodTorus (ψ : (ULift.{u} (Fin n) →₀ ℤ) ≃+ (ULift.{u} (Fin n) →₀ ℤ)) :
    (prodTorus T φ).reindex ψ = prodTorus T (φ.trans ψ) := by
  rw [prodTorus_eq_pi, prodTorus_eq_pi, reindex_pi]
  exact congrArg _ (AddEquiv.ext fun x ↦ by simp)

/-! ### Root data and coroots -/

section RootDatum

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {H : κ → CommHopfAlgCat.{u} R}
  [∀ k, Algebra.FiniteType R (H k)] {m n : ℕ} {r : κ → ℕ} {T : ∀ k, SplitMaximalTorus R (H k) (r k)}
  {ι : κ → Type v} {Y : κ → Type w} [∀ k, AddCommGroup (Y k)]
  {P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k)}
  {Z : Type w} [AddCommGroup Z] {p : (ULift.{u} (Fin m) →₀ ℤ) →ₗ[ℤ] Z →ₗ[ℤ] ℤ} [p.IsPerfPair]
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}
  (e : ((RootPairing.pi P).prodTorus p).Equiv Q)

/-- The index types of the roots of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
abbrev prodTorusFactorIndex (ι : κ → Type v) : Option κ → Type v
  | none => PEmpty
  | some k => ι k

/-- The coweight lattices of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
abbrev prodTorusFactorCoweight (Y : κ → Type w) (Z : Type w) : Option κ → Type w
  | none => Z
  | some k => Y k

instance addCommGroupProdTorusFactorCoweight : ∀ o, AddCommGroup (prodTorusFactorCoweight Y Z o)
  | none => inferInstanceAs (AddCommGroup Z)
  | some k => inferInstanceAs (AddCommGroup (Y k))

instance isEmpty_prodTorusFactorIndex_none : IsEmpty (prodTorusFactorIndex ι none) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The root data of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
noncomputable abbrev prodTorusFactorRootDatum
    (P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k))
    (p : (ULift.{u} (Fin m) →₀ ℤ) →ₗ[ℤ] Z →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    ∀ o : Option κ, RootDatum (prodTorusFactorIndex ι o)
      (ULift.{u} (Fin (prodTorusFactorRank m r o)) →₀ ℤ) (prodTorusFactorCoweight Y Z o)
  | none => (RootPairing.ofIsEmpty PEmpty p : RootDatum PEmpty _ Z)
  | some k => P k

/-- The isomorphism `e` for the family `TauCeti.SplitMaximalTorus.prodTorusFactorRootDatum`: the
root datum `Q` of `(∏ k, G k) × 𝔾ₘᵐ` is the orthogonal sum, over `Option κ`, of those of the
factors. -/
noncomputable def prodTorusRootDatumEquiv :
    (RootPairing.pi (prodTorusFactorRootDatum P p)).Equiv Q :=
  RootPairing.Equiv.comp e (RootPairing.piOptionEquivProdTorus (prodTorusFactorRootDatum P p) p)

@[simp]
theorem prodTorusRootDatumEquiv_weightEquiv : (prodTorusRootDatumEquiv e).weightEquiv.toAddEquiv =
    prodTorusLatticeEquiv e.weightEquiv.toAddEquiv := by
  refine AddEquiv.ext fun x ↦ ?_
  rw [prodTorusLatticeEquiv_apply, prodTorusRootDatumEquiv, RootPairing.Equiv.weightEquiv_comp]
  exact congrArg e.weightEquiv ((RootPairing.Equiv.weightEquiv_apply _ x).trans
    (RootPairing.piOptionEquivProdTorus_weightMap_apply _ _ x))

@[simp]
theorem prodTorusRootDatumEquiv_indexEquiv (k : κ) (i : ι k) :
    (prodTorusRootDatumEquiv e).indexEquiv ⟨some k, i⟩ = e.indexEquiv ⟨k, i⟩ :=
  congrArg e.indexEquiv
    (RootPairing.piOptionEquivProdTorus_indexEquiv_mk (prodTorusFactorRootDatum P p) p k i)

@[simp]
theorem prodTorusRootDatumEquiv_coweightMap_apply_some (y : Y') (k : κ) :
    (prodTorusRootDatumEquiv e).coweightMap y (some k) = (e.coweightMap y).1 k :=
  RootPairing.piOptionEquivProdTorus_coweightMap_apply_some (prodTorusFactorRootDatum P p) p _ k

@[simp]
theorem prodTorusRootDatumEquiv_coweightMap_apply_none (y : Y') :
    (prodTorusRootDatumEquiv e).coweightMap y none = (e.coweightMap y).2 := by
  refine (RootPairing.piOptionEquivProdTorus_coweightMap_apply_none (prodTorusFactorRootDatum P p) p
    (e.coweightMap y)).trans ((LinearEquiv.symm_apply_eq _).2 (LinearMap.ext fun x ↦ ?_))
  exact congr($(RootPairing.ofIsEmpty_toLinearMap (ι := PEmpty) p) x (e.coweightMap y).2).symm

variable (T) in
/-- For the lattice isomorphism of an isomorphism of root data `e`, the split maximal torus of
`(∏ k, G k) × 𝔾ₘᵐ` is the product given by `TauCeti.SplitMaximalTorus.prodTorusRootDatumEquiv`. -/
theorem prodTorus_weightEquiv_eq_pi : prodTorus T e.weightEquiv.toAddEquiv =
    .pi (prodTorusFactorTorus T) (prodTorusRootDatumEquiv e).weightEquiv.toAddEquiv := by
  rw [prodTorus, prodTorusRootDatumEquiv_weightEquiv]

variable {A : Type x} [CommRing A] [Algebra R A]

variable (T) in
/-- The coroot of a root of the factor `G k` is the coroot of that factor, followed by the embedding
of the factor. -/
theorem corootPoints_prodTorus (k : κ) (i : ι k) (c : Aˣ) :
    (prodTorus T e.weightEquiv.toAddEquiv).corootPoints Q (e.indexEquiv ⟨k, i⟩) c =
      (CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) (some k)).hom.mapDomain
        ((T k).corootPoints (P k) i c) := by
  rw [prodTorus_weightEquiv_eq_pi, ← prodTorusRootDatumEquiv_indexEquiv]
  exact corootPoints_pi (prodTorusFactorTorus T) (prodTorusRootDatumEquiv e) (some k) i c

end RootDatum

end TauCeti.SplitMaximalTorus
