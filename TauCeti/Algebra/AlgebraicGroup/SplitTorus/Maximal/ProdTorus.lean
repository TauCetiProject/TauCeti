/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Product
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Torus
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.ProdTorus
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over

/-!
# The split maximal torus of a product with a split torus

Let `G k`, for `k` in a finite type, be affine groups over a ring `R`, each with a split maximal
torus `T k`. This file treats the product `(∏ k, G k) × 𝔾ₘᵐ` with a split torus. Its split maximal
torus is the product of the `T k` and `𝔾ₘᵐ`.

Let `P k` be any root datum on the character lattice of `T k`. The product of the orthogonal sum of
the `P k` with the root datum of a torus (`RootPairing.prodTorus`) is a root datum on the character
lattice of the product torus, and its coroots are those of the `P k`, embedded in the product. The
`P k` need not come from the groups. If `P k` is the root datum of `G k` for every `k`, then this is
the root datum of `(∏ k, G k) × 𝔾ₘᵐ`.

The group is the product, over `Option κ`, of the family with the member `𝔾ₘᵐ` at `none` and `G k`
at `some k`, so its projections and embeddings are those of `CommHopfAlgCat.iteratedTensorProduct`.
The tori of this family are given in the same way, the root data on their character lattices are
`TauCeti.SplitTorus.prodTorusFactorRootDatum`, and
`TauCeti.SplitMaximalTorus.prodTorus_eq_pi` reduces statements to `TauCeti.SplitMaximalTorus.pi`.

## Main definitions

* `TauCeti.SplitMaximalTorus.prodTorusFactor`: the family of factors of `(∏ k, G k) × 𝔾ₘᵐ`.
* `TauCeti.SplitMaximalTorus.prodTorus`: the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ`.
* `TauCeti.SplitMaximalTorus.prodTorusFactorTorus`: the split maximal tori of the factors.

## Main results

* `TauCeti.SplitMaximalTorus.smooth_iteratedTensorProduct_prodTorusFactor`: the product is smooth if
  the `G k` are.
* `SplitMaximalTorus.reductiveCommHopfAlgPropertyOver_iteratedTensorProduct_prodTorusFactor`, in the
  namespace `TauCeti`: the product is reductive if the `G k` are.
* `TauCeti.SplitMaximalTorus.includeFactor_some_prodTorus_coordinateMap` and
  `TauCeti.SplitMaximalTorus.includeFactor_none_prodTorus_coordinateMap`: the projections of the
  split maximal torus to the factors.
* `TauCeti.SplitMaximalTorus.projectFactor_some_prodTorus_coordinateMap` and
  `TauCeti.SplitMaximalTorus.projectFactor_none_prodTorus_coordinateMap`: the embeddings of the
  split maximal tori of the factors.
* `TauCeti.SplitMaximalTorus.eq_prodTorus_iff`: the torus is determined by its projections.
* `TauCeti.SplitMaximalTorus.definingIdeal_prodTorus`: the ideal of the torus.
* `TauCeti.SplitMaximalTorus.corootPoints_prodTorus`: the coroot, in the product torus, of a root of
  `P k` is its coroot in `T k`, followed by the embedding of `G k`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13 (split
  reductive groups).
-/

public section

open CategoryTheory TauCeti.SplitTorus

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
  CommHopfAlgCat.smooth_iteratedTensorProduct.{u, u} (h := fun
    | none => SplitTorus.algebraSmooth_coordinateRing R _
    | some k => h k)

/-- **The product of reductive group schemes with a split torus is reductive.** -/
theorem reductiveCommHopfAlgPropertyOver_iteratedTensorProduct_prodTorusFactor [Finite κ]
    [∀ k, Algebra.FiniteType R (H k)] (h : ∀ k, reductiveCommHopfAlgPropertyOver R (.of R (H k))) :
    reductiveCommHopfAlgPropertyOver R
      (.of R (CommHopfAlgCat.iteratedTensorProduct.{u, u} R (prodTorusFactor H m))) :=
  .iteratedTensorProduct (Option.forall.mpr
    ⟨SplitTorus.reductiveCommHopfAlgPropertyOver_coordinateRing R m, h⟩)

/-! ### The split maximal torus -/

variable {H m} [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}
  (T : ∀ k, SplitMaximalTorus R (H k) (r k))
  (φ : ((∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) × (ULift.{u} (Fin m) →₀ ℤ)) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- The split maximal tori of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
noncomputable abbrev prodTorusFactorTorus :
    ∀ o : Option κ, SplitMaximalTorus R (prodTorusFactor H m o) (prodTorusFactorRank m r o)
  | none => SplitTorus.splitMaximalTorus R m
  | some k => T k

variable [Finite κ] [DecidableEq κ]

/-- **The split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ`**: the product of the split maximal tori `T k`
and the split torus of rank `m`. The isomorphism `φ` presents its character lattice as the standard
lattice of rank `n`. -/
noncomputable def prodTorus : SplitMaximalTorus R
    (CommHopfAlgCat.iteratedTensorProduct.{u, u} R (prodTorusFactor H m)) n :=
  .pi (prodTorusFactorTorus T) φ.prodTorusLatticeEquiv

/-- The split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ` is the product, over `Option κ`, of those of its
factors. -/
theorem prodTorus_eq_pi :
    prodTorus T φ = .pi (prodTorusFactorTorus T) φ.prodTorusLatticeEquiv :=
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
  simp [prodTorus_eq_pi]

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
  simp [prodTorus_eq_pi]

/-- The embedding of `G k` maps `T k` to the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ`, through the
embedding of split tori given by the projection to the character lattice of `T k`. -/
@[reassoc]
theorem projectFactor_some_prodTorus_coordinateMap (k : κ) :
    CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) (some k) ≫ (T k).coordinateMap =
      (prodTorus T φ).coordinateMap ≫ (DiagonalizableGroup.coordinateMap R
        (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative
          (((Pi.evalAddMonoidHom (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k).comp
            (AddMonoidHom.fst _ _)).comp φ.symm.toAddMonoidHom)) :
          SplitTorus.characterGroup (ULift.{u} (Fin n)) ⟶
            SplitTorus.characterGroup (ULift.{u} (Fin (r k))))).hom := by
  simpa [prodTorus_eq_pi] using
    projectFactor_coordinateMap (prodTorusFactorTorus T) φ.prodTorusLatticeEquiv (some k)

/-- The embedding of `𝔾ₘᵐ` factors through the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ`, by the
embedding of split tori given by the projection to the standard lattice of rank `m`. -/
theorem projectFactor_none_prodTorus_coordinateMap :
    CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) none =
      (prodTorus T φ).coordinateMap ≫ (DiagonalizableGroup.coordinateMap R
        (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative
          ((AddMonoidHom.snd _ _).comp φ.symm.toAddMonoidHom)) :
          SplitTorus.characterGroup (ULift.{u} (Fin n)) ⟶
            SplitTorus.characterGroup (ULift.{u} (Fin m)))).hom := by
  simpa [prodTorus_eq_pi] using
    projectFactor_coordinateMap (prodTorusFactorTorus T) φ.prodTorusLatticeEquiv none

/-- The ideal of the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ` is generated by the ideals of the
`T k`: the factor `𝔾ₘᵐ` contributes the zero ideal. -/
theorem definingIdeal_prodTorus :
    (prodTorus T φ).definingIdeal = ⨆ k, (T k).definingIdeal.map
      (CommHopfAlgCat.includeFactor.{u, u} R (prodTorusFactor H m) (some k)).hom := by
  rw [prodTorus_eq_pi, definingIdeal_pi, HopfIdeal.pi_def]
  -- `HopfIdeal` is not a complete lattice, so `iSup_option` applies only to the underlying ideals.
  refine HopfIdeal.ext fun x ↦ ?_
  rw [← HopfIdeal.mem_toIdeal, ← HopfIdeal.mem_toIdeal]
  simp [iSup_option, -HopfIdeal.mem_toIdeal]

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
  rw [prodTorus_eq_pi, eq_pi_iff, Option.forall, and_comm]
  simp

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

variable (T) in
/-- For the lattice isomorphism of an isomorphism of root data `e`, the split maximal torus of
`(∏ k, G k) × 𝔾ₘᵐ` is the product given by `RootPairing.Equiv.prodTorusRootDatumEquiv`. -/
theorem prodTorus_weightEquiv_eq_pi : prodTorus T e.weightEquiv.toAddEquiv =
    .pi (prodTorusFactorTorus T) e.prodTorusRootDatumEquiv.weightEquiv.toAddEquiv := by
  rw [prodTorus, RootPairing.Equiv.prodTorusRootDatumEquiv_weightEquiv]

variable {A : Type x} [CommRing A] [Algebra R A]

variable (T) in
/-- Let `P k` be root data on the character lattices of the `T k`. The coroot, in the product torus,
of a root of `P k` is its coroot in `T k`, followed by the embedding of `G k`. -/
theorem corootPoints_prodTorus (k : κ) (i : ι k) (c : Aˣ) :
    (prodTorus T e.weightEquiv.toAddEquiv).corootPoints Q (e.indexEquiv ⟨k, i⟩) c =
      (CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) (some k)).hom.mapDomain
        ((T k).corootPoints (P k) i c) := by
  rw [prodTorus_weightEquiv_eq_pi, ← RootPairing.Equiv.prodTorusRootDatumEquiv_indexEquiv_mk]
  exact corootPoints_pi (prodTorusFactorTorus T) e.prodTorusRootDatumEquiv (some k) i c

end RootDatum

end TauCeti.SplitMaximalTorus
