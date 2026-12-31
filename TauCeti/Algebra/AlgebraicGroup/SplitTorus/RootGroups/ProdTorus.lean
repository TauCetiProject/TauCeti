/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Product
public import TauCeti.LinearAlgebra.RootSystem.ProdTorus
import TauCeti.Algebra.AlgebraicGroup.Smooth.Product
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Torus
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.LinearAlgebra.RootSystem.Empty
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# Root groups of a product with a split torus

Let `G k`, for `k` in a finite type, be affine groups over a ring `R`, each with a split maximal
torus `T k`, a root datum `P k` on its character lattice and a system of root groups. This file
treats the product `(∏ k, G k) × 𝔾ₘᵐ` with a split torus. Its split maximal torus is the product of
the `T k` and `𝔾ₘᵐ`, its root datum is the product of the orthogonal sum of the `P k` with the root
datum of a torus (`RootPairing.prodTorus`), and its root groups are those of the factors `G k`.

The group is the product, over `Option κ`, of the family with the member `𝔾ₘᵐ` at `none` and `G k`
at `some k`, so its projections and embeddings are those of `CommHopfAlgCat.iteratedTensorProduct`.

## Main definitions

* `TauCeti.SplitMaximalTorus.prodTorusFactor`: the family of factors of `(∏ k, G k) × 𝔾ₘᵐ`.
* `TauCeti.SplitMaximalTorus.prodTorus`: the split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ`.
* `TauCeti.SplitMaximalTorus.RootGroups.prodTorus`: the root groups of `(∏ k, G k) × 𝔾ₘᵐ`.

## Main results

* `TauCeti.SplitMaximalTorus.smooth_prodTorusFactor`: the product is smooth if the `G k` are.
* `TauCeti.SplitMaximalTorus.includeFactor_some_prodTorus_coordinateMap` and
  `TauCeti.SplitMaximalTorus.includeFactor_none_prodTorus_coordinateMap`: the projections of the
  split maximal torus to the factors.
* `TauCeti.SplitMaximalTorus.RootGroups.prodTorus_rootHom` and
  `TauCeti.SplitMaximalTorus.RootGroups.prodTorus_rootPoints`: the root group of a root of a factor
  is the root group of this factor, followed by its embedding.
* `TauCeti.SplitMaximalTorus.corootPoints_prodTorus`: the same for the coroots.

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
theorem smooth_prodTorusFactor [Finite κ] (h : ∀ k, Algebra.Smooth R (H k)) :
    Algebra.Smooth R (CommHopfAlgCat.iteratedTensorProduct.{u, u} R (prodTorusFactor H m)) :=
  CommHopfAlgCat.smooth_iteratedTensorProduct.{u, u} R _ fun
    | none => SplitTorus.algebraSmooth_coordinateRing R _
    | some k => h k

/-! ### The split maximal torus -/

variable {H m} [∀ k, Algebra.FiniteType R (H k)] {r : κ → ℕ} {n : ℕ}
  (T : ∀ k, SplitMaximalTorus R (H k) (r k))
  (φ : ((∀ k, ULift.{u} (Fin (r k)) →₀ ℤ) × (ULift.{u} (Fin m) →₀ ℤ)) ≃+ (ULift.{u} (Fin n) →₀ ℤ))

/-- The ranks of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
private abbrev optionRank (m : ℕ) (r : κ → ℕ) : Option κ → ℕ
  | none => m
  | some k => r k

/-- The split maximal tori of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
private noncomputable def optionTorus :
    ∀ o : Option κ, SplitMaximalTorus R (prodTorusFactor H m o) (optionRank m r o)
  | none => SplitTorus.splitMaximalTorus R m
  | some k => T k

/-- The character lattices of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
private abbrev OptionLattice (m : ℕ) (r : κ → ℕ) (o : Option κ) : Type u :=
  ULift.{u} (Fin (optionRank m r o)) →₀ ℤ

/-- The character lattice of the product torus, indexed by `Option κ`. -/
private noncomputable def optionLatticeEquiv :
    (∀ o, OptionLattice.{u} m r o) ≃+ (ULift.{u} (Fin n) →₀ ℤ) :=
  ((LinearEquiv.piOptionEquivProd ℤ (M := OptionLattice m r)).trans
      (LinearEquiv.prodComm ℤ _ _)).toAddEquiv.trans φ

private theorem optionLatticeEquiv_apply (x : ∀ o, OptionLattice.{u} m r o) :
    optionLatticeEquiv φ x = φ (fun k ↦ x (some k), x none) :=
  -- Mathlib has no lemma for the values of `LinearEquiv.piOptionEquivProd`.
  rfl

variable [DecidableEq κ]

private theorem piInclusion_optionLatticeEquiv_some (k : κ) :
    SplitTorus.piInclusion (optionLatticeEquiv φ) (some k) =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
        ((AddMonoidHom.inl _ _).comp
          (AddMonoidHom.single (fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) k)))) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  refine (SplitTorus.piInclusion_ofAdd (optionLatticeEquiv φ) (some k) χ).trans
    (congrArg Multiplicative.ofAdd ((optionLatticeEquiv_apply φ _).trans (congrArg φ ?_)))
  refine Prod.ext (funext fun l ↦ ?_) (Pi.single_eq_of_ne (Option.some_ne_none k).symm χ)
  obtain rfl | h := eq_or_ne l k
  · exact (Pi.single_eq_same (M := OptionLattice m r) (some l) χ).trans
      (Pi.single_eq_same (M := fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) l χ).symm
  · exact (Pi.single_eq_of_ne (M := OptionLattice m r) (Option.some_injective _ |>.ne h) χ).trans
      (Pi.single_eq_of_ne (M := fun k ↦ ULift.{u} (Fin (r k)) →₀ ℤ) h χ).symm

private theorem piInclusion_optionLatticeEquiv_none :
    SplitTorus.piInclusion (optionLatticeEquiv φ) none =
      FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative (φ.toAddMonoidHom.comp
        (AddMonoidHom.inr _ _))) := by
  refine FGCommGrpCat.hom_ext (MonoidHom.ext fun χ : Multiplicative (_ →₀ ℤ) ↦ ?_)
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective χ
  refine (SplitTorus.piInclusion_ofAdd (optionLatticeEquiv φ) none χ).trans
    (congrArg Multiplicative.ofAdd ((optionLatticeEquiv_apply φ _).trans (congrArg φ ?_)))
  exact Prod.ext (funext fun l ↦ Pi.single_eq_of_ne (Option.some_ne_none l) χ)
    (Pi.single_eq_same (M := OptionLattice m r) none χ)

variable [Finite κ]

/-- **The split maximal torus of `(∏ k, G k) × 𝔾ₘᵐ`**: the product of the split maximal tori `T k`
and the split torus of rank `m`. The isomorphism `φ` presents its character lattice as the standard
lattice of rank `n`. -/
noncomputable def prodTorus : SplitMaximalTorus R
    (CommHopfAlgCat.iteratedTensorProduct.{u, u} R (prodTorusFactor H m)) n :=
  .pi (optionTorus T) (optionLatticeEquiv φ)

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
  refine (includeFactor_pi_coordinateMap (optionTorus T) (optionLatticeEquiv φ) (some k)).trans ?_
  rw [piInclusion_optionLatticeEquiv_some]
  -- What is left is that the torus of the factor `some k` is `T k`, which holds by definition.
  rfl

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
  refine (includeFactor_pi_coordinateMap (optionTorus T) (optionLatticeEquiv φ) none).trans ?_
  rw [piInclusion_optionLatticeEquiv_none]
  exact (congrArg (· ≫ _) (SplitTorus.splitMaximalTorus_coordinateMap R m)).trans
    (Category.id_comp _)

/-! ### Root groups -/

section RootGroups

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {H : κ → CommHopfAlgCat.{u} R}
  [∀ k, Algebra.FiniteType R (H k)] {m n : ℕ} {r : κ → ℕ} {T : ∀ k, SplitMaximalTorus R (H k) (r k)}
  {ι : κ → Type v} {Y : κ → Type w} [∀ k, AddCommGroup (Y k)]
  {P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k)}
  {Z : Type w} [AddCommGroup Z] {p : (ULift.{u} (Fin m) →₀ ℤ) →ₗ[ℤ] Z →ₗ[ℤ] ℤ} [p.IsPerfPair]
  {ι' Y' : Type*} [AddCommGroup Y'] {Q : RootDatum ι' (ULift.{u} (Fin n) →₀ ℤ) Y'}
  (D : ∀ k, (T k).RootGroups (P k)) (e : ((RootPairing.pi P).prodTorus p).Equiv Q)

private abbrev optionIndex (ι : κ → Type v) : Option κ → Type v
  | none => PEmpty
  | some k => ι k

private abbrev optionCoweight (Y : κ → Type w) (Z : Type w) : Option κ → Type w
  | none => Z
  | some k => Y k

private instance : ∀ o, AddCommGroup (optionCoweight Y Z o)
  | none => inferInstanceAs (AddCommGroup Z)
  | some k => inferInstanceAs (AddCommGroup (Y k))

private instance : IsEmpty (optionIndex ι none) := inferInstanceAs (IsEmpty PEmpty)

/-- The root data of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
private noncomputable abbrev optionRootDatum
    (P : ∀ k, RootDatum (ι k) (ULift.{u} (Fin (r k)) →₀ ℤ) (Y k))
    (p : (ULift.{u} (Fin m) →₀ ℤ) →ₗ[ℤ] Z →ₗ[ℤ] ℤ) [p.IsPerfPair] :
    ∀ o : Option κ, RootDatum (optionIndex ι o) (ULift.{u} (Fin (optionRank m r o)) →₀ ℤ)
      (optionCoweight Y Z o)
  | none => (RootPairing.ofIsEmpty PEmpty p : RootDatum PEmpty _ Z)
  | some k => P k

/-- The root groups of the factors of `(∏ k, G k) × 𝔾ₘᵐ`. -/
private noncomputable def optionRootGroups :
    ∀ o : Option κ, (optionTorus (m := m) T o).RootGroups (optionRootDatum P p o)
  | none => SplitTorus.rootGroups R m _
  | some k => D k

/-- The root datum of the product, indexed by `Option κ`. -/
private noncomputable def optionEquiv : (RootPairing.pi (optionRootDatum P p)).Equiv Q :=
  RootPairing.Equiv.comp e (RootPairing.piOptionEquivProdTorus (optionRootDatum P p) p)

private theorem optionEquiv_weightEquiv : (optionEquiv e).weightEquiv.toAddEquiv =
    optionLatticeEquiv e.weightEquiv.toAddEquiv := by
  refine AddEquiv.ext fun x ↦ ?_
  rw [optionLatticeEquiv_apply, optionEquiv, RootPairing.Equiv.weightEquiv_comp]
  exact congrArg e.weightEquiv ((RootPairing.Equiv.weightEquiv_apply _ x).trans
    (RootPairing.piOptionEquivProdTorus_weightMap_apply _ _ x))

private theorem optionEquiv_indexEquiv (k : κ) (i : ι k) :
    (optionEquiv e).indexEquiv ⟨some k, i⟩ = e.indexEquiv ⟨k, i⟩ :=
  congrArg e.indexEquiv
    (RootPairing.piOptionEquivProdTorus_indexEquiv_mk (optionRootDatum P p) p k i)

variable (T) in
private theorem prodTorus_eq_pi_optionTorus : prodTorus T e.weightEquiv.toAddEquiv =
    .pi (optionTorus T) (optionEquiv e).weightEquiv.toAddEquiv := by
  rw [prodTorus, optionEquiv_weightEquiv]

/-- **The root groups of `(∏ k, G k) × 𝔾ₘᵐ`.** For `k` in a finite type, let `D k` be a system of
root groups of the affine group `G k` for the split maximal torus `T k` and the root datum `P k`.
Let `e` be an isomorphism of a root datum `Q` on the standard lattice with the product of the
orthogonal sum of the `P k` and the root datum of a torus. The root groups of the factors, embedded
in `(∏ k, G k) × 𝔾ₘᵐ`, are a system of root groups for the product torus and `Q`. -/
noncomputable def RootGroups.prodTorus :
    (SplitMaximalTorus.prodTorus T e.weightEquiv.toAddEquiv).RootGroups Q :=
  (prodTorus_eq_pi_optionTorus T e).symm ▸ RootGroups.pi (optionRootGroups D) (optionEquiv e)

private theorem rootHom_eqRec {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
    {S S' : SplitMaximalTorus R H n} (h : S = S') (E : S.RootGroups Q) (i : ι') :
    (h ▸ E : S'.RootGroups Q).rootHom i = E.rootHom i := by
  subst h
  rfl

/-- The root group of a root of the factor `G k` is the root group of that factor, embedded in the
product. -/
@[simp]
theorem RootGroups.prodTorus_rootHom (k : κ) (i : ι k) :
    (RootGroups.prodTorus D e).rootHom (e.indexEquiv ⟨k, i⟩) =
      CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) (some k) ≫ (D k).rootHom i := by
  rw [RootGroups.prodTorus, rootHom_eqRec, ← optionEquiv_indexEquiv]
  exact RootGroups.pi_rootHom (optionRootGroups D) (optionEquiv e) (some k) i

section Points

variable {A : Type x} [CommRing A] [Algebra R A]

/-- On points, the root group of a root of the factor `G k` is the root group of that factor,
embedded in the product. -/
theorem RootGroups.prodTorus_rootPoints (k : κ) (i : ι k) (a : Multiplicative A) :
    (RootGroups.prodTorus D e).rootPoints (e.indexEquiv ⟨k, i⟩) a =
      (CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) (some k)).hom.mapDomain
        ((D k).rootPoints i a) := by
  rw [← ofAdd_toAdd a, rootPoints_ofAdd, rootPoints_ofAdd, prodTorus_rootHom]
  exact DFunLike.congr_fun (BialgHom.mapDomain_comp _ _) _

variable (T) in
/-- The coroot of a root of the factor `G k` is the coroot of that factor, followed by the embedding
of the factor. -/
theorem corootPoints_prodTorus (k : κ) (i : ι k) (c : Aˣ) :
    (prodTorus T e.weightEquiv.toAddEquiv).corootPoints Q (e.indexEquiv ⟨k, i⟩) c =
      (CommHopfAlgCat.projectFactor.{u, u} R (prodTorusFactor H m) (some k)).hom.mapDomain
        ((T k).corootPoints (P k) i c) := by
  rw [prodTorus_eq_pi_optionTorus, ← optionEquiv_indexEquiv]
  exact corootPoints_pi (optionTorus T) (optionEquiv e) (some k) i c

end Points

end RootGroups

end TauCeti.SplitMaximalTorus
