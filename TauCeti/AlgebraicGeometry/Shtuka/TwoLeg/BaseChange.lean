/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.TwoLeg.Basic

/-!
# Base change of two-leg shtukas

Let `φ : S' ⟶ S` be a morphism of schemes over the finite field `k`, and let `X` be separated over
`k`. Pulling back along `φ × id_X` takes a two-leg shtuka over `S` with legs `x` and `y` to one over
`S'` with legs `φ ≫ x` and `φ ≫ y` (`TauCeti.AlgebraicGeometry.TwoLegShtuka.baseChange`). There are
two points to check. The cokernels of the modifications are flat over `S`, so the modifications stay
injective, with cokernels line bundles on the graphs of the new legs, although `φ` need not be flat.
And the `q`-power Frobenius commutes with `φ`, so that the Frobenius twist commutes with the base
change (`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.frobeniusBaseChangeIso`).

Up to canonical isomorphism, base change along the identity is the identity, and base change along
a composite is the composite of the base changes. These are the restriction functors of the moduli
problem of two-leg shtukas.

## Main declarations

* `TauCeti.AlgebraicGeometry.TwoLegShtuka.baseChange`: base change of two-leg shtukas, as a functor.
* `TauCeti.AlgebraicGeometry.TwoLegShtuka.baseChangeId`,
  `TauCeti.AlgebraicGeometry.TwoLegShtuka.baseChangeComp`: base change along the identity and along
  a composite.

## References

* L. Lafforgue, *Chtoucas de Drinfeld et correspondance de Langlands*, Invent. Math. 147 (2002),
  Chapter I, Definitions I.1 and I.2.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.AlgebraicGeometry.TwoLegShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (frobeniusBaseChangeIso frobeniusBaseChangeIso_id
  frobeniusBaseChangeIso_comp_assoc pullbackCompIsoOfEq pullbackIsoIdOfEq)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' S'' : Over (Spec (.of k))}
  {ha : Nat.card k = p ^ a} {r : ℕ}

variable {pole zero : S ⟶ Over.mk f}

/-- The comparison of base change along the identity commutes with the Frobenius isomorphisms. -/
private theorem baseChangeId_frobeniusIso_comm (E : TwoLegShtuka ha pole zero r) :
    ((frobeniusBaseChangeIso f ha (𝟙 S)).hom.app E.E₀ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (𝟙 S))).map E.frobeniusIso.hom) ≫
          (pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E.E₂ =
      (FiniteLocallyFreeSheaf.pullback
          (partialFrobenius (IsPullback.of_hasPullback S.hom f).flip ha)).map
        ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E.E₀) ≫ E.frobeniusIso.hom := by
  rw [← frobeniusBaseChangeIso_id, Category.assoc, Category.assoc]
  exact congrArg _ ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.naturality E.frobeniusIso.hom)

/-- The comparison of base change along a composite commutes with the Frobenius isomorphisms. -/
private theorem baseChangeComp_frobeniusIso_comm (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (E : TwoLegShtuka ha pole zero r) :
    ((frobeniusBaseChangeIso f ha ψ).hom.app
          ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).obj E.E₀) ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f ψ)).map
          ((frobeniusBaseChangeIso f ha φ).hom.app E.E₀ ≫
            (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map E.frobeniusIso.hom)) ≫
          (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E.E₂ =
      (FiniteLocallyFreeSheaf.pullback
          (partialFrobenius (IsPullback.of_hasPullback S''.hom f).flip ha)).map
          ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E.E₀) ≫
        (frobeniusBaseChangeIso f ha (ψ ≫ φ)).hom.app E.E₀ ≫
          (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (ψ ≫ φ))).map E.frobeniusIso.hom := by
  have h := (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.naturality E.frobeniusIso.hom
  simp only [Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc, h, frobeniusBaseChangeIso_comp_assoc]

variable [IsSeparated f] {pole' zero' : S' ⟶ Over.mk f} {pole'' zero'' : S'' ⟶ Over.mk f}

/-- **Base change of two-leg shtukas** along `φ : S' ⟶ S`: pull the three bundles and the two
modifications back along `φ × id_X`. The legs of the result are the composites `pole' = φ ≫ pole`
and `zero' = φ ≫ zero`, given up to propositional equality. -/
@[expose, simps]
def baseChange (φ : S' ⟶ S) (hp : φ ≫ pole = pole') (hz : φ ≫ zero = zero') :
    TwoLegShtuka ha pole zero r ⥤ TwoLegShtuka ha pole' zero' r where
  obj E :=
    { E₀ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).obj E.E₀
      E₁ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).obj E.E₁
      E₂ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).obj E.E₂
      rank₀ := fun z ↦ (FiniteLocallyFreeSheaf.rank_pullback_apply _ _ z).trans (E.rank₀ _)
      rank₁ := fun z ↦ (FiniteLocallyFreeSheaf.rank_pullback_apply _ _ z).trans (E.rank₁ _)
      map₀₁ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map E.map₀₁
      map₂₁ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map E.map₂₁
      frobeniusIso := (frobeniusBaseChangeIso f ha φ).app E.E₀ ≪≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso E.frobeniusIso
      isElementaryModification_map₀₁ :=
        E.isElementaryModification_map₀₁.pullback_baseChangeMap φ hp
      isElementaryModification_map₂₁ :=
        E.isElementaryModification_map₂₁.pullback_baseChangeMap φ hz }
  map {E F} ψ :=
    { hom₀ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map ψ.hom₀
      hom₁ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map ψ.hom₁
      hom₂ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map ψ.hom₂
      map₀₁_comm := by simp only [← Functor.map_comp, ψ.map₀₁_comm]
      map₂₁_comm := by simp only [← Functor.map_comp, ψ.map₂₁_comm]
      frobeniusIso_comm := by
        have h := (frobeniusBaseChangeIso f ha φ).hom.naturality ψ.hom₀
        simp only [Functor.comp_map] at h
        simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
          ← Functor.map_comp, ψ.frobeniusIso_comm]
        rw [Functor.map_comp, reassoc_of% h] }

variable (pole zero) in
/-- Base change along the identity of `S` is isomorphic to the identity. -/
def baseChangeId : baseChange (𝟙 S) (Category.id_comp pole) (Category.id_comp zero) ≅
    𝟭 (TwoLegShtuka ha pole zero r) :=
  NatIso.ofComponents (fun E ↦ isoMk ((pullbackIsoIdOfEq (baseChangeMap_id f S)).app E.E₀)
      ((pullbackIsoIdOfEq (baseChangeMap_id f S)).app E.E₁)
      ((pullbackIsoIdOfEq (baseChangeMap_id f S)).app E.E₂)
      ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.naturality E.map₀₁)
      ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.naturality E.map₂₁)
      -- `exact` unfolds `baseChange` on objects. They occur in the types of the morphisms, where
      -- the lemmas `baseChange_obj_E₀`, ... cannot rewrite them.
      (by exact baseChangeId_frobeniusIso_comm E))
    fun φ ↦ hom_ext ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.naturality φ.hom₀)
      ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.naturality φ.hom₁)
      ((pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.naturality φ.hom₂)

/-! The components of `baseChangeId` are those of `pullbackIsoIdOfEq` for `id_S × id_X = id`. -/

@[simp]
theorem baseChangeId_hom_app_hom₀ (E : TwoLegShtuka ha pole zero r) :
    ((baseChangeId pole zero).hom.app E).hom₀ =
      (pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E.E₀ :=
  (rfl)

@[simp]
theorem baseChangeId_hom_app_hom₁ (E : TwoLegShtuka ha pole zero r) :
    ((baseChangeId pole zero).hom.app E).hom₁ =
      (pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E.E₁ :=
  (rfl)

@[simp]
theorem baseChangeId_hom_app_hom₂ (E : TwoLegShtuka ha pole zero r) :
    ((baseChangeId pole zero).hom.app E).hom₂ =
      (pullbackIsoIdOfEq (baseChangeMap_id f S)).hom.app E.E₂ :=
  (rfl)

@[simp]
theorem baseChangeId_inv_app_hom₀ (E : TwoLegShtuka ha pole zero r) :
    ((baseChangeId pole zero).inv.app E).hom₀ =
      (pullbackIsoIdOfEq (baseChangeMap_id f S)).inv.app E.E₀ :=
  (rfl)

@[simp]
theorem baseChangeId_inv_app_hom₁ (E : TwoLegShtuka ha pole zero r) :
    ((baseChangeId pole zero).inv.app E).hom₁ =
      (pullbackIsoIdOfEq (baseChangeMap_id f S)).inv.app E.E₁ :=
  (rfl)

@[simp]
theorem baseChangeId_inv_app_hom₂ (E : TwoLegShtuka ha pole zero r) :
    ((baseChangeId pole zero).inv.app E).hom₂ =
      (pullbackIsoIdOfEq (baseChangeMap_id f S)).inv.app E.E₂ :=
  (rfl)

/-- Base change along `φ` and then along `ψ` is isomorphic to base change along `ψ ≫ φ`. -/
def baseChangeComp (ψ : S'' ⟶ S') (φ : S' ⟶ S) (hp : φ ≫ pole = pole') (hz : φ ≫ zero = zero')
    (hp' : ψ ≫ pole' = pole'') (hz' : ψ ≫ zero' = zero'') :
    baseChange (ha := ha) (r := r) φ hp hz ⋙ baseChange ψ hp' hz' ≅
      baseChange (ψ ≫ φ) (by rw [Category.assoc, hp, hp']) (by rw [Category.assoc, hz, hz']) :=
  NatIso.ofComponents (fun E ↦ isoMk
      ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).app E.E₀)
      ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).app E.E₁)
      ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).app E.E₂)
      ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.naturality E.map₀₁)
      ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.naturality E.map₂₁)
      -- `exact` unfolds `baseChange` on objects. They occur in the types of the morphisms, where
      -- the lemmas `baseChange_obj_E₀`, ... cannot rewrite them.
      (by exact baseChangeComp_frobeniusIso_comm ψ φ E))
    fun η ↦ hom_ext ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.naturality η.hom₀)
      ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.naturality η.hom₁)
      ((pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.naturality η.hom₂)

section

/-! The components of `baseChangeComp` are those of `pullbackCompIsoOfEq` for the triangle
`(ψ × id_X) ≫ (φ × id_X) = (ψ ≫ φ) × id_X`. -/

variable (ψ : S'' ⟶ S') (φ : S' ⟶ S) (hp : φ ≫ pole = pole') (hz : φ ≫ zero = zero')
  (hp' : ψ ≫ pole' = pole'') (hz' : ψ ≫ zero' = zero'') (E : TwoLegShtuka ha pole zero r)

@[simp]
theorem baseChangeComp_hom_app_hom₀ :
    ((baseChangeComp ψ φ hp hz hp' hz').hom.app E).hom₀ =
      (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E.E₀ :=
  (rfl)

@[simp]
theorem baseChangeComp_hom_app_hom₁ :
    ((baseChangeComp ψ φ hp hz hp' hz').hom.app E).hom₁ =
      (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E.E₁ :=
  (rfl)

@[simp]
theorem baseChangeComp_hom_app_hom₂ :
    ((baseChangeComp ψ φ hp hz hp' hz').hom.app E).hom₂ =
      (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).hom.app E.E₂ :=
  (rfl)

@[simp]
theorem baseChangeComp_inv_app_hom₀ :
    ((baseChangeComp ψ φ hp hz hp' hz').inv.app E).hom₀ =
      (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).inv.app E.E₀ :=
  (rfl)

@[simp]
theorem baseChangeComp_inv_app_hom₁ :
    ((baseChangeComp ψ φ hp hz hp' hz').inv.app E).hom₁ =
      (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).inv.app E.E₁ :=
  (rfl)

@[simp]
theorem baseChangeComp_inv_app_hom₂ :
    ((baseChangeComp ψ φ hp hz hp' hz').inv.app E).hom₂ =
      (pullbackCompIsoOfEq (baseChangeMap_comp f ψ φ).symm).inv.app E.E₂ :=
  (rfl)

end

end

end TauCeti.AlgebraicGeometry.TwoLegShtuka
