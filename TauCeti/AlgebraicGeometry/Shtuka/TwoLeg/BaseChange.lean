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
change.

Up to canonical isomorphism, base change along the identity is the identity, and base change along
a composite is the composite of the base changes. These are the restriction functors of the moduli
problem of two-leg shtukas.

## Main declarations

* `TauCeti.AlgebraicGeometry.TwoLegShtuka.frobeniusBaseChangeIso`: the Frobenius twist commutes with
  base change.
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

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S S' S'' : Over (Spec (.of k))}
  {ha : Nat.card k = p ^ a} {r : ℕ}

variable (f) in
/-- The endomorphism `Frob × id_X` commutes with base change along `φ : S' ⟶ S`. -/
theorem commSq_frobeniusMap_baseChangeMap (ha : Nat.card k = p ^ a) (φ : S' ⟶ S) :
    CommSq (frobeniusMap f ha S') (baseChangeMap f φ) (baseChangeMap f φ) (frobeniusMap f ha S) :=
  ⟨by rw [← baseChangeMap_comp, ← baseChangeMap_comp, comp_qPowerFrobeniusOver]⟩

variable (f) in
/-- The Frobenius twist commutes with base change: for `φ : S' ⟶ S`, the pullback along
`φ × id_X` followed by the Frobenius twist over `S'` is the Frobenius twist over `S` followed by
that pullback. -/
def frobeniusBaseChangeIso (ha : Nat.card k = p ^ a) (φ : S' ⟶ S) :
    FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ) ⋙
        FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S') ≅
      FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S) ⋙
        FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ) :=
  FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (commSq_frobeniusMap_baseChangeMap f ha φ)

/-- The comparison of the Frobenius twist with base change is the comparison of pullbacks around the
commutative square of `Frob × id_X` and `φ × id_X`. -/
theorem frobeniusBaseChangeIso_def (φ : S' ⟶ S) :
    frobeniusBaseChangeIso f ha φ = FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq
      (commSq_frobeniusMap_baseChangeMap f ha φ) :=
  (rfl)

variable (f) in
/-- Pullback along `id_S × id_X` is isomorphic to the identity. -/
def pullbackBaseChangeMapId (S : Over (Spec (.of k))) :
    FiniteLocallyFreeSheaf.pullback (baseChangeMap f (𝟙 S)) ≅ 𝟭 _ :=
  eqToIso (congrArg (fun g ↦ FiniteLocallyFreeSheaf.pullback g) (baseChangeMap_id f S)) ≪≫
    FiniteLocallyFreeSheaf.pullbackId _

/-- `pullbackBaseChangeMapId` is transport along `id_S × id_X = id` followed by the identity
comparison of pullback. -/
theorem pullbackBaseChangeMapId_hom_app (E : FiniteLocallyFreeSheaf (pullback S.hom f)) :
    (pullbackBaseChangeMapId f S).hom.app E = eqToHom (by simp) ≫
      (FiniteLocallyFreeSheaf.pullbackId (pullback S.hom f)).hom.app E := by
  simp [pullbackBaseChangeMapId]

variable (f) in
/-- Pullback along `φ × id_X` and then along `ψ × id_X` is pullback along `(ψ ≫ φ) × id_X`. -/
def pullbackBaseChangeMapComp (ψ : S'' ⟶ S') (φ : S' ⟶ S) :
    FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ) ⋙
        FiniteLocallyFreeSheaf.pullback (baseChangeMap f ψ) ≅
      FiniteLocallyFreeSheaf.pullback (baseChangeMap f (ψ ≫ φ)) :=
  FiniteLocallyFreeSheaf.pullbackComp _ _ ≪≫
    eqToIso (congrArg (fun g ↦ FiniteLocallyFreeSheaf.pullback g) (baseChangeMap_comp f ψ φ).symm)

/-- `pullbackBaseChangeMapComp` is the composition comparison of pullback followed by transport
along `(ψ × id_X) ≫ (φ × id_X) = (ψ ≫ φ) × id_X`. -/
theorem pullbackBaseChangeMapComp_hom_app (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (E : FiniteLocallyFreeSheaf (pullback S.hom f)) :
    (pullbackBaseChangeMapComp f ψ φ).hom.app E =
      (FiniteLocallyFreeSheaf.pullbackComp (baseChangeMap f ψ) (baseChangeMap f φ)).hom.app E ≫
        eqToHom (by rw [baseChangeMap_comp]) := by
  simp [pullbackBaseChangeMapComp]

/-- A form of `FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_id_inv_app` for a morphism `g` that is
only propositionally the identity. -/
private theorem pullbackCompIsoOfCommSq_hom_app_of_eq_id {Z : Scheme.{u}} {F g : Z ⟶ Z}
    (hg : g = 𝟙 Z) (sq : CommSq F g g F) (E : FiniteLocallyFreeSheaf Z) :
    (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).hom.app E ≫
        (eqToIso (congrArg (fun g ↦ FiniteLocallyFreeSheaf.pullback g) hg) ≪≫
          FiniteLocallyFreeSheaf.pullbackId Z).hom.app
            ((FiniteLocallyFreeSheaf.pullback F).obj E) =
      (FiniteLocallyFreeSheaf.pullback F).map
        ((eqToIso (congrArg (fun g ↦ FiniteLocallyFreeSheaf.pullback g) hg) ≪≫
          FiniteLocallyFreeSheaf.pullbackId Z).hom.app E) := by
  subst hg
  rw [← cancel_epi ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).inv.app E),
    Iso.inv_hom_id_app_assoc,
    FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_id_inv_app F sq.w.symm]
  simp [← Functor.map_comp]

/-- A form of `FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_vert_comp_hom_app` for a morphism
`g''` that is only propositionally the composite `g' ≫ g`. -/
private theorem pullbackCompIsoOfCommSq_hom_app_of_comp_eq {Z Z' Z'' : Scheme.{u}} {F : Z ⟶ Z}
    {F' : Z' ⟶ Z'} {F'' : Z'' ⟶ Z''} {g : Z' ⟶ Z} {g' : Z'' ⟶ Z'} {g'' : Z'' ⟶ Z}
    (hg : g' ≫ g = g'') (sq : CommSq F'' g' g' F') (sq' : CommSq F' g g F)
    (sq'' : CommSq F'' g'' g'' F) (E : FiniteLocallyFreeSheaf Z) :
    (FiniteLocallyFreeSheaf.pullback F'').map
          ((FiniteLocallyFreeSheaf.pullbackComp g' g ≪≫
            eqToIso (congrArg (fun g ↦ FiniteLocallyFreeSheaf.pullback g) hg)).hom.app E) ≫
        (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq'').hom.app E =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq).hom.app
          ((FiniteLocallyFreeSheaf.pullback g).obj E) ≫
        (FiniteLocallyFreeSheaf.pullback g').map
            ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq sq').hom.app E) ≫
          (FiniteLocallyFreeSheaf.pullbackComp g' g ≪≫
            eqToIso (congrArg (fun g ↦ FiniteLocallyFreeSheaf.pullback g) hg)).hom.app
              ((FiniteLocallyFreeSheaf.pullback F).obj E) := by
  subst hg
  simpa using FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq_vert_comp_hom_app sq sq' E

/-- The comparison of the Frobenius twist with base change along the identity is trivial. -/
@[reassoc]
theorem frobeniusBaseChangeIso_id (E : FiniteLocallyFreeSheaf (pullback S.hom f)) :
    (frobeniusBaseChangeIso f ha (𝟙 S)).hom.app E ≫
        (pullbackBaseChangeMapId f S).hom.app
          ((FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S)).obj E) =
      (FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S)).map
        ((pullbackBaseChangeMapId f S).hom.app E) :=
  pullbackCompIsoOfCommSq_hom_app_of_eq_id (baseChangeMap_id f S) _ E

/-- The comparison of the Frobenius twist with base change along a composite is the composite of the
two comparisons. -/
@[reassoc]
theorem frobeniusBaseChangeIso_comp (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (E : FiniteLocallyFreeSheaf (pullback S.hom f)) :
    (FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S'')).map
          ((pullbackBaseChangeMapComp f ψ φ).hom.app E) ≫
        (frobeniusBaseChangeIso f ha (ψ ≫ φ)).hom.app E =
      (frobeniusBaseChangeIso f ha ψ).hom.app
          ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).obj E) ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f ψ)).map
            ((frobeniusBaseChangeIso f ha φ).hom.app E) ≫
          (pullbackBaseChangeMapComp f ψ φ).hom.app
            ((FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S)).obj E) :=
  pullbackCompIsoOfCommSq_hom_app_of_comp_eq (baseChangeMap_comp f ψ φ).symm _ _ _ E

/-- The pullback along `φ × id_X` of an elementary modification along the graph of `x : S ⟶ X` is
one along the graph of `φ ≫ x`. -/
theorem isElementaryModification_baseChange [IsSeparated f] (φ : S' ⟶ S) {x : S ⟶ Over.mk f}
    {x' : S' ⟶ Over.mk f} (hx : φ ≫ x = x') {E F : FiniteLocallyFreeSheaf (pullback S.hom f)}
    {j : E ⟶ F} (hj : Scheme.Modules.IsElementaryModification (graphSection x) j.hom) :
    Scheme.Modules.IsElementaryModification (graphSection x')
      ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map j).hom := by
  subst hx
  rw [baseChangeMap_def]
  exact (Scheme.Modules.isElementaryModification_pullback_map_hom_iff _ j).mpr
    (hj.pullback (Over.isPullback_pullback_map_left f φ) (graphSection_fst x)
      (graphSection_fst (φ ≫ x)) (graphSection_comp_pullback_map φ x))

variable {pole zero : S ⟶ Over.mk f}

/-- The comparison of base change along the identity commutes with the Frobenius isomorphisms. -/
private theorem baseChangeId_frobeniusIso_comm (E : TwoLegShtuka ha pole zero r) :
    ((frobeniusBaseChangeIso f ha (𝟙 S)).hom.app E.E₀ ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (𝟙 S))).map E.frobeniusIso.hom) ≫
          (pullbackBaseChangeMapId f S).hom.app E.E₂ =
      (FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S)).map
        ((pullbackBaseChangeMapId f S).hom.app E.E₀) ≫ E.frobeniusIso.hom := by
  rw [← frobeniusBaseChangeIso_id, Category.assoc, Category.assoc]
  exact congrArg _ ((pullbackBaseChangeMapId f S).hom.naturality E.frobeniusIso.hom)

/-- The comparison of base change along a composite commutes with the Frobenius isomorphisms. -/
private theorem baseChangeComp_frobeniusIso_comm (ψ : S'' ⟶ S') (φ : S' ⟶ S)
    (E : TwoLegShtuka ha pole zero r) :
    ((frobeniusBaseChangeIso f ha ψ).hom.app
          ((FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).obj E.E₀) ≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f ψ)).map
          ((frobeniusBaseChangeIso f ha φ).hom.app E.E₀ ≫
            (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map E.frobeniusIso.hom)) ≫
          (pullbackBaseChangeMapComp f ψ φ).hom.app E.E₂ =
      (FiniteLocallyFreeSheaf.pullback (frobeniusMap f ha S'')).map
          ((pullbackBaseChangeMapComp f ψ φ).hom.app E.E₀) ≫
        (frobeniusBaseChangeIso f ha (ψ ≫ φ)).hom.app E.E₀ ≫
          (FiniteLocallyFreeSheaf.pullback (baseChangeMap f (ψ ≫ φ))).map E.frobeniusIso.hom := by
  have h := (pullbackBaseChangeMapComp f ψ φ).hom.naturality E.frobeniusIso.hom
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
      poleMap := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map E.poleMap
      zeroMap := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map E.zeroMap
      frobeniusIso := (frobeniusBaseChangeIso f ha φ).app E.E₀ ≪≫
        (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).mapIso E.frobeniusIso
      isElementaryModification_poleMap :=
        isElementaryModification_baseChange φ hp E.isElementaryModification_poleMap
      isElementaryModification_zeroMap :=
        isElementaryModification_baseChange φ hz E.isElementaryModification_zeroMap }
  map {E F} ψ :=
    { hom₀ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map ψ.hom₀
      hom₁ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map ψ.hom₁
      hom₂ := (FiniteLocallyFreeSheaf.pullback (baseChangeMap f φ)).map ψ.hom₂
      poleMap_comm := by simp only [← Functor.map_comp, ψ.poleMap_comm]
      zeroMap_comm := by simp only [← Functor.map_comp, ψ.zeroMap_comm]
      frobeniusIso_comm := by
        have h := (frobeniusBaseChangeIso f ha φ).hom.naturality ψ.hom₀
        simp only [Functor.comp_map] at h
        simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc,
          ← Functor.map_comp, ψ.frobeniusIso_comm]
        rw [Functor.map_comp, reassoc_of% h] }

variable (pole zero) in
/-- Base change along the identity of `S` is isomorphic to the identity. -/
@[expose, simps!]
def baseChangeId : baseChange (𝟙 S) (Category.id_comp pole) (Category.id_comp zero) ≅
    𝟭 (TwoLegShtuka ha pole zero r) :=
  NatIso.ofComponents (fun E ↦ isoMk ((pullbackBaseChangeMapId f S).app E.E₀)
      ((pullbackBaseChangeMapId f S).app E.E₁) ((pullbackBaseChangeMapId f S).app E.E₂)
      ((pullbackBaseChangeMapId f S).hom.naturality E.poleMap)
      ((pullbackBaseChangeMapId f S).hom.naturality E.zeroMap)
      (by exact baseChangeId_frobeniusIso_comm E))
    fun φ ↦ hom_ext ((pullbackBaseChangeMapId f S).hom.naturality φ.hom₀)
      ((pullbackBaseChangeMapId f S).hom.naturality φ.hom₁)
      ((pullbackBaseChangeMapId f S).hom.naturality φ.hom₂)

/-- Base change along `φ` and then along `ψ` is isomorphic to base change along `ψ ≫ φ`. -/
@[expose, simps!]
def baseChangeComp (ψ : S'' ⟶ S') (φ : S' ⟶ S) (hp : φ ≫ pole = pole') (hz : φ ≫ zero = zero')
    (hp' : ψ ≫ pole' = pole'') (hz' : ψ ≫ zero' = zero'') :
    baseChange (ha := ha) (r := r) φ hp hz ⋙ baseChange ψ hp' hz' ≅
      baseChange (ψ ≫ φ) (by rw [Category.assoc, hp, hp']) (by rw [Category.assoc, hz, hz']) :=
  NatIso.ofComponents (fun E ↦ isoMk ((pullbackBaseChangeMapComp f ψ φ).app E.E₀)
      ((pullbackBaseChangeMapComp f ψ φ).app E.E₁) ((pullbackBaseChangeMapComp f ψ φ).app E.E₂)
      ((pullbackBaseChangeMapComp f ψ φ).hom.naturality E.poleMap)
      ((pullbackBaseChangeMapComp f ψ φ).hom.naturality E.zeroMap)
      (by exact baseChangeComp_frobeniusIso_comm ψ φ E))
    fun η ↦ hom_ext ((pullbackBaseChangeMapComp f ψ φ).hom.naturality η.hom₀)
      ((pullbackBaseChangeMapComp f ψ φ).hom.naturality η.hom₁)
      ((pullbackBaseChangeMapComp f ψ φ).hom.naturality η.hom₂)

end

end TauCeti.AlgebraicGeometry.TwoLegShtuka
