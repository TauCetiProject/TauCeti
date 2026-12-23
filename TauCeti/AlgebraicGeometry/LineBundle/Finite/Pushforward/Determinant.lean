/-
Copyright (c) 2026 Axel Delaval. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Finite.Pushforward.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections

/-!
# Determinants of finite direct images of line bundles

For a finite locally free morphism `f : X ⟶ Y`, a line bundle `L` on `X` has a finite locally
free direct image on `Y`. Its determinant is an invertible sheaf on `Y`, with the rank taken
componentwise. The determinant functor commutes with base change. At constant degree its
sections over an affine open are the exterior power of the sections of the direct image.

* `InvertibleSheaf.pushforwardDetFunctor`: the direct-image determinant functor.
* `InvertibleSheaf.pushforwardDetRankIso`: comparison with the exterior power at the rank
  of the direct image of the trivial line.
* `InvertibleSheaf.pullbackPushforwardDetIso`: the base change isomorphism.
* `InvertibleSheaf.pushforwardDetSectionsEquiv`: the affine exterior-power comparison.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

namespace InvertibleSheaf

/-- The determinant of the direct image of a line bundle. -/
private abbrev pushforwardDet (L : InvertibleSheaf X) : InvertibleSheaf Y :=
  FiniteLocallyFreeSheaf.det
    ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L))

/-- The determinant of the direct image as an exterior power at the rank of the direct
image of the trivial line. -/
private def pushforwardDetRankIsoAux (L : InvertibleSheaf X) :
    (pushforwardDet f L).obj ≅
      (locallyConstantExteriorPower ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank).obj
          ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)).obj :=
  eqToIso (FiniteLocallyFreeSheaf.det_obj _) ≪≫
    eqToIso (congrArg (fun r ↦ (locallyConstantExteriorPower r).obj _)
      (rank_pushforward_eq_rank_pushforward_trivial f L))

/-- Direct-image determinant on line bundles, using the common rank of their direct images. -/
def pushforwardDetFunctor : InvertibleSheaf X ⥤ InvertibleSheaf Y :=
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  let G := F ⋙ (Scheme.Modules.isFiniteLocallyFree Y).ι ⋙
    locallyConstantExteriorPower (F.obj (trivial X)).rank
  (SheafOfModules.isInvertible Y).lift
    (G.copyObj (fun L ↦ (pushforwardDet f L).obj) (fun L ↦ (pushforwardDetRankIsoAux f L).symm))
    (fun L ↦ (pushforwardDet f L).property)

/-- On objects the direct-image determinant functor takes the determinant of the direct image. -/
theorem pushforwardDetFunctor_obj (L : InvertibleSheaf X) :
    (pushforwardDetFunctor f).obj L = FiniteLocallyFreeSheaf.det
      ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)) := (rfl)

/-- The direct-image determinant is the exterior power at the rank of the direct image
of the trivial line. -/
def pushforwardDetRankIso (L : InvertibleSheaf X) :
    ((pushforwardDetFunctor f).obj L).obj ≅
      (locallyConstantExteriorPower
        ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).obj (trivial X)).rank).obj
        ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).obj L).obj :=
  pushforwardDetRankIsoAux f L

/-- The rank comparison identifies the functor's value with the determinant, then takes
the top exterior power at the rank of the direct image of the trivial line. -/
theorem pushforwardDetRankIso_def (L : InvertibleSheaf X) :
    pushforwardDetRankIso f L =
      eqToIso (congrArg ObjectProperty.FullSubcategory.obj (pushforwardDetFunctor_obj f L)) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.det_obj
          ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).obj L)) ≪≫
        eqToIso (congrArg (fun r ↦ (locallyConstantExteriorPower r).obj
          ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).obj L).obj)
          (rank_pushforward_eq_rank_pushforward_trivial f L)) := by
  -- Internally the functor's value is this determinant, so its comparison is the identity.
  change _ = Iso.refl _ ≪≫ _
  exact (Iso.refl_trans _).symm

/-- The determinant of the direct image of a line bundle along the identity is the line itself. -/
def pushforwardDetIdIso (L : InvertibleSheaf X) :
    (pushforwardDetFunctor (𝟙 X)).obj L ≅ L :=
  FiniteLocallyFreeSheaf.detCongr
    ((FiniteLocallyFreeSheaf.pushforwardId X).app ((toFiniteLocallyFree X).obj L)) ≪≫
    detToFiniteLocallyFreeIso L

/-- The identity comparison uses the identity direct image and then the rank-one determinant. -/
theorem pushforwardDetIdIso_def (L : InvertibleSheaf X) :
    pushforwardDetIdIso L = eqToIso (pushforwardDetFunctor_obj (𝟙 X) L) ≪≫
      FiniteLocallyFreeSheaf.detCongr
        ((FiniteLocallyFreeSheaf.pushforwardId X).app ((toFiniteLocallyFree X).obj L)) ≪≫
      detToFiniteLocallyFreeIso L := by
  -- The functor has the determinant as its actual object, so this transport is reflexive.
  change _ = Iso.refl _ ≪≫ _
  exact (Iso.refl_trans _).symm

/-- The determinant of the direct image of a line bundle commutes with base change. -/
def pullbackPushforwardDetIso {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (pullback g).obj ((pushforwardDetFunctor f).obj L) ≅
      (pushforwardDetFunctor f').obj ((pullback g').obj L) :=
  FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g (FiniteLocallyFreeSheaf.pullbackPushforwardIso f H
      ((toFiniteLocallyFree X).obj L) ≪≫ (FiniteLocallyFreeSheaf.pushforward f').mapIso
        (pullbackToFiniteLocallyFreeIso g' L))

/-- The determinant base-change comparison is the pullback of the determinant followed by
the determinant of the direct-image comparison. -/
theorem pullbackPushforwardDetIso_def {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    pullbackPushforwardDetIso f H L =
      (pullback g).mapIso (eqToIso (pushforwardDetFunctor_obj f L)) ≪≫
      FiniteLocallyFreeSheaf.pullbackDetIso g _ ≪≫
      FiniteLocallyFreeSheaf.detCongr (FiniteLocallyFreeSheaf.pullbackPushforwardIso f H
        ((toFiniteLocallyFree X).obj L) ≪≫ (FiniteLocallyFreeSheaf.pushforward f').mapIso
          (pullbackToFiniteLocallyFreeIso g' L)) ≪≫
      (eqToIso (pushforwardDetFunctor_obj f' ((pullback g').obj L))).symm := by
  -- The object comparisons evaluate to identities when the functor bodies are available.
  change FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g _ = (pullback g).mapIso (Iso.refl _) ≪≫
    FiniteLocallyFreeSheaf.pullbackDetIso g _ ≪≫ FiniteLocallyFreeSheaf.detCongr _ ≪≫ Iso.refl _
  simp only [FiniteLocallyFreeSheaf.pullbackDetIsoOfIso_def, Functor.mapIso_refl,
    Iso.refl_trans, Iso.trans_refl]

/-- On morphisms the direct-image determinant functor takes the locally constant exterior
power at the common rank, conjugated by the rank comparisons. -/
theorem pushforwardDetFunctor_map_hom {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    ((pushforwardDetFunctor f).map φ).hom =
      (pushforwardDetRankIso f L).hom ≫
        (locallyConstantExteriorPower
          ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).obj (trivial X)).rank).map
          ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map φ).hom ≫
        (pushforwardDetRankIso f M).inv := (rfl)

-- Locally the functor values are definitionally the determinant objects. Its public
-- map law names the transports so it can be used without access to the functor body.
private theorem pushforwardDetFunctor_map_detMap {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (pushforwardDetFunctor f).map φ =
      FiniteLocallyFreeSheaf.detMap
        ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map φ)
        ((rank_pushforward_eq_rank_pushforward_trivial f L).trans
          (rank_pushforward_eq_rank_pushforward_trivial f M).symm) := by
  let hL := rank_pushforward_eq_rank_pushforward_trivial f L
  let hM := rank_pushforward_eq_rank_pushforward_trivial f M
  ext1
  rw [pushforwardDetFunctor_map_hom, FiniteLocallyFreeSheaf.detMap_hom_of_rank_eq _ hL hM]
  simp only [pushforwardDetRankIso, pushforwardDetRankIsoAux, Iso.trans_hom, Iso.trans_inv,
    eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc, eqToHom_trans]
  -- The composed functor and its two successive object maps give the same common rank.
  rfl

/-- The direct-image determinant functor applies the equal-rank determinant map. -/
theorem pushforwardDetFunctor_map_eq_detMap {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (pushforwardDetFunctor f).map φ = eqToHom (pushforwardDetFunctor_obj f L) ≫
      FiniteLocallyFreeSheaf.detMap
        ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map φ)
        ((rank_pushforward_eq_rank_pushforward_trivial f L).trans
          (rank_pushforward_eq_rank_pushforward_trivial f M).symm) ≫
      eqToHom (pushforwardDetFunctor_obj f M).symm := by
  -- Both transports are reflexive at the determinant objects used by the copied functor.
  change _ = 𝟙 _ ≫ FiniteLocallyFreeSheaf.detMap _ _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  exact pushforwardDetFunctor_map_detMap f φ

/-- On line-bundle isomorphisms, the direct-image determinant acts by determinant congruence. -/
theorem pushforwardDetFunctor_mapIso_eq_detCongr {L M : InvertibleSheaf X} (e : L ≅ M) :
    (pushforwardDetFunctor f).mapIso e = eqToIso (pushforwardDetFunctor_obj f L) ≪≫
      FiniteLocallyFreeSheaf.detCongr
        ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).mapIso e) ≪≫
      (eqToIso (pushforwardDetFunctor_obj f M)).symm := by
  ext1
  rw [Functor.mapIso_hom, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
    eqToIso.inv, FiniteLocallyFreeSheaf.detCongr_hom_eq_detMap]
  exact pushforwardDetFunctor_map_eq_detMap f e.hom

/-- The direct-image determinant comparison for the identity is natural in the line bundle. -/
@[reassoc]
theorem pushforwardDetIdIso_naturality {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (pushforwardDetFunctor (𝟙 X)).map φ ≫ (pushforwardDetIdIso M).hom =
      (pushforwardDetIdIso L).hom ≫ φ := by
  let F := toFiniteLocallyFree X
  let P := FiniteLocallyFreeSheaf.pushforward (𝟙 X)
  let e := FiniteLocallyFreeSheaf.pushforwardId X
  have h : (F ⋙ P).map φ ≫ (e.app (F.obj M)).hom = (e.app (F.obj L)).hom ≫ F.map φ := by
    rw [Functor.comp_map]
    exact e.hom.naturality (F.map φ)
  have hs := FiniteLocallyFreeSheaf.detMap_naturality (e := e.app (F.obj L)) (e' := e.app (F.obj M))
    ((rank_pushforward_eq_rank_pushforward_trivial (𝟙 X) L).trans
      (rank_pushforward_eq_rank_pushforward_trivial (𝟙 X) M).symm)
    (LocallyConstant.ext fun x ↦ (rank_toFiniteLocallyFree_apply L x).trans
      (rank_toFiniteLocallyFree_apply M x).symm) h
  simp only [pushforwardDetIdIso, pushforwardDetFunctor_map_detMap]
  -- Use concrete determinant objects on both sides, then expand composition of the isomorphisms.
  change FiniteLocallyFreeSheaf.detMap ((F ⋙ P).map φ) _ ≫
      ((FiniteLocallyFreeSheaf.detCongr (e.app (F.obj M))).hom ≫ M.detToFiniteLocallyFreeIso.hom) =
    ((FiniteLocallyFreeSheaf.detCongr (e.app (F.obj L))).hom ≫ L.detToFiniteLocallyFreeIso.hom) ≫ φ
  rw [← Category.assoc, hs, Category.assoc,
    detToFiniteLocallyFreeIso_naturality, ← Category.assoc]

/-- The base-change comparison for the direct-image determinant is natural in the line bundle. -/
@[reassoc]
theorem pullbackPushforwardDetIso_naturality {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f']
    {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (pullback g).map ((pushforwardDetFunctor f).map φ) ≫
      (pullbackPushforwardDetIso f H M).hom =
    (pullbackPushforwardDetIso f H L).hom ≫
      (pushforwardDetFunctor f').map ((pullback g').map φ) := by
  simp only [pushforwardDetFunctor_map_detMap]
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  let F' := toFiniteLocallyFree X' ⋙ FiniteLocallyFreeSheaf.pushforward f'
  let P := FiniteLocallyFreeSheaf.pullback g
  let e (K : InvertibleSheaf X) := FiniteLocallyFreeSheaf.pullbackPushforwardIso f H
    ((toFiniteLocallyFree X).obj K) ≪≫ (FiniteLocallyFreeSheaf.pushforward f').mapIso
      (pullbackToFiniteLocallyFreeIso g' K)
  have h : P.map (F.map φ) ≫ (e M).hom = (e L).hom ≫ F'.map ((pullback g').map φ) := by
    simp only [e, F, F', P, Iso.trans_hom, Functor.comp_map, Functor.mapIso_hom,
      FiniteLocallyFreeSheaf.pullbackPushforwardIso_naturality_assoc, Category.assoc,
      ← Functor.map_comp, pullbackToFiniteLocallyFreeIso_naturality]
  let hLM := (rank_pushforward_eq_rank_pushforward_trivial f L).trans
    (rank_pushforward_eq_rank_pushforward_trivial f M).symm
  let hp := (FiniteLocallyFreeSheaf.rank_pullback g (F.obj L)).trans
    ((congrArg (fun r : LocallyConstant Y ℕ ↦ r.comap g.base.hom) hLM).trans
      (FiniteLocallyFreeSheaf.rank_pullback g (F.obj M)).symm)
  have hs := FiniteLocallyFreeSheaf.detMap_naturality hp
    ((rank_pushforward_eq_rank_pushforward_trivial f' ((pullback g').obj L)).trans
      (rank_pushforward_eq_rank_pushforward_trivial f' ((pullback g').obj M)).symm) h
  -- Present the square on the actual determinant objects so rewriting sees the
  -- direct-image functors `F` and `F'` instead of the copied functor's object expressions.
  change (pullback g).map (FiniteLocallyFreeSheaf.detMap (F.map φ) hLM) ≫
      (FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g (e M)).hom =
    (FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g (e L)).hom ≫
      FiniteLocallyFreeSheaf.detMap (F'.map ((pullback g').map φ)) _
  simp only [FiniteLocallyFreeSheaf.pullbackDetIsoOfIso_def, Iso.trans_hom]
  calc
    _ = (FiniteLocallyFreeSheaf.pullbackDetIso g
          ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L))).hom ≫
          FiniteLocallyFreeSheaf.detMap (P.map (F.map φ)) hp ≫
            (FiniteLocallyFreeSheaf.detCongr (e M)).hom :=
      FiniteLocallyFreeSheaf.pullbackDetIso_naturality_assoc g (F.map φ) hLM _
    _ = _ := by rw [hs, Category.assoc]

/-- At constant degree `n`, the direct-image determinant functor is the `n`th exterior
power of the direct image on underlying modules. -/
def pushforwardDetFixedExteriorPowerIso (L : InvertibleSheaf X) {n : ℕ}
    (hn : ∀ y, f.finrank y = n) :
    ((pushforwardDetFunctor f).obj L).obj ≅ (SheafOfModules.exteriorPower Y.sheaf n).obj
      ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)).obj :=
  pushforwardDetRankIso f L ≪≫
    (locallyConstantExteriorPowerIso _ (fun y ↦
      (rank_pushforward_apply f (trivial X) y).trans (hn y))).app _

/-- The fixed-degree comparison transports the exterior power through the two rank
equalities and applies the constant-degree comparison. -/
theorem pushforwardDetFixedExteriorPowerIso_def (L : InvertibleSheaf X) {n : ℕ}
    (hn : ∀ y, f.finrank y = n) :
    pushforwardDetFixedExteriorPowerIso f L hn =
      pushforwardDetRankIso f L ≪≫
      (locallyConstantExteriorPowerIso
        ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).obj (trivial X)).rank
        (fun y ↦ (rank_pushforward_apply f (trivial X) y).trans (hn y))).app _ := (rfl)

/-- At fixed degree, the comparison transports determinant maps to exterior-power maps. -/
@[reassoc]
theorem pushforwardDetFixedExteriorPowerIso_naturality {L M : InvertibleSheaf X}
    (φ : L ⟶ M) {n : ℕ}
    (hn : ∀ y, f.finrank y = n) :
    ((pushforwardDetFunctor f).map φ).hom ≫ (pushforwardDetFixedExteriorPowerIso f M hn).hom =
      (pushforwardDetFixedExteriorPowerIso f L hn).hom ≫
        (SheafOfModules.exteriorPower Y.sheaf n).map
          (((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map φ).hom) := by
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  let G := F ⋙ (Scheme.Modules.isFiniteLocallyFree Y).ι ⋙
    locallyConstantExteriorPower (F.obj (trivial X)).rank
  let e := (G.isoCopyObj (fun L ↦ (pushforwardDet f L).obj)
    (fun L ↦ (pushforwardDetRankIso f L).symm)).symm ≪≫
    Functor.isoWhiskerLeft (F ⋙ (Scheme.Modules.isFiniteLocallyFree Y).ι)
      (locallyConstantExteriorPowerIso (F.obj (trivial X)).rank
        (fun y ↦ (rank_pushforward_apply f (trivial X) y).trans (hn y)))
  -- The component of this composite is the fixed exterior-power comparison. The underlying
  -- map of the object-property lift is the map of the copied determinant functor.
  exact e.hom.naturality φ

/-- The sections of the direct-image determinant over an affine open, at constant degree `n`,
are the `n`th exterior power of the sections of the direct image. -/
def pushforwardDetSectionsEquiv (L : InvertibleSheaf X) {U : Y.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (hn : ∀ y, f.finrank y = n) :
    Γ(((pushforwardDetFunctor f).obj L).obj, U) ≃ₗ[Γ(Y, U)]
      ⋀[Γ(Y, U)]^n Γ(((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj L)).obj, U) := by
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  let E : FiniteLocallyFreeSheaf Y := F.obj L
  exact (((Scheme.Modules.sectionsFunctor U).mapIso
    (pushforwardDetFixedExteriorPowerIso f L hn)).toLinearEquiv).trans
    (E.obj.exteriorPowerSectionsEquiv hU n).symm

/-- The determinant sections comparison is given by the fixed-degree exterior power
comparison and the affine sections equivalence. -/
theorem pushforwardDetSectionsEquiv_apply (L : InvertibleSheaf X) {U : Y.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (hn : ∀ y, f.finrank y = n)
    (s : Γ(((pushforwardDetFunctor f).obj L).obj, U)) :
    pushforwardDetSectionsEquiv f L hU hn s =
      (((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj L)).obj.exteriorPowerSectionsEquiv hU n).symm
        ((Scheme.Modules.sectionsFunctor U).map
          (pushforwardDetFixedExteriorPowerIso f L hn).hom s) :=
  (rfl)

/-- The affine determinant sections comparison is natural in the line bundle. -/
theorem pushforwardDetSectionsEquiv_naturality {L M : InvertibleSheaf X}
    (φ : L ⟶ M) {U : Y.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (hn : ∀ y, f.finrank y = n)
    (s : Γ(((pushforwardDetFunctor f).obj L).obj, U)) :
    pushforwardDetSectionsEquiv f M hU hn (((pushforwardDetFunctor f).map φ).hom.app U s) =
      ModuleCat.exteriorPower.map ((Scheme.Modules.sectionsFunctor U).map
        (((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map φ).hom)) n
        (pushforwardDetSectionsEquiv f L hU hn s) := by
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  let E : FiniteLocallyFreeSheaf Y := F.obj L
  let G : FiniteLocallyFreeSheaf Y := F.obj M
  let S := Scheme.Modules.sectionsFunctor U
  let ψ := (F.map φ).hom
  let eL := pushforwardDetFixedExteriorPowerIso f L hn
  let eM := pushforwardDetFixedExteriorPowerIso f M hn
  let a := (E.obj.exteriorPowerSectionsEquiv hU n).toModuleIso
  let b := (G.obj.exteriorPowerSectionsEquiv hU n).toModuleIso
  have h₁ : CommSq ((pushforwardDetFunctor f).map φ).hom eL.hom eM.hom
      ((SheafOfModules.exteriorPower Y.sheaf n).map ψ) :=
    ⟨pushforwardDetFixedExteriorPowerIso_naturality f φ hn⟩
  have h₂ : CommSq (ModuleCat.exteriorPower.map (S.map ψ) n) a.hom b.hom
      (S.map ((SheafOfModules.exteriorPower Y.sheaf n).map ψ)) := by
    constructor
    apply ModuleCat.hom_ext
    ext x
    exact (G.obj.exteriorPowerSectionsEquiv_apply hU n _).trans
      ((ConcreteCategory.congr_hom (E.obj.exteriorPowerSections_naturality ψ U n) x).trans
        (congrArg (S.map ((SheafOfModules.exteriorPower Y.sheaf n).map ψ))
          (E.obj.exteriorPowerSectionsEquiv_apply hU n x).symm))
  have h := ConcreteCategory.congr_hom ((S.map_commSq h₁).vert_comp h₂.vert_inv).w s
  -- The inverse components of `toModuleIso` evaluate by the inverse linear equivalences.
  rw [pushforwardDetSectionsEquiv_apply, pushforwardDetSectionsEquiv_apply]
  rw [← Scheme.Modules.sectionsFunctor_map_hom_apply]
  exact h

end InvertibleSheaf

end

end TauCeti.AlgebraicGeometry
