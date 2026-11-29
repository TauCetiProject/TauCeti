/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint.Galois
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
public import TauCeti.FieldTheory.IsAlgClosed.Basic
public import TauCeti.FieldTheory.IsSepClosed
public import TauCeti.FieldTheory.RatFunc.PowerTower

/-!
# Pushforward functoriality and algebraic-closure comparisons

This file extends `TauCeti.AlgebraicGeometry.Scheme.GeometricPoint` with:

* **Pushforward along scheme morphisms**: the fully faithful slice embedding `toOver`,
  `mapCompToOver` comparing `GeometricPoint.map f` with `Over.map f`, and the functoriality
  isomorphisms `mapId`, `mapComp`, and `mapCongr`, together with the associativity and unit
  coherence laws (`mapComp_assoc_left`, `mapComp_id_left`, `mapComp_id_right`), and naturality of
  the pullback–stalk comparison `smallEtalePullbackCompSheafFiberIso` with respect to morphisms of
  geometric points.
* **Algebraic vs. separable closures**: `fromAlgClosure` and `algClosureToSepClosure`, showing that
  `Spec kbar ⟶ Spec ksep` is an isomorphism in `GeometricPoint S` if and only if the base field is
  perfect, while always inducing an isomorphism of points and étale stalks
  (`isIso_toPointFunctor_map`, `stalkIso`).

## References

* The Stacks Project, [Tag 03PO](https://stacks.math.columbia.edu/tag/03PO) and
  [Tag 04FN](https://stacks.math.columbia.edu/tag/04FN).
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

namespace TauCeti.AlgebraicGeometry.Scheme.GeometricPoint

section Map

/-- The fully faithful embedding sending a geometric point `(Ω, s)` of `S` to `Over.mk s.hom` in
`Over S`. -/
@[expose, simps]
noncomputable def toOver (S : Scheme.{u}) : GeometricPoint S ⥤ Over S where
  obj s := Over.mk s.hom
  map φ := Over.homMk φ.hom φ.w

/-- `toOver S` is fully faithful: morphisms of geometric points are morphisms of their underlying
spectra over `S`. -/
noncomputable def toOverFullyFaithful (S : Scheme.{u}) : (toOver S).FullyFaithful where
  preimage f := ⟨f.left, Over.w f⟩

instance (S : Scheme.{u}) : (toOver S).Full := (toOverFullyFaithful S).full

instance (S : Scheme.{u}) : (toOver S).Faithful := (toOverFullyFaithful S).faithful

/-- The underlying scheme morphism of a preimage under `toOver S` is `f.left`. -/
@[simp]
theorem toOver_preimage_hom {S : Scheme.{u}} {s₁ s₂ : GeometricPoint S}
    (f : (toOver S).obj s₁ ⟶ (toOver S).obj s₂) :
    ((toOver S).preimage f).hom = f.left :=
  congrArg Over.Hom.left ((toOver S).map_preimage f)

-- Exposed so `((map f).obj s).Ω`, `((map f).obj s).hom`, and `((map f).map φ).hom` unfold in
-- coherence statements.
/-- Pushforward of geometric points along a scheme morphism `f : X ⟶ Y`, lifting `Over.map f`
through `toOver`. -/
@[expose, simps! obj_Ω obj_hom map_hom]
noncomputable def map {X Y : Scheme.{u}} (f : X ⟶ Y) : GeometricPoint X ⥤ GeometricPoint Y where
  obj s := ⟨s.Ω, s.hom ≫ f⟩
  map φ := ⟨φ.hom, by simp⟩

/-- Natural isomorphism comparing geometric-point pushforward `map f` via `toOver` with slice
pushforward `Over.map f`. -/
noncomputable def mapCompToOver {X Y : Scheme.{u}} (f : X ⟶ Y) :
    map f ⋙ toOver Y ≅ toOver X ⋙ Over.map f :=
  NatIso.ofComponents
    (fun s ↦ Over.isoMk (Iso.refl (Spec (.of s.Ω))) (by dsimp [toOver, map]; simp))
    fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The forward component of `mapCompToOver f` at `s` has the identity as underlying scheme
morphism. -/
@[simp]
theorem mapCompToOver_hom_app_left {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeometricPoint X) :
    ((mapCompToOver f).hom.app s).left = 𝟙 _ := (rfl)

/-- The inverse component of `mapCompToOver f` at `s` has the identity as underlying scheme
morphism. -/
@[simp]
theorem mapCompToOver_inv_app_left {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeometricPoint X) :
    ((mapCompToOver f).inv.app s).left = 𝟙 _ := (rfl)

private noncomputable def mapNatIsoMk {X Y : Scheme.{u}}
    (F G : GeometricPoint X ⥤ GeometricPoint Y)
    (e : ∀ s, Spec (.of (F.obj s).Ω) ≅ Spec (.of (G.obj s).Ω))
    (hw : ∀ s, (e s).hom ≫ (G.obj s).hom = (F.obj s).hom)
    (hmap : ∀ {s₁ s₂ : GeometricPoint X} (φ : s₁ ⟶ s₂),
      (F.map φ).hom ≫ (e s₂).hom = (e s₁).hom ≫ (G.map φ).hom) :
    F ≅ G :=
  NatIso.ofComponents (fun s ↦ isoMk (e s) (hw s))
    fun φ ↦ hom_ext (by simpa [comp_hom, isoMk_hom_hom] using hmap φ)

/-- Pushforward along `𝟙 X` is naturally isomorphic to the identity functor. -/
noncomputable def mapId (X : Scheme.{u}) : map (𝟙 X) ≅ 𝟭 (GeometricPoint X) :=
  mapNatIsoMk (map (𝟙 X)) (𝟭 (GeometricPoint X)) (fun _ ↦ Iso.refl _)
    (fun _ ↦ by dsimp [map]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (fun _ ↦ by dsimp [map]; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The component of `mapId X` at `s` has the identity as underlying scheme morphism. -/
@[simp]
theorem mapId_hom_app_hom {X : Scheme.{u}} (s : GeometricPoint X) :
    ((mapId X).hom.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  dsimp only [mapId, mapNatIsoMk]
  exact isoMk_hom_hom _ _

/-- The inverse component of `mapId X` at `s` has the identity as underlying scheme morphism. -/
@[simp]
theorem mapId_inv_app_hom {X : Scheme.{u}} (s : GeometricPoint X) :
    ((mapId X).inv.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  dsimp only [mapId, mapNatIsoMk]
  exact isoMk_inv_hom _ _

/-- Pushforward along a composite `f ≫ g` is naturally isomorphic to the composite of the
pushforwards. -/
noncomputable def mapComp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) ≅ map f ⋙ map g :=
  mapNatIsoMk (map (f ≫ g)) (map f ⋙ map g) (fun _ ↦ Iso.refl _)
    (fun _ ↦ by dsimp [map]; exact (Category.id_comp _).trans (Category.assoc _ _ _))
    (fun _ ↦ by dsimp [map]; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The component of `mapComp f g` at `s` has the identity as underlying scheme morphism. -/
@[simp]
theorem mapComp_hom_app_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : GeometricPoint X) :
    ((mapComp f g).hom.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  dsimp only [mapComp, mapNatIsoMk]
  exact isoMk_hom_hom _ _

/-- The inverse component of `mapComp f g` at `s` has the identity as underlying scheme
morphism. -/
@[simp]
theorem mapComp_inv_app_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : GeometricPoint X) :
    ((mapComp f g).inv.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  dsimp only [mapComp, mapNatIsoMk]
  exact isoMk_inv_hom _ _

/-- Equal scheme morphisms induce naturally isomorphic pushforward functors. -/
noncomputable def mapCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) : map f ≅ map g :=
  mapNatIsoMk (map f) (map g) (fun _ ↦ Iso.refl _)
    (fun s ↦ by dsimp [map]; exact (Category.id_comp _).trans (by rw [h]))
    (fun _ ↦ by dsimp [map]; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The component of `mapCongr h` at `s` has the identity as underlying scheme morphism. -/
@[simp]
theorem mapCongr_hom_app_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (s : GeometricPoint X) :
    ((mapCongr h).hom.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  dsimp only [mapCongr, mapNatIsoMk]
  exact isoMk_hom_hom _ _

/-- The inverse component of `mapCongr h` at `s` has the identity as underlying scheme morphism. -/
@[simp]
theorem mapCongr_inv_app_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (s : GeometricPoint X) :
    ((mapCongr h).inv.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  dsimp only [mapCongr, mapNatIsoMk]
  exact isoMk_inv_hom _ _

/-- Left-bracketed associativity coherence for `mapComp`. -/
theorem mapComp_assoc_left {W X Y Z : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (s : GeometricPoint W) :
    (mapComp (f ≫ g) h).hom.app s ≫ (map h).map ((mapComp f g).hom.app s) =
      (mapCongr (Category.assoc f g h)).hom.app s ≫
        (mapComp f (g ≫ h)).hom.app s ≫ (mapComp g h).hom.app ((map f).obj s) := by
  ext : 1; simp only [comp_hom, map_map_hom, mapComp_hom_app_hom, mapCongr_hom_app_hom]
  -- `((map f).obj s).Ω` is definitionally `s.Ω` in the implicit target object of `𝟙`.
  rfl

/-- Left unit coherence for `mapComp` and `mapId`. -/
theorem mapComp_id_left {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeometricPoint X) :
    (mapComp (𝟙 X) f).hom.app s ≫ (map f).map ((mapId X).hom.app s) =
      (mapCongr (Category.id_comp f)).hom.app s := by
  ext : 1
  -- `erw` crosses the semireducible `(map (𝟙 X)).obj s` vs `s` boundary.
  erw [comp_hom, map_map_hom, mapComp_hom_app_hom, mapId_hom_app_hom]
  exact Category.id_comp _

/-- Right unit coherence for `mapComp` and `mapId`. -/
theorem mapComp_id_right {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeometricPoint X) :
    (mapComp f (𝟙 Y)).hom.app s ≫ (mapId Y).hom.app ((map f).obj s) =
      (mapCongr (Category.comp_id f)).hom.app s := by
  ext : 1; simp only [comp_hom, mapComp_hom_app_hom, mapId_hom_app_hom, mapCongr_hom_app_hom]
  -- `((map f).obj s).Ω` is definitionally `s.Ω` in the implicit target object of `𝟙`.
  exact Category.id_comp _

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (A : Type*) [Category* A] [HasProducts.{u} A] [HasColimitsOfSize.{u, u} A]
  [(f.smallEtalePushforward A).IsRightAdjoint]

private lemma overHomMk_comp_pointSmallEtaleFiberCompIso_inv_app
    {s₁ s₂ : GeometricPoint X} (φ : s₁ ⟶ s₂) (V : Y.Etale)
    (y : (pointSmallEtale (s₂.hom ≫ f)).fiber.obj V) :
    (Over.homMk φ.hom φ.w : Over.mk s₁.hom ⟶ Over.mk s₂.hom) ≫
        (f.pointSmallEtaleFiberCompIso s₂.hom).inv.app V y =
      (f.pointSmallEtaleFiberCompIso s₁.hom).inv.app V
        ((Over.homMk ((map f).map φ).hom ((map f).map φ).w :
          Over.mk (s₁.hom ≫ f) ⟶ Over.mk (s₂.hom ≫ f)) ≫ y) := by
  apply Over.OverMorphism.ext
  refine (congrArg (φ.hom ≫ ·)
    (Hom.pointSmallEtaleFiberCompIso_inv_app_left f s₂.hom V y)).trans ?_
  refine .trans ?_ (Hom.pointSmallEtaleFiberCompIso_inv_app_left f s₁.hom V _).symm
  apply pullback.hom_ext
  · -- `(Over.homMk a _ ≫ y).left` is definitionally `a ≫ y.left` across `pointSmallEtale.fiber`.
    have hl : ((Over.homMk ((map f).map φ).hom ((map f).map φ).w :
        Over.mk (s₁.hom ≫ f) ⟶ Over.mk (s₂.hom ≫ f)) ≫ y).left = φ.hom ≫ y.left := rfl
    exact (Category.assoc _ _ _).trans <|
      (congrArg (φ.hom ≫ ·) (pullback.lift_fst _ _ _)).trans <|
        hl.symm.trans (pullback.lift_fst _ _ _).symm
  · exact (Category.assoc _ _ _).trans <|
      (congrArg (φ.hom ≫ ·) (pullback.lift_snd _ _ _)).trans <|
        φ.w.trans (pullback.lift_snd _ _ _).symm

private theorem smallEtalePullbackCompSheafFiberIso_inv_comp_stalkIso_hom
    {s₁ s₂ : GeometricPoint X} (φ : s₁ ⟶ s₂) :
    (f.smallEtalePullbackCompSheafFiberIso A s₂.hom).inv ≫
        Functor.whiskerLeft (f.smallEtalePullback A) (stalkIso φ (A := A)).hom =
      (stalkIso ((map f).map φ) (A := A)).hom ≫
        (f.smallEtalePullbackCompSheafFiberIso A s₁.hom).inv := by
  ext G
  refine (pointSmallEtale (s₂.hom ≫ f)).presheafFiber_hom_ext fun V y ↦ ?_
  have hstalkL :
      (pointSmallEtale (s₂.hom ≫ f)).toPresheafFiber V y G.obj ≫
          ((f.smallEtalePullbackCompSheafFiberIso A s₂.hom).inv ≫
            Functor.whiskerLeft (f.smallEtalePullback A) (stalkIso φ (A := A)).hom).app G =
        (pointSmallEtale (s₂.hom ≫ f)).toPresheafFiber V y G.obj ≫
          (f.smallEtalePullbackCompSheafFiberIso A s₂.hom).inv.app G ≫
            ((toPointFunctor X).map φ).sheafFiber.app ((f.smallEtalePullback A).obj G) :=
    congrArg (_ ≫ ·) <| (NatTrans.comp_app _ _ G).trans <| congrArg (_ ≫ ·) <|
      (Functor.whiskerLeft_app _ _ G).trans (NatTrans.congr_app (stalkIso_hom (A := A) φ) _)
  have hstalkR :
      (pointSmallEtale (s₂.hom ≫ f)).toPresheafFiber V y G.obj ≫
          ((stalkIso ((map f).map φ) (A := A)).hom ≫
            (f.smallEtalePullbackCompSheafFiberIso A s₁.hom).inv).app G =
        (pointSmallEtale (s₂.hom ≫ f)).toPresheafFiber V y G.obj ≫
          ((toPointFunctor Y).map ((map f).map φ)).sheafFiber.app G ≫
            (f.smallEtalePullbackCompSheafFiberIso A s₁.hom).inv.app G :=
    congrArg (_ ≫ ·) <| (NatTrans.comp_app _ _ G).trans <| congrArg (· ≫ _) <|
      NatTrans.congr_app (stalkIso_hom (A := A) ((map f).map φ)) G
  have hlhs :
      (pointSmallEtale (s₂.hom ≫ f)).toPresheafFiber V y G.obj ≫
          (f.smallEtalePullbackCompSheafFiberIso A s₂.hom).inv.app G ≫
            ((toPointFunctor X).map φ).sheafFiber.app ((f.smallEtalePullback A).obj G) =
        ((f.smallEtaleBaseChange.sheafAdjunctionContinuous A
            (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X)).unit.app G).hom.app
          (op V) ≫
          (pointSmallEtale s₁.hom).toPresheafFiber (f.smallEtaleBaseChange.obj V)
            ((f.pointSmallEtaleFiberCompIso s₁.hom).inv.app V
              ((Over.homMk ((map f).map φ).hom ((map f).map φ).w :
                Over.mk (s₁.hom ≫ f) ⟶ Over.mk (s₂.hom ≫ f)) ≫ y))
            ((f.smallEtalePullback A).obj G).obj := by
    refine ((pointSmallEtale s₂.hom).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app_assoc
      f.smallEtaleBaseChange (f.pointSmallEtaleFiberCompIso s₂.hom) A G V y
      (((toPointFunctor X).map φ).sheafFiber.app ((f.smallEtalePullback A).obj G))).trans ?_
    refine congrArg (_ ≫ ·) ?_
    exact (toPresheafFiber_toPointFunctor_map_sheafFiber_app φ
      ((f.smallEtalePullback A).obj G) (f.smallEtaleBaseChange.obj V)
      ((f.pointSmallEtaleFiberCompIso s₂.hom).inv.app V y)).trans
      (congrArg (fun u ↦ (pointSmallEtale s₁.hom).toPresheafFiber (f.smallEtaleBaseChange.obj V) u
        ((f.smallEtalePullback A).obj G).obj)
        (overHomMk_comp_pointSmallEtaleFiberCompIso_inv_app f φ V y))
  have hrhs :
      (pointSmallEtale (s₂.hom ≫ f)).toPresheafFiber V y G.obj ≫
          ((toPointFunctor Y).map ((map f).map φ)).sheafFiber.app G ≫
            (f.smallEtalePullbackCompSheafFiberIso A s₁.hom).inv.app G =
        ((f.smallEtaleBaseChange.sheafAdjunctionContinuous A
            (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X)).unit.app G).hom.app
          (op V) ≫
          (pointSmallEtale s₁.hom).toPresheafFiber (f.smallEtaleBaseChange.obj V)
            ((f.pointSmallEtaleFiberCompIso s₁.hom).inv.app V
              ((Over.homMk ((map f).map φ).hom ((map f).map φ).w :
                Over.mk (s₁.hom ≫ f) ⟶ Over.mk (s₂.hom ≫ f)) ≫ y))
            ((f.smallEtalePullback A).obj G).obj := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (f.smallEtalePullbackCompSheafFiberIso A s₁.hom).inv.app G)
      (toPresheafFiber_toPointFunctor_map_sheafFiber_app ((map f).map φ) G V y)).trans ?_
    exact (pointSmallEtale s₁.hom).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app
      f.smallEtaleBaseChange (f.pointSmallEtaleFiberCompIso s₁.hom) A G V _
  exact hstalkL.trans ((hlhs.trans hrhs.symm).trans hstalkR.symm)

/-- **Naturality of the pullback–stalk comparison in morphisms of geometric points.** For
`f : X ⟶ Y` and `φ : s₁ ⟶ s₂` in `GeometricPoint X`, pulling back and applying `stalkIso φ`
agrees, under the two stalk comparisons `smallEtalePullbackCompSheafFiberIso`, with applying
`stalkIso ((map f).map φ)`. -/
theorem isoWhiskerLeft_smallEtalePullback_stalkIso_trans_smallEtalePullbackCompSheafFiberIso
    {s₁ s₂ : GeometricPoint X} (φ : s₁ ⟶ s₂) :
    Functor.isoWhiskerLeft (f.smallEtalePullback A) (stalkIso φ (A := A)) ≪≫
        f.smallEtalePullbackCompSheafFiberIso A s₁.hom =
      f.smallEtalePullbackCompSheafFiberIso A s₂.hom ≪≫
        stalkIso ((map f).map φ) (A := A) := by
  apply Iso.ext
  -- Unfold `(· ≪≫ ·).hom` / `(isoWhiskerLeft _ _).hom` and identify
  -- `((toPointFunctor X).obj s).sheafFiber` with `(pointSmallEtale s.hom).sheafFiber`.
  change Functor.whiskerLeft (f.smallEtalePullback A) (stalkIso φ (A := A)).hom ≫
      (f.smallEtalePullbackCompSheafFiberIso A s₁.hom).hom =
    (f.smallEtalePullbackCompSheafFiberIso A s₂.hom).hom ≫
      (stalkIso ((map f).map φ) (A := A)).hom
  exact (Iso.eq_comp_inv (f.smallEtalePullbackCompSheafFiberIso A s₁.hom)).mp <|
    ((Iso.inv_comp_eq (f.smallEtalePullbackCompSheafFiberIso A s₂.hom)).mp
      (smallEtalePullbackCompSheafFiberIso_inv_comp_stalkIso_hom f A φ)).trans
        (Category.assoc _ _ _).symm

/-- Natural-transformation form of
`isoWhiskerLeft_smallEtalePullback_stalkIso_trans_smallEtalePullbackCompSheafFiberIso`. -/
@[reassoc]
theorem whiskerLeft_smallEtalePullback_stalkIso_hom_comp_smallEtalePullbackCompSheafFiberIso_hom
    {s₁ s₂ : GeometricPoint X} (φ : s₁ ⟶ s₂) :
    Functor.whiskerLeft (f.smallEtalePullback A) (stalkIso φ (A := A)).hom ≫
        (f.smallEtalePullbackCompSheafFiberIso A s₁.hom).hom =
      (f.smallEtalePullbackCompSheafFiberIso A s₂.hom).hom ≫
        (stalkIso ((map f).map φ) (A := A)).hom :=
  congrArg Iso.hom
    (isoWhiskerLeft_smallEtalePullback_stalkIso_trans_smallEtalePullbackCompSheafFiberIso f A φ)

/-- Component form at an étale sheaf `F` of
`whiskerLeft_smallEtalePullback_stalkIso_hom_comp_smallEtalePullbackCompSheafFiberIso_hom`. -/
@[reassoc]
theorem stalkIso_hom_app_smallEtalePullback_comp_smallEtalePullbackCompSheafFiberIso_hom_app
    {s₁ s₂ : GeometricPoint X} (φ : s₁ ⟶ s₂) (F : Sheaf (Scheme.smallEtaleTopology Y) A) :
    (stalkIso φ (A := A)).hom.app ((f.smallEtalePullback A).obj F) ≫
        (f.smallEtalePullbackCompSheafFiberIso A s₁.hom).hom.app F =
      (f.smallEtalePullbackCompSheafFiberIso A s₂.hom).hom.app F ≫
        (stalkIso ((map f).map φ) (A := A)).hom.app F :=
  NatTrans.congr_app
    (whiskerLeft_smallEtalePullback_stalkIso_hom_comp_smallEtalePullbackCompSheafFiberIso_hom
      f A φ) F

end Pullback

end Map

section Closures

variable {S : Scheme.{u}}

/-- The canonical morphism from the algebraically closed geometric point over `s` to `s`,
exhibiting that algebraically closed points give the same stalks as separably closed ones. -/
noncomputable def fromAlgClosure (s : GeometricPoint S) :
    ofOver s.hom (AlgebraicClosure s.Ω) ⟶ s :=
  homOfRingHom (algebraMap s.Ω (AlgebraicClosure s.Ω)) rfl

/-- The ring homomorphism underlying `fromAlgClosure s` is
`algebraMap s.Ω (AlgebraicClosure s.Ω)`. -/
@[simp]
theorem Hom.ringHom_fromAlgClosure (s : GeometricPoint S) :
    (fromAlgClosure s).ringHom = algebraMap s.Ω (AlgebraicClosure s.Ω) :=
  Hom.ringHom_homOfRingHom _ _

/-- `fromAlgClosure s` is an isomorphism in `GeometricPoint S` if and only if `s.Ω` is already
algebraically closed (whereas `(toPointFunctor S).map (fromAlgClosure s)` is always an isomorphism
by `isIso_toPointFunctor_map`). -/
theorem isIso_fromAlgClosure_iff (s : GeometricPoint S) :
    IsIso (fromAlgClosure s) ↔ IsAlgClosed s.Ω := by
  rw [Hom.isIso_iff_ringHom_surjective, Hom.ringHom_fromAlgClosure,
    ← TauCeti.isAlgClosed_iff_algebraMap_surjective s.Ω (AlgebraicClosure s.Ω)]

/-- For a separably closed separable extension `Ω` of a field `K`,
`fromAlgClosure (ofOver a Ω)` is an isomorphism in `GeometricPoint S` if and only if `K` is
perfect. -/
theorem isIso_fromAlgClosure_ofOver_iff_perfectField {K : Type u} [Field K] (a : Spec (.of K) ⟶ S)
    (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra K Ω] [Algebra.IsSeparable K Ω] :
    IsIso (fromAlgClosure (ofOver a Ω)) ↔ PerfectField K := by
  rw [isIso_fromAlgClosure_iff]
  exact TauCeti.isAlgClosed_iff_perfectField_of_isSepClosed K Ω

/-- The canonical morphism from `ofOver a (AlgebraicClosure K)` to
`ofOver a (SeparableClosure K)`. It is an isomorphism in `GeometricPoint S` if and only if `K` is
perfect (`isIso_algClosureToSepClosure_iff_perfectField`), while its image under `toPointFunctor S`
is always an isomorphism (`isIso_toPointFunctor_map`). -/
noncomputable def algClosureToSepClosure {K : Type u} [Field K] (a : Spec (.of K) ⟶ S) :
    ofOver a (AlgebraicClosure K) ⟶ ofOver a (SeparableClosure K) :=
  homOfAlgHom a (IsScalarTower.toAlgHom K (SeparableClosure K) (AlgebraicClosure K))

/-- The ring homomorphism underlying `algClosureToSepClosure a` is the canonical inclusion
`SeparableClosure K →+* AlgebraicClosure K`. -/
@[simp]
theorem Hom.ringHom_algClosureToSepClosure {K : Type u} [Field K] (a : Spec (.of K) ⟶ S) :
    (algClosureToSepClosure a).ringHom =
      algebraMap (SeparableClosure K) (AlgebraicClosure K) :=
  Hom.ringHom_homOfAlgHom _ _

/-- `algClosureToSepClosure a` is an isomorphism in `GeometricPoint S` if and only if `K` is
perfect. -/
theorem isIso_algClosureToSepClosure_iff_perfectField {K : Type u} [Field K]
    (a : Spec (.of K) ⟶ S) :
    IsIso (algClosureToSepClosure a) ↔ PerfectField K := by
  rw [Hom.isIso_iff_ringHom_surjective, Hom.ringHom_algClosureToSepClosure]
  have : Algebra.IsAlgebraic (SeparableClosure K) (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) (L := SeparableClosure K) (A := AlgebraicClosure K)
  rw [← TauCeti.isAlgClosed_iff_algebraMap_surjective (SeparableClosure K) (AlgebraicClosure K),
    TauCeti.isAlgClosed_iff_perfectField_of_isSepClosed K (SeparableClosure K)]

/-- For any field `K` and any `a : Spec (.of (RatFunc K)) ⟶ S`, the morphism
`algClosureToSepClosure a` is an isomorphism in `GeometricPoint S` if and only if `K` has
characteristic zero (whereas `(toPointFunctor S).map (algClosureToSepClosure a)` is always an
isomorphism by `isIso_toPointFunctor_map`). -/
theorem isIso_algClosureToSepClosure_ratFunc_iff {K : Type u} [Field K]
    (a : Spec (.of (RatFunc K)) ⟶ S) :
    IsIso (algClosureToSepClosure a) ↔ CharZero K :=
  (isIso_algClosureToSepClosure_iff_perfectField a).trans
    (TauCeti.RatFunc.perfectField_iff_charZero K)

end Closures

end TauCeti.AlgebraicGeometry.Scheme.GeometricPoint
