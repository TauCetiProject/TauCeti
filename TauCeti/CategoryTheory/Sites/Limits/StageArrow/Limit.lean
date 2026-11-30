/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Limits.StageArrow.Weights
public import TauCeti.CategoryTheory.Elements.CostructuredArrow
public import TauCeti.CategoryTheory.Functor.KanExtension.StageRecovery.Pseudofunctor

/-!
# Comparing stage arrow weights to the limit

A family of objects over the stages and an object over the limit give a map
from each stage arrow weight to the Hom weight at the limit. These maps give a
natural comparison from weighted stage colimits to evaluations of the pointwise
Kan extensions from their source stages.

## References

* The Stacks Project, [Lemma 7.18.3](https://stacks.math.columbia.edu/tag/0A35), for the
  site-colimit comparison motivating the stage transitions.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Bicategory Opposite

namespace CategoryTheory.Pseudofunctor

universe v u

variable {I B : Type*} [Category I] [Category B]
variable (F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}) {D : I ⥤ B} (c : Cocone D)

/-- The base change from a stage to the cone point. -/
abbrev stageLimitFunctor (i : I) :
    F.obj (.mk (D.obj i)) ⥤ F.obj (.mk c.pt) :=
  (F.map (c.ι.app i).toLoc).toFunctor

/-- The comparison from a stage transition followed by base change to the direct
base change to the cone point. -/
abbrev stageLimitFunctorIso {i j : I} (a : i ⟶ j) :
    F.stageFunctor D a ⋙ F.stageLimitFunctor c j ≅ F.stageLimitFunctor c i :=
  (Cat.Hom.toNatIso
    (F.mapComp' (D.map a).toLoc (c.ι.app j).toLoc (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (c.w a)))).symm

/-- Base change along an identity removes its unit comparison. -/
@[reassoc]
theorem stageLimitFunctorIso_id_hom (i : I) (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctorIso c (𝟙 i)).hom.app V =
      (F.stageLimitFunctor c i).map ((F.stageFunctorId D i).hom.app V) := by
  apply (cancel_epi ((F.stageLimitFunctorIso c (𝟙 i)).inv.app V)).mp
  rw [Iso.inv_hom_id_app]
  exact (F.mapComp'_hom_app_comp_map_mapId'_hom_app (D.map (𝟙 i)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id i)) (c.ι.app i).toLoc
    (congrArg Quiver.Hom.toLoc (c.w (𝟙 i))) V).symm

/-- Base-change comparisons compose along a pair of stage arrows. -/
@[reassoc]
theorem stageLimitFunctorIso_comp {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctor c k).map ((F.stageFunctorComp D a b).hom.app V) ≫
        (F.stageLimitFunctorIso c b).hom.app ((F.stageFunctor D a).obj V) ≫
        (F.stageLimitFunctorIso c a).hom.app V =
      (F.stageLimitFunctorIso c (a ≫ b)).hom.app V := by
  have h : (F.stageLimitFunctorIso c (a ≫ b)).inv.app V ≫
        (F.stageLimitFunctor c k).map ((F.stageFunctorComp D a b).hom.app V) =
      (F.stageLimitFunctorIso c a).inv.app V ≫
        (F.stageLimitFunctorIso c b).inv.app ((F.stageFunctor D a).obj V) :=
    F.mapComp'_hom_app_comp_map_mapComp'_hom_app
      (D.map a).toLoc (D.map b).toLoc (c.ι.app k).toLoc (D.map (a ≫ b)).toLoc
      (c.ι.app j).toLoc (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm)
      (congrArg Quiver.Hom.toLoc (c.w b))
      (congrArg Quiver.Hom.toLoc (c.w (a ≫ b)))
      (congrArg Quiver.Hom.toLoc (c.w a)) V
  apply (cancel_epi ((F.stageLimitFunctorIso c (a ≫ b)).inv.app V)).mp
  simp only [reassoc_of% h, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]

private theorem stageLimitFunctorIso_factor {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (r : i ⟶ k) (hr : a ≫ b = r) (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctor c k).map ((stageFunctorFactorization F (D := D) a b r hr).hom.app V) ≫
        (F.stageLimitFunctorIso c b).hom.app ((F.stageFunctor D a).obj V) ≫
        (F.stageLimitFunctorIso c a).hom.app V =
      (F.stageLimitFunctorIso c r).hom.app V := by
  subst r
  exact F.stageLimitFunctorIso_comp c a b V

private theorem baseChangedStageSquare {a b : Arrow I} (q : a ⟶ b)
    (V : F.obj (.mk (D.obj a.left))) :
    (F.stageLimitFunctor c b.right).map ((F.stageArrowSquareIso D q).hom.app V) ≫
        (F.stageLimitFunctorIso c b.hom).hom.app ((F.stageFunctor D q.left).obj V) ≫
        (F.stageLimitFunctorIso c q.left).hom.app V =
      (F.stageLimitFunctorIso c q.right).hom.app ((F.stageFunctor D a.hom).obj V) ≫
        (F.stageLimitFunctorIso c a.hom).hom.app V := by
  let r := a.hom ≫ q.right
  let R := stageFunctorFactorization F (D := D) a.hom q.right r rfl
  let S := stageFunctorFactorization F (D := D) q.left b.hom r q.w
  have h : (F.stageArrowSquareIso D q).hom.app V = R.inv.app V ≫ S.hom.app V :=
    F.stageArrowSquareIso_hom_app_factor D q V
  let L := F.stageLimitFunctor c b.right
  apply (cancel_epi (L.map (R.hom.app V))).mp
  rw [h]
  simp only [Functor.map_comp, Category.assoc]
  have cancel : L.map (R.hom.app V) ≫ L.map (R.inv.app V) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  rw [reassoc_of% cancel]
  exact (stageLimitFunctorIso_factor F c q.left b.hom r q.w V).trans
    (stageLimitFunctorIso_factor F c a.hom q.right r rfl V).symm

variable (U : ∀ i, F.obj (.mk (D.obj i))) (X : F.obj (.mk c.pt))
variable (δ : ∀ i, X ⟶ (F.stageLimitFunctor c i).obj (U i))

/-- The Hom weight for an object at the cone point, viewed from a stage. -/
abbrev stageLimitWeight (i : I) : F.obj (.mk (D.obj i)) ⥤ Type v :=
  F.stageLimitFunctor c i ⋙ coyoneda.obj (op X)

/-- Base change of a morphism from the target object of a stage arrow gives a
morphism from the chosen limit object. -/
def stageArrowLimitWeightComparison (a : Arrow I) :
    F.stageArrowWeight D U a ⟶ F.stageLimitWeight c X a.left where
  app V := TypeCat.ofHom fun g ↦
    δ a.right ≫ (F.stageLimitFunctor c a.right).map g ≫ (F.stageLimitFunctorIso c a.hom).hom.app V
  naturality V W f := by
    ext g
    have h := (F.stageLimitFunctorIso c a.hom).hom.naturality f
    change (F.stageLimitFunctor c a.right).map ((F.stageFunctor D a.hom).map f) ≫
        (F.stageLimitFunctorIso c a.hom).hom.app W =
      (F.stageLimitFunctorIso c a.hom).hom.app V ≫ (F.stageLimitFunctor c a.left).map f at h
    change δ a.right ≫ (F.stageLimitFunctor c a.right).map
        (g ≫ (F.stageFunctor D a.hom).map f) ≫ (F.stageLimitFunctorIso c a.hom).hom.app W =
      (δ a.right ≫ (F.stageLimitFunctor c a.right).map g ≫
        (F.stageLimitFunctorIso c a.hom).hom.app V) ≫
        (F.stageLimitFunctor c a.left).map f
    simp only [Functor.map_comp, Category.assoc, h]

/-- The canonical stage-to-limit map sends a generator to its base change. -/
theorem stageArrowLimitWeightComparison_app_apply (a : Arrow I)
    (V : F.obj (.mk (D.obj a.left))) (g : (F.stageArrowWeight D U a).obj V) :
    (F.stageArrowLimitWeightComparison c U X δ a).app V g =
      δ a.right ≫ (F.stageLimitFunctor c a.right).map g ≫
        (F.stageLimitFunctorIso c a.hom).hom.app V := by
  unfold stageArrowLimitWeightComparison
  rfl

/-- Transport a limit Hom weight along a change of stage. -/
def stageLimitWeightTransition {i j : I} (a : i ⟶ j) :
    F.stageLimitWeight c X i ⟶ F.stageFunctor D a ⋙ F.stageLimitWeight c X j :=
  Functor.whiskerRight (F.stageLimitFunctorIso c a).inv (coyoneda.obj (op X))

/-- The comparison to the limit respects arrow squares when the chosen limit
identifications commute with transitions. -/
theorem stageArrowLimitWeightComparison_naturality
    (μ : ∀ ⦃i j : I⦄ (a : i ⟶ j), U j ⟶ (F.stageFunctor D a).obj (U i))
    (hδ : ∀ ⦃i j : I⦄ (f : i ⟶ j),
      δ j ≫ (F.stageLimitFunctor c j).map (μ f) ≫
        (F.stageLimitFunctorIso c f).hom.app (U i) = δ i)
    {a b : Arrow I} (q : a ⟶ b) :
    F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) q ≫
        whiskerLeft (F.stageFunctor D q.left) (F.stageArrowLimitWeightComparison c U X δ b) =
      F.stageArrowLimitWeightComparison c U X δ a ≫ F.stageLimitWeightTransition c X q.left := by
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro g
  change δ b.right ≫ (F.stageLimitFunctor c b.right).map
      ((F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) q).app V g) ≫
      (F.stageLimitFunctorIso c b.hom).hom.app ((F.stageFunctor D q.left).obj V) =
    (δ a.right ≫ (F.stageLimitFunctor c a.right).map g ≫
        (F.stageLimitFunctorIso c a.hom).hom.app V) ≫
      (F.stageLimitFunctorIso c q.left).inv.app V
  apply (cancel_mono ((F.stageLimitFunctorIso c q.left).hom.app V)).mp
  have hn := (F.stageLimitFunctorIso c q.right).hom.naturality g
  change (F.stageLimitFunctor c b.right).map ((F.stageFunctor D q.right).map g) ≫
      (F.stageLimitFunctorIso c q.right).hom.app ((F.stageFunctor D a.hom).obj V) =
    (F.stageLimitFunctorIso c q.right).hom.app (U a.right) ≫
      (F.stageLimitFunctor c a.right).map g at hn
  simp only [F.stageArrowWeightMap_app_apply, Functor.map_comp, Category.assoc,
    baseChangedStageSquare, Iso.inv_hom_id_app, Category.comp_id]
  rw [reassoc_of% hn]
  rw [reassoc_of% (hδ q.right)]

section KanComparison

variable {A : Type*} [Category* A]
variable (P : ∀ i, (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ A)
variable (E : ∀ i, LeftExtension (F.stageLimitFunctor c i).op (P i))
variable (hE : ∀ i, (E i).IsPointwiseLeftKanExtensionAt (op X))
variable [∀ a : Arrow I, HasColimit ((Elements.π (F.stageArrowWeight D U a)).op ⋙ P a.left)]
variable [∀ i, HasColimit ((Elements.π (F.stageLimitWeight c X i)).op ⋙ P i)]
variable [∀ i, HasColimit (CostructuredArrow.proj (F.stageLimitFunctor c i).op (op X) ⋙ P i)]

/-- Map the weighted colimit at an arrow to the value at the limit object
of the left Kan extension from the source stage. -/
def stageArrowKanComparison (a : Arrow I) :
    colimit ((Elements.π (F.stageArrowWeight D U a)).op ⋙ P a.left) ⟶
      (E a.left).right.obj (op X) :=
  Elements.mapWeightedColimit (𝟭 _)
    (F.stageArrowLimitWeightComparison c U X δ a ≫ (F.stageLimitWeight c X a.left).leftUnitor.inv)
    (P a.left).leftUnitor.inv ≫
      (hE a.left).isoColimitHomElements.inv

/-- The arrow-to-limit Kan comparison sends each generator to its pointwise
Kan structure map indexed by the base-changed morphism. -/
@[reassoc]
theorem ι_stageArrowKanComparison (a : Arrow I) (x : (F.stageArrowWeight D U a).Elementsᵒᵖ) :
    colimit.ι ((Elements.π (F.stageArrowWeight D U a)).op ⋙ P a.left) x ≫
      F.stageArrowKanComparison c U X δ P E hE a =
    (E a.left).hom.app (op x.unop.obj) ≫ (E a.left).right.map
      ((F.stageArrowLimitWeightComparison c U X δ a).app x.unop.obj x.unop.val).op := by
  unfold stageArrowKanComparison
  rw [Elements.ι_mapWeightedColimit_assoc]
  simp only [Functor.leftUnitor_inv_app,
    LeftExtension.IsPointwiseLeftKanExtensionAt.ι_isoColimitHomElements_inv]
  erw [Category.id_comp]
  rfl

/-- The stage-arrow comparison intertwines maps of weights and presheaves with
the maps of their pointwise Kan extensions. -/
theorem stageArrowKanComparison_naturality
    (μ : ∀ ⦃i j : I⦄ (a : i ⟶ j), U j ⟶ (F.stageFunctor D a).obj (U i))
    {a b : Arrow I} (q : a ⟶ b)
    (p : P a.left ⟶ (F.stageFunctor D q.left).op ⋙ P b.left)
    (θ : (E a.left).right ⟶ (E b.left).right)
    (hθ : ∀ V : F.obj (.mk (D.obj a.left)), (E a.left).hom.app (op V) ≫
        θ.app (op ((F.stageLimitFunctor c a.left).obj V)) =
      p.app (op V) ≫ (E b.left).hom.app (op ((F.stageFunctor D q.left).obj V)) ≫
        (E b.left).right.map ((F.stageLimitFunctorIso c q.left).inv.app V).op)
    (hWeight : F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) q ≫
        whiskerLeft (F.stageFunctor D q.left) (F.stageArrowLimitWeightComparison c U X δ b) =
      F.stageArrowLimitWeightComparison c U X δ a ≫ F.stageLimitWeightTransition c X q.left) :
    Elements.mapWeightedColimit (F.stageFunctor D q.left)
        (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) q) p ≫
      F.stageArrowKanComparison c U X δ P E hE b =
    F.stageArrowKanComparison c U X δ P E hE a ≫ θ.app (op X) := by
  apply colimit.hom_ext
  intro x
  let V := x.unop.obj
  let f := (F.stageArrowLimitWeightComparison c U X δ a).app V x.unop.val
  have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hWeight V) x.unop.val
  change (F.stageArrowLimitWeightComparison c U X δ b).app
      ((F.stageFunctor D q.left).obj V)
      ((F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) q).app V x.unop.val) =
    f ≫ (F.stageLimitFunctorIso c q.left).inv.app V at hw
  rw [Elements.ι_mapWeightedColimit_assoc, F.ι_stageArrowKanComparison,
    F.ι_stageArrowKanComparison_assoc]
  change p.app (op V) ≫ (E b.left).hom.app (op ((F.stageFunctor D q.left).obj V)) ≫
      (E b.left).right.map ((F.stageArrowLimitWeightComparison c U X δ b).app
        ((F.stageFunctor D q.left).obj V)
        ((F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) q).app V x.unop.val)).op =
    (E a.left).hom.app (op V) ≫ (E a.left).right.map f.op ≫ θ.app (op X)
  rw [hw, op_comp, Functor.map_comp, θ.naturality f.op,
    ← Category.assoc ((E a.left).hom.app (op V)), hθ, Category.assoc, Category.assoc]

end KanComparison

section KanDiagramComparison

variable {A : Type*} [Category* A]
variable (P : ∀ i, (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ A)
variable (G : I ⥤ (F.obj (.mk c.pt))ᵒᵖ ⥤ A)
variable (η : ∀ i, P i ⟶ (F.stageLimitFunctor c i).op ⋙ G.obj i)
variable (hE : ∀ i, (LeftExtension.mk (G.obj i) (η i)).IsPointwiseLeftKanExtensionAt (op X))
variable [∀ a : Arrow I, HasColimit ((Elements.π (F.stageArrowWeight D U a)).op ⋙ P a.left)]
variable [∀ i, HasColimit ((Elements.π (F.stageLimitWeight c X i)).op ⋙ P i)]
variable [∀ i, HasColimit (CostructuredArrow.proj (F.stageLimitFunctor c i).op (op X) ⋙ P i)]

/-- The comparison along arrow weights is natural into the evaluation of the
stage Kan extension diagram at the chosen limit object. -/
@[expose]
def stageArrowKanDiagramComparison
    (μ : ∀ ⦃i j : I⦄ (a : i ⟶ j), U j ⟶ (F.stageFunctor D a).obj (U i))
    (μId : ∀ i, μ (𝟙 i) ≫ (F.stageFunctorId D i).hom.app (U i) = 𝟙 (U i))
    (μComp : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k),
      μ (f ≫ g) ≫ (F.stageFunctorComp D f g).hom.app (U i) =
        μ g ≫ (F.stageFunctor D g).map (μ f))
    (hδ : ∀ ⦃i j : I⦄ (f : i ⟶ j),
      δ j ≫ (F.stageLimitFunctor c j).map (μ f) ≫
        (F.stageLimitFunctorIso c f).hom.app (U i) = δ i)
    (p : ∀ ⦃i j : I⦄ (a : i ⟶ j), P i ⟶ (F.stageFunctor D a).op ⋙ P j)
    (pId : ∀ i, p (𝟙 i) = whiskerRight (NatTrans.op (F.stageFunctorId D i).hom) (P i))
    (pComp : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k),
      p (f ≫ g) = (p f ≫ whiskerLeft (F.stageFunctor D f).op (p g)) ≫
        whiskerRight (NatTrans.op (F.stageFunctorComp D f g).hom) (P k))
    (hG : ∀ ⦃i j : I⦄ (f : i ⟶ j) (V : F.obj (.mk (D.obj i))),
      (η i).app (op V) ≫ (G.map f).app (op ((F.stageLimitFunctor c i).obj V)) =
        (p f).app (op V) ≫ (η j).app (op ((F.stageFunctor D f).obj V)) ≫
          (G.obj j).map ((F.stageLimitFunctorIso c f).inv.app V).op) :
    F.stageArrowWeightedDiagram D U (fun {_ _} h ↦ μ h) μId μComp P
        (fun {_ _} h ↦ p h) pId (fun {_ _ _} f g ↦ pComp f g) ⟶
      Arrow.leftFunc ⋙ G ⋙ (evaluation _ _).obj (op X) where
  app a := F.stageArrowKanComparison c U X δ P _
    hE a
  naturality _ _ q :=
    F.stageArrowKanComparison_naturality c U X δ P _ hE (fun {_ _} h ↦ μ h)
      q (p q.left) (G.map q.left) (hG q.left)
      (F.stageArrowLimitWeightComparison_naturality c U X δ (fun {_ _} h ↦ μ h)
        (fun {_ _} f ↦ hδ f) q)

end KanDiagramComparison


end CategoryTheory.Pseudofunctor
