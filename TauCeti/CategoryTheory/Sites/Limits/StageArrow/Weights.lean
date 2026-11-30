/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Comma.Arrow.StageColimits
public import TauCeti.CategoryTheory.Elements.WeightedColimit.Diagram
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Hom weights for arrows between stages

A family of evaluation objects and their transition maps defines Hom weights on
the category of stage arrows. The maps of weights are induced by the natural
comparisons of a pseudofunctor on commutative squares. On identity arrows the
weighted colimit evaluates the presheaf at the chosen stage object.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Bicategory Opposite

namespace CategoryTheory.Pseudofunctor

universe v u

variable {I B : Type*} [Category I] [Category B]
variable (F : LocallyDiscrete B ⥤ᵖ Cat.{v, u}) (D : I ⥤ B)

/-- The category-valued transition along an arrow of the index category. -/
abbrev stageFunctor {i j : I} (a : i ⟶ j) :
    F.obj (.mk (D.obj i)) ⥤ F.obj (.mk (D.obj j)) :=
  (F.map (D.map a).toLoc).toFunctor

/-- The unit comparison for the category-valued transition. -/
abbrev stageFunctorId (i : I) : F.stageFunctor D (𝟙 i) ≅ 𝟭 (F.obj (.mk (D.obj i))) :=
  Cat.Hom.toNatIso (F.mapId' (D.map (𝟙 i)).toLoc (congrArg Quiver.Hom.toLoc (D.map_id i)))

/-- The pseudofunctor's comparison from a composite transition to its factors. -/
abbrev stageFunctorComp {i j k : I} (a : i ⟶ j) (b : j ⟶ k) :
    F.stageFunctor D (a ≫ b) ≅ F.stageFunctor D a ⋙ F.stageFunctor D b :=
  Cat.Hom.toNatIso (F.mapComp' (D.map a).toLoc (D.map b).toLoc (D.map (a ≫ b)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm))

/-- The pseudofunctor comparison for a specified factorization of a stage arrow. -/
abbrev stageFunctorFactorization {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (r : i ⟶ k) (hr : a ≫ b = r) :
    F.stageFunctor D r ≅ F.stageFunctor D a ⋙ F.stageFunctor D b :=
  Cat.Hom.toNatIso (F.mapComp' (D.map a).toLoc (D.map b).toLoc (D.map r).toLoc
    (congrArg Quiver.Hom.toLoc ((D.map_comp a b).symm.trans (congrArg D.map hr))))

private theorem stageArrowCommSq {a b : Arrow I} (g : a ⟶ b) :
    CommSq (D.map a.hom) (D.map g.left) (D.map g.right) (D.map b.hom) :=
  D.map_commSq ⟨g.w.symm⟩

/-- The pseudofunctor comparison of the paths around an arrow-category square. -/
def stageArrowSquareIso {a b : Arrow I} (g : a ⟶ b) :
    F.stageFunctor D a.hom ⋙ F.stageFunctor D g.right ≅
      F.stageFunctor D g.left ⋙ F.stageFunctor D b.hom :=
  Cat.Hom.toNatIso (F.isoMapOfCommSq (stageArrowCommSq D g).toLoc)

/-- The square comparison factors through the pseudofunctor image of
its diagonal. -/
theorem stageArrowSquareIso_hom_app_factor {a b : Arrow I} (q : a ⟶ b)
    (V : F.obj (.mk (D.obj a.left))) :
    (F.stageArrowSquareIso D q).hom.app V =
      (F.stageFunctorFactorization D a.hom q.right (a.hom ≫ q.right) rfl).inv.app V ≫
        (F.stageFunctorFactorization D q.left b.hom (a.hom ≫ q.right) q.w).hom.app V := by
  unfold stageArrowSquareIso
  have hIso := F.isoMapOfCommSq_eq (stageArrowCommSq D q).toLoc
    (D.map (a.hom ≫ q.right)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_comp a.hom q.right).symm)
  exact NatTrans.congr_app (congrArg (fun e ↦ Cat.Hom₂.toNatTrans e.hom) hIso) V

variable (U : ∀ i, F.obj (.mk (D.obj i)))
variable (μ : ∀ ⦃i j : I⦄ (a : i ⟶ j), U j ⟶ (F.stageFunctor D a).obj (U i))

/-- At an arrow, the Hom weight on its source evaluates base changes at the
chosen object of its target. -/
abbrev stageArrowWeight (a : Arrow I) :
    F.obj (.mk (D.obj a.left)) ⥤ Type v :=
  F.stageFunctor D a.hom ⋙ coyoneda.obj (op (U a.right))

/-- A commuting square carries the Hom weight along its source arrow. -/
def stageArrowWeightMap {a b : Arrow I} (g : a ⟶ b) :
    F.stageArrowWeight D U a ⟶ F.stageFunctor D g.left ⋙ F.stageArrowWeight D U b where
  app X := TypeCat.ofHom fun s ↦
    μ g.right ≫ (F.stageFunctor D g.right).map s ≫ (stageArrowSquareIso F D g).hom.app X
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro s
    change μ g.right ≫ (F.stageFunctor D g.right).map (s ≫ (F.stageFunctor D a.hom).map f) ≫
        (stageArrowSquareIso F D g).hom.app Y =
      (μ g.right ≫ (F.stageFunctor D g.right).map s ≫ (stageArrowSquareIso F D g).hom.app X) ≫
        (F.stageFunctor D b.hom).map ((F.stageFunctor D g.left).map f)
    have h := (stageArrowSquareIso F D g).hom.naturality f
    change (F.stageFunctor D g.right).map ((F.stageFunctor D a.hom).map f) ≫
        (stageArrowSquareIso F D g).hom.app Y =
      (stageArrowSquareIso F D g).hom.app X ≫
        (F.stageFunctor D b.hom).map ((F.stageFunctor D g.left).map f) at h
    simp only [Functor.map_comp, Category.assoc, h]

/-- A weight element is mapped by changing the target stage and using the square comparison. -/
theorem stageArrowWeightMap_app_apply {a b : Arrow I} (g : a ⟶ b)
    (X : F.obj (.mk (D.obj a.left))) (s : (F.stageArrowWeight D U a).obj X) :
    (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) g).app X s =
      μ g.right ≫ (F.stageFunctor D g.right).map s ≫
        (F.stageArrowSquareIso D g).hom.app X := by
  unfold stageArrowWeightMap
  rfl

private lemma stageArrowSquareIso_id_app (a : Arrow I) (X : F.obj (.mk (D.obj a.left))) :
    (F.stageArrowSquareIso D (𝟙 a)).hom.app X ≫
      (F.stageFunctor D a.hom).map ((F.stageFunctorId D a.left).hom.app X) =
      (F.stageFunctorId D a.right).hom.app ((F.stageFunctor D a.hom).obj X) := by
  have h := F.isoMapOfCommSq_hom_whiskerRight_mapId' (stageArrowCommSq D (𝟙 a)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id a.left))
    (congrArg Quiver.Hom.toLoc (D.map_id a.right))
  have hX := congrArg (fun g ↦ Cat.Hom₂.toNatTrans g |>.app X) h
  simpa only [stageArrowSquareIso, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.rightUnitor_hom_app, Cat.leftUnitor_inv_app, eqToHom_refl, Category.comp_id] using! hX

private lemma stageArrowSquareIso_comp_app {a b c : Arrow I} (f : a ⟶ b) (g : b ⟶ c)
    (X : F.obj (.mk (D.obj a.left))) :
    (F.stageArrowSquareIso D (f ≫ g)).hom.app X ≫
      (F.stageFunctor D c.hom).map ((F.stageFunctorComp D f.left g.left).hom.app X) =
      (F.stageFunctorComp D f.right g.right).hom.app ((F.stageFunctor D a.hom).obj X) ≫
        (F.stageFunctor D g.right).map ((F.stageArrowSquareIso D f).hom.app X) ≫
          (F.stageArrowSquareIso D g).hom.app ((F.stageFunctor D f.left).obj X) := by
  have h := F.isoMapOfCommSq_hom_whiskerRight_mapComp'_app
    (stageArrowCommSq D f).toLoc (stageArrowCommSq D g).toLoc (stageArrowCommSq D (f ≫ g)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_comp f.left g.left).symm)
    (congrArg Quiver.Hom.toLoc (D.map_comp f.right g.right).symm) X
  simpa only [stageArrowSquareIso, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, Category.comp_id, Category.assoc] using! h

variable (μId : ∀ i, μ (𝟙 i) ≫ (F.stageFunctorId D i).hom.app (U i) = 𝟙 (U i))
variable (μComp : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k),
  μ (f ≫ g) ≫ (F.stageFunctorComp D f g).hom.app (U i) =
    μ g ≫ (F.stageFunctor D g).map (μ f))

include μId in
/-- Weight maps over identity squares are the unit comparisons. -/
lemma stageArrowWeightMap_id (a : Arrow I) :
    F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) (𝟙 a) ≫
      whiskerRight (F.stageFunctorId D a.left).hom (F.stageArrowWeight D U a) =
        𝟙 (F.stageArrowWeight D U a) := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro s
  change (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) (𝟙 a)).app X s ≫
      (F.stageFunctor D a.hom).map ((F.stageFunctorId D a.left).hom.app X) = s
  rw [F.stageArrowWeightMap_app_apply]
  change (μ (𝟙 a.right) ≫ (F.stageFunctor D (𝟙 a.right)).map s ≫
      (F.stageArrowSquareIso D (𝟙 a)).hom.app X) ≫
        (F.stageFunctor D a.hom).map ((F.stageFunctorId D a.left).hom.app X) = s
  have hn := (F.stageFunctorId D a.right).hom.naturality s
  change (F.stageFunctor D (𝟙 a.right)).map s ≫
      (F.stageFunctorId D a.right).hom.app ((F.stageFunctor D a.hom).obj X) =
    (F.stageFunctorId D a.right).hom.app (U a.right) ≫ s at hn
  rw [Category.assoc, Category.assoc, F.stageArrowSquareIso_id_app, hn, ← Category.assoc, μId]
  exact Category.id_comp _

include μComp in
/-- Weight maps respect composition of arrow-category squares. -/
lemma stageArrowWeightMap_comp {a b c : Arrow I} (f : a ⟶ b) (g : b ⟶ c) :
    F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) (f ≫ g) ≫
      whiskerRight (F.stageFunctorComp D f.left g.left).hom (F.stageArrowWeight D U c) =
        F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) f ≫
          whiskerLeft (F.stageFunctor D f.left)
            (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) g) := by
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro s
  change (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) (f ≫ g)).app X s ≫
      (F.stageFunctor D c.hom).map ((F.stageFunctorComp D f.left g.left).hom.app X) =
    (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) g).app ((F.stageFunctor D f.left).obj X)
      ((F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) f).app X s)
  rw [F.stageArrowWeightMap_app_apply, F.stageArrowWeightMap_app_apply,
    F.stageArrowWeightMap_app_apply]
  change (μ (f.right ≫ g.right) ≫ (F.stageFunctor D (f.right ≫ g.right)).map s ≫
      (F.stageArrowSquareIso D (f ≫ g)).hom.app X) ≫
        (F.stageFunctor D c.hom).map ((F.stageFunctorComp D f.left g.left).hom.app X) =
    μ g.right ≫ (F.stageFunctor D g.right).map (μ f.right ≫
        (F.stageFunctor D f.right).map s ≫ (F.stageArrowSquareIso D f).hom.app X) ≫
      (F.stageArrowSquareIso D g).hom.app ((F.stageFunctor D f.left).obj X)
  have hn := (F.stageFunctorComp D f.right g.right).hom.naturality s
  change (F.stageFunctor D (f.right ≫ g.right)).map s ≫
      (F.stageFunctorComp D f.right g.right).hom.app ((F.stageFunctor D a.hom).obj X) =
    (F.stageFunctorComp D f.right g.right).hom.app (U a.right) ≫
      (F.stageFunctor D g.right).map ((F.stageFunctor D f.right).map s) at hn
  simp only [Category.assoc, F.stageArrowSquareIso_comp_app, Functor.map_comp]
  rw [reassoc_of% hn, ← Category.assoc (μ (f.right ≫ g.right)), μComp, Category.assoc]

/-- The square between identity arrows is the unit comparison. -/
theorem stageArrowSquareIso_diagonal {i j : I} (f : i ⟶ j)
    (V : F.obj (.mk (D.obj i))) :
    (F.stageArrowSquareIso D
        (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 i) ⟶ Arrow.mk (𝟙 j))).hom.app V ≫
      (F.stageFunctorId D j).hom.app ((F.stageFunctor D f).obj V) =
      (F.stageFunctor D f).map ((F.stageFunctorId D i).hom.app V) := by
  let g : Arrow.mk (𝟙 i) ⟶ Arrow.mk (𝟙 j) := Arrow.homMk f f (by simp)
  have h := F.isoMapOfCommSq_hom_whiskerLeft_mapId'
    (stageArrowCommSq D g).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id i))
    (congrArg Quiver.Hom.toLoc (D.map_id j))
  have ha := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans h) V
  simp only [Cat.Hom.toNatTrans_comp, Cat.whiskerLeft_toNatTrans,
    Cat.whiskerRight_toNatTrans, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Cat.leftUnitor_hom_toNatTrans, Cat.rightUnitor_inv_toNatTrans,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Category.comp_id] at ha
  exact ha.trans (Category.comp_id _)

/-- The square comparison on a fixed-source row becomes the inverse
factorization comparison after removing the source identity. -/
@[reassoc]
theorem stageArrowSquareIso_sourceRow {i : I} {a b : Under i} (f : a ⟶ b)
    (V : F.obj (.mk (D.obj i))) :
    (F.stageArrowSquareIso D (Arrow.homMk (𝟙 i) f.right
        ((Category.id_comp _).trans (Under.w f).symm) :
        Arrow.mk a.hom ⟶ Arrow.mk b.hom)).hom.app V ≫
      (F.stageFunctor D b.hom).map ((F.stageFunctorId D i).hom.app V) =
    (F.stageFunctorFactorization D a.hom f.right b.hom (Under.w f)).inv.app V := by
  let q : Arrow.mk a.hom ⟶ Arrow.mk b.hom :=
    Arrow.homMk (𝟙 i) f.right ((Category.id_comp _).trans (Under.w f).symm)
  let R := F.stageFunctorFactorization D a.hom f.right b.hom (Under.w f)
  let S := F.stageFunctorFactorization D (𝟙 i) b.hom b.hom (Category.id_comp _)
  have h : (F.stageArrowSquareIso D q).hom.app V = R.inv.app V ≫ S.hom.app V := by
    unfold stageArrowSquareIso
    have hIso := F.isoMapOfCommSq_eq (stageArrowCommSq D q).toLoc (D.map b.hom).toLoc
      (congrArg Quiver.Hom.toLoc ((D.map_comp a.hom f.right).symm.trans
        (congrArg D.map (Under.w f))))
    exact NatTrans.congr_app (congrArg (fun e ↦ Cat.Hom₂.toNatTrans e.hom) hIso) V
  have hId : S.hom.app V ≫
      (F.stageFunctor D b.hom).map ((F.stageFunctorId D i).hom.app V) = 𝟙 _ :=
    F.mapComp'_hom_app_comp_map_mapId'_hom_app (D.map (𝟙 i)).toLoc
      (congrArg Quiver.Hom.toLoc (D.map_id i)) (D.map b.hom).toLoc
      (congrArg Quiver.Hom.toLoc ((D.map_comp (𝟙 i) b.hom).symm.trans
        (congrArg D.map (Category.id_comp b.hom)))) V
  change (F.stageArrowSquareIso D q).hom.app V ≫
      (F.stageFunctor D b.hom).map ((F.stageFunctorId D i).hom.app V) = R.inv.app V
  rw [h, Category.assoc, hId, Category.comp_id]

section WeightedDiagram

variable {A : Type*} [Category* A]
variable (P : ∀ i, (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ A)
variable (p : ∀ ⦃i j : I⦄ (a : i ⟶ j), P i ⟶ (F.stageFunctor D a).op ⋙ P j)
variable [∀ a : Arrow I, HasColimit ((Elements.π (F.stageArrowWeight D U a)).op ⋙ P a.left)]

/-- Evaluate the presheaves at the chosen stage objects, using the coherent
comparison of objects and of presheaves for each transition. -/
@[expose]
def stageSectionDiagram
    (pId : ∀ i, p (𝟙 i) = whiskerRight (NatTrans.op (F.stageFunctorId D i).hom) (P i))
    (pComp : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k),
      p (f ≫ g) = (p f ≫ whiskerLeft (F.stageFunctor D f).op (p g)) ≫
        whiskerRight (NatTrans.op (F.stageFunctorComp D f g).hom) (P k)) :
    I ⥤ A where
  obj i := (P i).obj (op (U i))
  map {i j} f := (p f).app (op (U i)) ≫ (P j).map (μ f).op
  map_id i := by
    rw [pId]
    change (P i).map ((F.stageFunctorId D i).hom.app (U i)).op ≫ (P i).map (μ (𝟙 i)).op = _
    rw [← Functor.map_comp, ← op_comp, μId, op_id]
    exact (P i).map_id _
  map_comp {i j k} f g := by
    rw [pComp]
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, NatTrans.op_app,
      Functor.op_obj, unop_op, Category.assoc]
    rw [← Functor.map_comp, ← op_comp, μComp]
    simp only [op_comp, Functor.map_comp]
    have hn := (p g).naturality (μ f).op
    change (P j).map (μ f).op ≫ (p g).app (op (U j)) =
      (p g).app (op ((F.stageFunctor D f).obj (U i))) ≫
        (P k).map ((F.stageFunctor D g).map (μ f)).op at hn
    rw [reassoc_of% hn]

/-- The stage section diagram assigns to a stage arrow the colimit of its Hom
weight with coefficients in the sheaf at the source stage. -/
@[expose]
def stageArrowWeightedDiagram
    (pId : ∀ i, p (𝟙 i) = whiskerRight (NatTrans.op (F.stageFunctorId D i).hom) (P i))
    (pComp : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k),
      p (f ≫ g) = (p f ≫ whiskerLeft (F.stageFunctor D f).op (p g)) ≫
        whiskerRight (NatTrans.op (F.stageFunctorComp D f g).hom) (P k)) :
    Arrow I ⥤ A :=
  TauCeti.weightedColimitDiagram
    (fun {_ _} f ↦ F.stageFunctor D f.left)
    (fun a ↦ (F.stageFunctorId D a.left).hom)
    (fun {_ _ _} f g ↦ (F.stageFunctorComp D f.left g.left).hom)
    (F.stageArrowWeight D U) (fun a ↦ P a.left)
    (fun {_ _} f ↦ F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) f)
    (fun {_ _} f ↦ p f.left)
    (fun a ↦ F.stageArrowWeightMap_id D U (fun {_ _} h ↦ μ h) μId a)
    (fun a ↦ pId a.left)
    (fun {_ _ _} f g ↦ F.stageArrowWeightMap_comp D U (fun {_ _} h ↦ μ h) μComp f g)
    (fun {_ _ _} f g ↦ pComp f.left g.left)

private def identityArrowWeightCorepresentableBy (i : I) :
    (F.stageArrowWeight D U (.mk (𝟙 i))).CorepresentableBy (U i) :=
  Functor.corepresentableByEquiv.symm
    (Functor.isoWhiskerRight (F.stageFunctorId D i).symm (coyoneda.obj (op (U i))))

/-- The weighted colimit at an identity arrow is evaluation at the chosen
object of its stage. -/
def identityArrowWeightColimitIso (i : I) :
    colimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ P (Arrow.mk (𝟙 i)).left) ≅
      (P i).obj (op (U i)) := by
  let h := Elements.isInitialOfCorepresentableBy (F.identityArrowWeightCorepresentableBy D U i)
  exact (colimit.isColimit _).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal h.op _)

/-- On a colimit leg the identity-arrow comparison evaluates the morphism
classified by the given element of the Hom weight. -/
@[reassoc]
theorem ι_identityArrowWeightColimitIso_hom (i : I)
    (x : (F.stageArrowWeight D U (.mk (𝟙 i))).Elementsᵒᵖ) :
    colimit.ι ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙
        P (Arrow.mk (𝟙 i)).left) x ≫
      (F.identityArrowWeightColimitIso D U P i).hom =
      (P i).map (x.unop.val ≫ (F.stageFunctorId D i).hom.app x.unop.obj).op := by
  unfold identityArrowWeightColimitIso
  rw [colimit.comp_coconePointUniqueUpToIso_hom]
  rfl

/-- The identity-arrow colimit has the chosen object as its distinguished
generator, given by the inverse unit comparison. -/
@[expose]
def identityArrowWeightElement (i : I) :
    (F.stageArrowWeight D U (.mk (𝟙 i))).Elementsᵒᵖ :=
  op ((F.stageArrowWeight D U (.mk (𝟙 i))).elementsMk (U i)
    ((F.stageFunctorId D i).inv.app (U i)))

/-- The inverse evaluation comparison is the inclusion of the distinguished generator. -/
@[simp, reassoc]
theorem identityArrowWeightColimitIso_inv (i : I) :
    (F.identityArrowWeightColimitIso D U P i).inv =
      colimit.ι ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙
        P (Arrow.mk (𝟙 i)).left) (F.identityArrowWeightElement D U i) := by
  apply (cancel_mono (F.identityArrowWeightColimitIso D U P i).hom).mp
  rw [Iso.inv_hom_id]
  erw [F.ι_identityArrowWeightColimitIso_hom D U P i (F.identityArrowWeightElement D U i)]
  change 𝟙 _ = (P i).map (((F.stageFunctorId D i).inv.app (U i)) ≫
    (F.stageFunctorId D i).hom.app (U i)).op
  rw [Iso.inv_hom_id_app, op_id]
  exact ((P i).map_id _).symm

/-- Restriction of the arrow diagram to identity arrows recovers the ordinary
diagram of sections. -/
@[expose]
def stageArrowWeightedDiagramDiagonalIso
    (pId : ∀ i, p (𝟙 i) = whiskerRight (NatTrans.op (F.stageFunctorId D i).hom) (P i))
    (pComp : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k),
      p (f ≫ g) = (p f ≫ whiskerLeft (F.stageFunctor D f).op (p g)) ≫
        whiskerRight (NatTrans.op (F.stageFunctorComp D f g).hom) (P k)) :
    TauCeti.identityArrow ⋙ F.stageArrowWeightedDiagram D U (fun {_ _} h ↦ μ h)
        μId μComp P (fun {_ _} h ↦ p h) pId (fun {_ _ _} f g ↦ pComp f g) ≅
      F.stageSectionDiagram D U (fun {_ _} h ↦ μ h) μId μComp P
        (fun {_ _} h ↦ p h) pId (fun {_ _ _} f g ↦ pComp f g) :=
  by
    let H := F.stageArrowWeightedDiagram D U (fun {_ _} h ↦ μ h)
      μId μComp P (fun {_ _} h ↦ p h) pId (fun {_ _ _} f g ↦ pComp f g)
    let K (i : I) := Arrow.mk (𝟙 i)
    let e (i : I) := eqToIso (TauCeti.identityArrow_obj i)
    refine Functor.isoWhiskerRight (TauCeti.identityArrow.isoCopyObj K e) H ≪≫
      NatIso.ofComponents (fun i ↦ F.identityArrowWeightColimitIso D U P i) ?_
    intro i j f
    let g : Arrow.mk (𝟙 i) ⟶ Arrow.mk (𝟙 j) := Arrow.homMk f f (by simp)
    change H.map _ ≫ (F.identityArrowWeightColimitIso D U P j).hom =
      (F.identityArrowWeightColimitIso D U P i).hom ≫ _
    have hf : (TauCeti.identityArrow.copyObj K e).map f = g :=
      TauCeti.identityArrow_map_transported f
    rw [hf]
    let _ : HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ P i) :=
      inferInstanceAs (HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙
        P (Arrow.mk (𝟙 i)).left))
    let _ : HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 j)))).op ⋙ P j) :=
      inferInstanceAs (HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 j)))).op ⋙
        P (Arrow.mk (𝟙 j)).left))
    change Elements.mapWeightedColimit (F.stageFunctor D f)
        (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) g) (p f) ≫
        (F.identityArrowWeightColimitIso D U P j).hom =
      (F.identityArrowWeightColimitIso D U P i).hom ≫
        (p f).app (op (U i)) ≫ (P j).map (μ f).op
    apply colimit.hom_ext
    intro x
    rw [Elements.ι_mapWeightedColimit_assoc]
    erw [
      F.ι_identityArrowWeightColimitIso_hom D U P j,
      F.ι_identityArrowWeightColimitIso_hom_assoc D U P i]
    let s := x.unop.val ≫ (F.stageFunctorId D i).hom.app x.unop.obj
    have h := (p f).naturality s.op
    change (P i).map s.op ≫ (p f).app (op (U i)) =
      (p f).app (op x.unop.obj) ≫ (P j).map ((F.stageFunctor D f).map s).op at h
    rw [reassoc_of% h]
    apply congrArg ((p f).app (op x.unop.obj) ≫ ·)
    rw [← Functor.map_comp, ← op_comp]
    apply congrArg (fun t : U j ⟶ (F.stageFunctor D f).obj x.unop.obj ↦ (P j).map t.op)
    change (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) g).app x.unop.obj x.unop.val ≫
      (F.stageFunctorId D j).hom.app ((F.stageFunctor D f).obj x.unop.obj) =
      μ f ≫ (F.stageFunctor D f).map s
    have hSquare := F.stageArrowSquareIso_diagonal D f x.unop.obj
    change (F.stageArrowSquareIso D g).hom.app x.unop.obj ≫
      (F.stageFunctorId D j).hom.app ((F.stageFunctor D f).obj x.unop.obj) =
      (F.stageFunctor D f).map ((F.stageFunctorId D i).hom.app x.unop.obj) at hSquare
    simp only [stageArrowWeightMap_app_apply, Category.assoc, s, Functor.map_comp]
    erw [hSquare]
    rfl

end WeightedDiagram

end CategoryTheory.Pseudofunctor
