/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.Stage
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
    -- The two actions of a Hom weight are postcomposition by the corresponding stage maps.
    change μ g.right ≫ (F.stageFunctor D g.right).map (s ≫ (F.stageFunctor D a.hom).map f) ≫
        (stageArrowSquareIso F D g).hom.app Y =
      (μ g.right ≫ (F.stageFunctor D g.right).map s ≫ (stageArrowSquareIso F D g).hom.app X) ≫
        (F.stageFunctor D b.hom).map ((F.stageFunctor D g.left).map f)
    have h := (stageArrowSquareIso F D g).hom.naturality f
    -- Expand the two composite functors in the square comparison’s naturality.
    change (F.stageFunctor D g.right).map ((F.stageFunctor D a.hom).map f) ≫
        (stageArrowSquareIso F D g).hom.app Y =
      (stageArrowSquareIso F D g).hom.app X ≫
        (F.stageFunctor D b.hom).map ((F.stageFunctor D g.left).map f) at h
    simp only [Functor.map_comp, Category.assoc, h]

/-- A weight element is mapped by changing the target stage and using the square comparison. -/
@[simp]
theorem stageArrowWeightMap_app_apply {a b : Arrow I} (g : a ⟶ b)
    (X : F.obj (.mk (D.obj a.left))) (s : U a.right ⟶ (F.stageFunctor D a.hom).obj X) :
    -- The ascription states the component between the unfolded Hom types, the simp normal form
    -- of the objects of the two Hom weights.
    (show (U a.right ⟶ (F.stageFunctor D a.hom).obj X) ⟶
        (U b.right ⟶ (F.stageFunctor D b.hom).obj ((F.stageFunctor D g.left).obj X)) from
      (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) g).app X) s =
      μ g.right ≫ (F.stageFunctor D g.right).map s ≫
        (F.stageArrowSquareIso D g).hom.app X := by
  unfold stageArrowWeightMap
  rfl

/-- Over an identity square, the square comparison followed by the source unit comparison
is the target unit comparison. -/
@[reassoc]
lemma stageArrowSquareIso_id_app (a : Arrow I) (X : F.obj (.mk (D.obj a.left))) :
    (F.stageArrowSquareIso D (𝟙 a)).hom.app X ≫
      (F.stageFunctor D a.hom).map ((F.stageFunctorId D a.left).hom.app X) =
      (F.stageFunctorId D a.right).hom.app ((F.stageFunctor D a.hom).obj X) :=
  F.isoMapOfCommSq_hom_whiskerRight_mapId'_app (stageArrowCommSq D (𝟙 a)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id a.left))
    (congrArg Quiver.Hom.toLoc (D.map_id a.right)) X

/-- The square comparison of a composite square, followed by the source composition
comparison, is the target composition comparison followed by the two square comparisons. -/
@[reassoc]
lemma stageArrowSquareIso_comp_app {a b c : Arrow I} (f : a ⟶ b) (g : b ⟶ c)
    (X : F.obj (.mk (D.obj a.left))) :
    (F.stageArrowSquareIso D (f ≫ g)).hom.app X ≫
      (F.stageFunctor D c.hom).map ((F.stageFunctorComp D f.left g.left).hom.app X) =
      (F.stageFunctorComp D f.right g.right).hom.app ((F.stageFunctor D a.hom).obj X) ≫
        (F.stageFunctor D g.right).map ((F.stageArrowSquareIso D f).hom.app X) ≫
          (F.stageArrowSquareIso D g).hom.app ((F.stageFunctor D f.left).obj X) :=
  F.isoMapOfCommSq_hom_whiskerRight_mapComp'_app
    (stageArrowCommSq D f).toLoc (stageArrowCommSq D g).toLoc (stageArrowCommSq D (f ≫ g)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_comp f.left g.left).symm)
    (congrArg Quiver.Hom.toLoc (D.map_comp f.right g.right).symm) X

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
  -- Evaluate the composite of natural transformations on the Hom element.
  change (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) (𝟙 a)).app X s ≫
      (F.stageFunctor D a.hom).map ((F.stageFunctorId D a.left).hom.app X) = s
  rw [F.stageArrowWeightMap_app_apply]
  -- The right projection of an identity arrow square is the stage identity.
  change (μ (𝟙 a.right) ≫ (F.stageFunctor D (𝟙 a.right)).map s ≫
      (F.stageArrowSquareIso D (𝟙 a)).hom.app X) ≫
        (F.stageFunctor D a.hom).map ((F.stageFunctorId D a.left).hom.app X) = s
  have hn := (F.stageFunctorId D a.right).hom.naturality s
  -- The identity functor sends the underlying Hom element to itself.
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
  -- The outer whiskerings evaluate as the two pointwise weight transitions.
  change (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) (f ≫ g)).app X s ≫
      (F.stageFunctor D c.hom).map ((F.stageFunctorComp D f.left g.left).hom.app X) =
    (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) g).app ((F.stageFunctor D f.left).obj X)
      ((F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) f).app X s)
  rw [F.stageArrowWeightMap_app_apply, F.stageArrowWeightMap_app_apply,
    F.stageArrowWeightMap_app_apply]
  -- The right projection of an arrow composite is the composite of the right projections.
  change (μ (f.right ≫ g.right) ≫ (F.stageFunctor D (f.right ≫ g.right)).map s ≫
      (F.stageArrowSquareIso D (f ≫ g)).hom.app X) ≫
        (F.stageFunctor D c.hom).map ((F.stageFunctorComp D f.left g.left).hom.app X) =
    μ g.right ≫ (F.stageFunctor D g.right).map (μ f.right ≫
        (F.stageFunctor D f.right).map s ≫ (F.stageArrowSquareIso D f).hom.app X) ≫
      (F.stageArrowSquareIso D g).hom.app ((F.stageFunctor D f.left).obj X)
  have hn := (F.stageFunctorComp D f.right g.right).hom.naturality s
  -- Write the composite-functor action on the right side of the naturality square.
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
      (F.stageFunctor D f).map ((F.stageFunctorId D i).hom.app V) :=
  F.isoMapOfCommSq_hom_whiskerLeft_mapId'_app
    (stageArrowCommSq D (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 i) ⟶ Arrow.mk (𝟙 j))).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id i))
    (congrArg Quiver.Hom.toLoc (D.map_id j)) V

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
  -- The source-row square has identity left component.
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
    -- The opposite unit comparison acts by applying the presheaf to its opposite morphism.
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
    -- On opposite morphisms the transition pullback maps by the opposite stage morphism.
    change (P j).map (μ f).op ≫ (p g).app (op (U j)) =
      (p g).app (op ((F.stageFunctor D f).obj (U i))) ≫
        (P k).map ((F.stageFunctor D g).map (μ f)).op at hn
    rw [reassoc_of% hn]

/-- The stage section diagram assigns to a stage arrow the colimit of its Hom
weight with coefficients in the sheaf at the source stage. -/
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

section IdentityArrow
variable (i : I) (Q : (F.obj (.mk (D.obj i)))ᵒᵖ ⥤ A)
variable [HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ Q)]

private def identityArrowWeightCorepresentableBy (i : I) :
    (F.stageArrowWeight D U (.mk (𝟙 i))).CorepresentableBy (U i) :=
  Functor.corepresentableByEquiv.symm
    (Functor.isoWhiskerRight (F.stageFunctorId D i).symm (coyoneda.obj (op (U i))))

/-- The weighted colimit at an identity arrow is evaluation at the chosen
object of its stage. -/
def identityArrowWeightColimitIso :
    colimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ Q) ≅
      Q.obj (op (U i)) := by
  let h := Elements.isInitialOfCorepresentableBy (F.identityArrowWeightCorepresentableBy D U i)
  exact (colimit.isColimit _).coconePointUniqueUpToIso
    (colimitOfDiagramTerminal h.op _)

/-- On a colimit leg the identity-arrow comparison evaluates the morphism
classified by the given element of the Hom weight. -/
@[reassoc (attr := simp)]
theorem ι_identityArrowWeightColimitIso_hom
    (x : (F.stageArrowWeight D U (.mk (𝟙 i))).Elementsᵒᵖ) :
    colimit.ι ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙
        Q) x ≫
      (F.identityArrowWeightColimitIso D U i Q).hom =
      Q.map (x.unop.val ≫ (F.stageFunctorId D i).hom.app x.unop.obj).op := by
  unfold identityArrowWeightColimitIso
  rw [colimit.comp_coconePointUniqueUpToIso_hom]
  -- Mathlib has no computation lemma for the maps out of
  -- `Elements.isInitialOfCorepresentableBy`: its map to `x` is by definition
  -- `h.homEquiv.symm x.unop.val`, and for the corepresentation through the unit comparison
  -- this inverse equivalence postcomposes with the unit comparison at `x.unop.obj`.
  rfl

/-- The identity-arrow colimit has the chosen object as its distinguished
generator, given by the inverse unit comparison. -/
def identityArrowWeightElement (i : I) :
    (F.stageArrowWeight D U (.mk (𝟙 i))).Elementsᵒᵖ :=
  op ((F.stageArrowWeight D U (.mk (𝟙 i))).elementsMk (U i)
    ((F.stageFunctorId D i).inv.app (U i)))

/-- The distinguished identity-arrow generator is indexed by the chosen stage object. -/
@[simp]
theorem identityArrowWeightElement_unop_obj (i : I) :
    (F.identityArrowWeightElement D U i).unop.obj = U i := by
  unfold identityArrowWeightElement
  rfl

/-- The distinguished generator is represented by the chosen object and inverse unit. -/
theorem identityArrowWeightElement_def (i : I) :
    F.identityArrowWeightElement D U i =
      op ((F.stageArrowWeight D U (.mk (𝟙 i))).elementsMk (U i)
        ((F.stageFunctorId D i).inv.app (U i))) := by
  unfold identityArrowWeightElement
  rfl

omit [HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ Q)] in
/-- The coefficient object at the distinguished generator is stage evaluation. -/
theorem identityArrowWeightElement_diagram_obj :
    (((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ Q).obj
        (F.identityArrowWeightElement D U i)) = Q.obj (op (U i)) := by
  rw [identityArrowWeightElement_def]
  rfl

/-- The inverse evaluation comparison is the inclusion of the distinguished generator. -/
@[simp, reassoc]
theorem identityArrowWeightColimitIso_inv :
    (F.identityArrowWeightColimitIso D U i Q).inv =
      eqToHom (F.identityArrowWeightElement_diagram_obj D U i Q).symm ≫
        colimit.ι ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ Q)
          (F.identityArrowWeightElement D U i) := by
  apply (cancel_mono (F.identityArrowWeightColimitIso D U i Q).hom).mp
  rw [Iso.inv_hom_id, Category.assoc, F.ι_identityArrowWeightColimitIso_hom]
  -- Evaluating the inverse unit and then the unit gives the identity on the chosen object.
  have h : eqToHom (F.identityArrowWeightElement_diagram_obj D U i Q).symm = 𝟙 _ := by
    exact eqToHom_refl (Q.obj (op (U i))) _
  -- `erw`: the identity in `h` is on `Q.obj (op (U i))`, while the goal composes it with a map
  -- out of the diagram object at the distinguished generator; these objects agree only after
  -- unfolding `identityArrowWeightElement`.
  erw [h, Category.id_comp]
  -- Rewriting with `identityArrowWeightElement_def` fails with a motive error, because the
  -- generator's object occurs in the type of the evaluated map; unfolding exposes its value as
  -- the inverse unit comparison at the chosen object.
  unfold identityArrowWeightElement
  change 𝟙 _ = Q.map (((F.stageFunctorId D i).inv.app (U i)) ≫
    (F.stageFunctorId D i).hom.app (U i)).op
  rw [Iso.inv_hom_id_app, op_id]
  exact (Q.map_id _).symm

end IdentityArrow

/-- Restriction of the arrow diagram to identity arrows recovers the ordinary
diagram of sections. -/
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
    letI (i : I) : HasColimit
        ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ P i) :=
      inferInstanceAs (HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙
        P (Arrow.mk (𝟙 i)).left))
    refine Functor.isoWhiskerRight (TauCeti.identityArrow.isoCopyObj K e) H ≪≫
      NatIso.ofComponents (fun i ↦ F.identityArrowWeightColimitIso D U i (P i)) ?_
    intro i j f
    let g : Arrow.mk (𝟙 i) ⟶ Arrow.mk (𝟙 j) := Arrow.homMk f f (by simp)
    -- The copied identity-arrow functor has the chosen identity arrows as objects.
    change H.map _ ≫ (F.identityArrowWeightColimitIso D U j (P j)).hom =
      (F.identityArrowWeightColimitIso D U i (P i)).hom ≫ _
    have hf : (TauCeti.identityArrow.copyObj K e).map f = g :=
      TauCeti.identityArrow_map_transported f
    rw [hf]
    -- Evaluate the weighted diagram and the section diagram on the transported square.
    change Elements.mapWeightedColimit (F.stageFunctor D f)
        (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) g) (p f) ≫
        (F.identityArrowWeightColimitIso D U j (P j)).hom =
      (F.identityArrowWeightColimitIso D U i (P i)).hom ≫
        (p f).app (op (U i)) ≫ (P j).map (μ f).op
    apply colimit.hom_ext
    intro x
    rw [Elements.ι_mapWeightedColimit_assoc]
    simp only [F.ι_identityArrowWeightColimitIso_hom D U j (P j),
      F.ι_identityArrowWeightColimitIso_hom_assoc D U i (P i)]
    let s := x.unop.val ≫ (F.stageFunctorId D i).hom.app x.unop.obj
    have h := (p f).naturality s.op
    -- The presheaf pulled back along a transition acts by the opposite of that transition map.
    change (P i).map s.op ≫ (p f).app (op (U i)) =
      (p f).app (op x.unop.obj) ≫ (P j).map ((F.stageFunctor D f).map s).op at h
    rw [reassoc_of% h]
    apply congrArg ((p f).app (op x.unop.obj) ≫ ·)
    rw [← Functor.map_comp, ← op_comp]
    apply congrArg (fun t : U j ⟶ (F.stageFunctor D f).obj x.unop.obj ↦ (P j).map t.op)
    -- The elements map transports the Hom element by the square comparison.
    change (μ f ≫ (F.stageFunctor D f).map x.unop.val ≫
        (F.stageArrowSquareIso D g).hom.app x.unop.obj) ≫
      (F.stageFunctorId D j).hom.app ((F.stageFunctor D f).obj x.unop.obj) =
      μ f ≫ (F.stageFunctor D f).map s
    have hSquare := F.stageArrowSquareIso_diagonal D f x.unop.obj
    -- The diagonal square is the arrow with both components equal to the transition.
    change (F.stageArrowSquareIso D g).hom.app x.unop.obj ≫
      (F.stageFunctorId D j).hom.app ((F.stageFunctor D f).obj x.unop.obj) =
      (F.stageFunctor D f).map ((F.stageFunctorId D i).hom.app x.unop.obj) at hSquare
    simp only [Category.assoc, s, Functor.map_comp, hSquare]


section DiagramFormulas

variable (pId : ∀ i, p (𝟙 i) = whiskerRight (NatTrans.op (F.stageFunctorId D i).hom) (P i))
variable (pComp : ∀ ⦃i j k : I⦄ (f : i ⟶ j) (g : j ⟶ k),
  p (f ≫ g) = (p f ≫ whiskerLeft (F.stageFunctor D f).op (p g)) ≫
    whiskerRight (NatTrans.op (F.stageFunctorComp D f g).hom) (P k))

local notation "S" => stageSectionDiagram F D U (fun {_ _} f ↦ μ f) μId μComp P
  (fun {_ _} f ↦ p f) pId (fun {_ _ _} f g ↦ pComp f g)
local notation "W" => stageArrowWeightedDiagram F D U (fun {_ _} f ↦ μ f) μId μComp P
  (fun {_ _} f ↦ p f) pId (fun {_ _ _} f g ↦ pComp f g)
local notation "dIso" => stageArrowWeightedDiagramDiagonalIso F D U (fun {_ _} f ↦ μ f)
  μId μComp P (fun {_ _} f ↦ p f) pId (fun {_ _ _} f g ↦ pComp f g)

omit [∀ a : Arrow I, HasColimit ((Elements.π (F.stageArrowWeight D U a)).op ⋙ P a.left)] in
/-- The section diagram evaluates the presheaf at the chosen object of each stage. -/
theorem stageSectionDiagram_obj (i : I) :
    (S).obj i = (P i).obj (op (U i)) := by
  unfold stageSectionDiagram
  rfl

omit [∀ a : Arrow I, HasColimit ((Elements.π (F.stageArrowWeight D U a)).op ⋙ P a.left)] in
/-- The section diagram maps a transition using the presheaf comparison and restriction. -/
theorem stageSectionDiagram_map {i j : I} (f : i ⟶ j) :
    (S).map f =
      eqToHom (F.stageSectionDiagram_obj D U (fun {_ _} h ↦ μ h) μId μComp P
        (fun {_ _} h ↦ p h) pId (fun {_ _ _} a b ↦ pComp a b) i) ≫
      (p f).app (op (U i)) ≫ (P j).map (μ f).op ≫
      eqToHom (F.stageSectionDiagram_obj D U (fun {_ _} h ↦ μ h) μId μComp P
        (fun {_ _} h ↦ p h) pId (fun {_ _ _} a b ↦ pComp a b) j).symm := by
  unfold stageSectionDiagram
  -- `erw`: both transports come from `stageSectionDiagram_obj`, whose two sides agree only after
  -- reducing the `obj` projection of the unfolded functor, so `eqToHom_refl` does not match
  -- syntactically (`dsimp` would leave the proofs ill-typed at implicit transparency).
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Each arrow gives the weighted colimit in its source stage. -/
theorem stageArrowWeightedDiagram_obj (a : Arrow I) :
    (W).obj a = colimit ((Elements.π (F.stageArrowWeight D U a)).op ⋙ P a.left) := by
  unfold stageArrowWeightedDiagram TauCeti.weightedColimitDiagram
  rfl

local notation "wObj" => stageArrowWeightedDiagram_obj F D U (fun {_ _} f ↦ μ f) μId μComp P
  (fun {_ _} f ↦ p f) pId (fun {_ _ _} f g ↦ pComp f g)
local notation "sObj" => stageSectionDiagram_obj F D U (fun {_ _} f ↦ μ f) μId μComp P
  (fun {_ _} f ↦ p f) pId (fun {_ _ _} f g ↦ pComp f g)

/-- A square of arrows acts on the diagram by the weighted-colimit map. -/
theorem stageArrowWeightedDiagram_map {a b : Arrow I} (q : a ⟶ b) :
    (W).map q = eqToHom (wObj a) ≫
      Elements.mapWeightedColimit (F.stageFunctor D q.left)
        (F.stageArrowWeightMap D U (fun {_ _} h ↦ μ h) q) (p q.left) ≫
      eqToHom (wObj b).symm := by
  unfold stageArrowWeightedDiagram TauCeti.weightedColimitDiagram
  -- `erw`: both transports come from `stageArrowWeightedDiagram_obj`, whose two sides agree only
  -- after reducing the `obj` projection of the unfolded diagram, so `eqToHom_refl` does not
  -- match syntactically.
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- At each stage the diagonal comparison is the identity-arrow evaluation. -/
theorem stageArrowWeightedDiagramDiagonalIso_hom_app (i : I) :
    letI : HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ P i) :=
      inferInstanceAs (HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙
        P (Arrow.mk (𝟙 i)).left))
    (dIso).hom.app i =
      eqToHom ((congrArg (W).obj (TauCeti.identityArrow_obj i)).trans (wObj (.mk (𝟙 i)))) ≫
        (F.identityArrowWeightColimitIso D U i (P i)).hom ≫ eqToHom (sObj i).symm := by
  dsimp only [stageArrowWeightedDiagramDiagonalIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.isoCopyObj,
    NatIso.ofComponents, eqToIso.hom]
  -- `erw`: the copied identity-arrow functor maps by an `eqToHom` whose target is the
  -- `copyObj` object, which is `Arrow.mk (𝟙 i)` only after unfolding `copyObj`.
  erw [eqToHom_map]
  -- `erw`: the trailing transport `sObj i` is reflexive only after unfolding
  -- `stageSectionDiagram`.
  erw [eqToHom_refl, Category.comp_id]
  -- The two remaining transports have the same source and target up to unfolding the copied
  -- functor and the weighted diagram, so they coincide by proof irrelevance.
  rfl

/-- At each stage the inverse diagonal comparison is the inverse identity-arrow evaluation,
which `identityArrowWeightColimitIso_inv` identifies with the distinguished generator. -/
theorem stageArrowWeightedDiagramDiagonalIso_inv_app (i : I) :
    letI : HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙ P i) :=
      inferInstanceAs (HasColimit ((Elements.π (F.stageArrowWeight D U (.mk (𝟙 i)))).op ⋙
        P (Arrow.mk (𝟙 i)).left))
    (dIso).inv.app i =
      eqToHom (sObj i) ≫ (F.identityArrowWeightColimitIso D U i (P i)).inv ≫
        eqToHom ((congrArg (W).obj (TauCeti.identityArrow_obj i)).trans
          (wObj (.mk (𝟙 i)))).symm := by
  rw [← cancel_epi ((dIso).hom.app i), Iso.hom_inv_id_app,
    stageArrowWeightedDiagramDiagonalIso_hom_app]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc, eqToHom_trans]

end DiagramFormulas

end WeightedDiagram

end CategoryTheory.Pseudofunctor
