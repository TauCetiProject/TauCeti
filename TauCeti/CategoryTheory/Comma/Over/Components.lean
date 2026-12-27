/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Yoneda

/-!
# Components of the comma category of a slice projection

For a presentation `F : A ⥤ Over X` of a slice by an equivalent category, consider the
pointwise left Kan extension along the opposite of its projection to the base. At `Y`,
the indexing category has one component for every arrow `Y ⟶ X`, with a terminal object
in each component. Thus the projection to the discrete category of arrows is a left adjoint.
The unit and counit of this adjunction give the pointwise colimit of the constant point,
so that the left Kan extension is the presheaf represented by `X`.
-/

public section

universe v u v' u'

namespace CategoryTheory.Over

open Opposite Limits

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]
  {X : C} (F : A ⥤ Over X) (Y : C)

/-- Compose an arrow to the underlying object of a slice object with its structure map. -/
@[expose, simps! obj_as]
def costructuredArrowToDiscrete :
    CostructuredArrow (F ⋙ forget X).op (op Y) ⥤ Discrete (Y ⟶ X) where
  obj a := .mk (a.hom.unop ≫ (F.obj a.left.unop).hom)
  map {a b} g := eqToHom (by
    apply Discrete.ext
    dsimp
    have h := congrArg Quiver.Hom.unop (CostructuredArrow.w g)
    simp only [unop_comp, Functor.op_map, Quiver.Hom.unop_op, Functor.comp_map,
      forget_map] at h
    rw [← h, Category.assoc, Over.w])

/-- A lift of `f` whose underlying arrow is invertible is terminal in its component. -/
private lemma hasTerminal_costructuredArrowToDiscrete [F.Full] [F.Faithful] (f : Y ⟶ X)
    (a : A) (e : Over.mk f ≅ F.obj a) :
    HasTerminal (CostructuredArrow (costructuredArrowToDiscrete F Y) (.mk f)) := by
  let b : CostructuredArrow (F ⋙ forget X).op (op Y) :=
    CostructuredArrow.mk (Y := op a) e.hom.left.op
  let t : CostructuredArrow (costructuredArrowToDiscrete F Y) (.mk f) :=
    CostructuredArrow.mk (Y := b) (eqToHom (Discrete.ext (Over.w e.hom)))
  have (z : CostructuredArrow (costructuredArrowToDiscrete F Y) (.mk f)) : Nonempty (z ⟶ t) := by
    let k : Over.mk f ⟶ F.obj z.left.left.unop :=
      Over.homMk z.left.hom.unop (Discrete.eq_of_hom z.hom)
    refine ⟨CostructuredArrow.homMk (CostructuredArrow.homMk
      (F.preimage (e.inv ≫ k)).op ?_) (Subsingleton.elim _ _)⟩
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Functor.op_map, Quiver.Hom.unop_op, Functor.comp_map,
      Functor.map_preimage, forget_map, b]
    exact congrArg Over.Hom.left (e.hom_inv_id_assoc k)
  have (z : CostructuredArrow (costructuredArrowToDiscrete F Y) (.mk f)) :
      Subsingleton (z ⟶ t) := by
    constructor
    intro g h
    apply CostructuredArrow.hom_ext
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply F.map_injective
    apply Over.OverMorphism.ext
    have he : IsIso e.hom.left := (forget X).map_isIso e.hom
    apply (cancel_epi e.hom.left).mp
    have w := (CostructuredArrow.w g.left).trans (CostructuredArrow.w h.left).symm
    -- The target of both lifts has structure arrow `e.hom.left.op`.
    exact congrArg Quiver.Hom.unop w
  exact hasTerminal_of_unique t

/-- The components of the comma category retract onto their terminal objects. -/
instance [F.IsEquivalence] : (costructuredArrowToDiscrete F Y).IsLeftAdjoint := by
  have (f : Discrete (Y ⟶ X)) :
      HasTerminal (CostructuredArrow (costructuredArrowToDiscrete F Y) f) :=
    hasTerminal_costructuredArrowToDiscrete F Y f.as _ (F.objObjPreimageIso (Over.mk f.as)).symm
  exact isLeftAdjoint_of_costructuredArrowTerminals _

/-- The component labels are natural in the source of the arrows. -/
lemma costructuredArrowMap_comp_costructuredArrowToDiscrete {Z : C} (g : Z ⟶ Y) :
    CostructuredArrow.map g.op ⋙ costructuredArrowToDiscrete F Z =
      costructuredArrowToDiscrete F Y ⋙ Discrete.functor (fun f ↦ Discrete.mk (g ≫ f)) := by
  refine Functor.ext (fun a ↦ Discrete.ext ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  -- The change of base on costructured arrows postcomposes with `g.op`.
  change (g ≫ a.hom.unop) ≫ (F.obj a.left.unop).hom = g ≫ a.hom.unop ≫ _
  exact Category.assoc _ _ _

/-- The structure maps give a point of the pullback of the representable presheaf. -/
@[expose, simps! app_hom]
def yonedaUnit :
    (Functor.const Aᵒᵖ).obj (PUnit.{v+1}) ⟶ (F ⋙ forget X).op ⋙ yoneda.obj X where
  app a := TypeCat.ofHom fun _ ↦ (F.obj a.unop).hom
  naturality a b g := by
    ext
    -- The constant and Yoneda actions reduce both sides to the slice triangle for F.map.
    exact (Over.w (F.map g.unop)).symm

/-- A presentation of a slice computes the representable as the pointwise left Kan
extension of the singleton presheaf. The right adjoint selects a terminal lift of each
arrow, and its unit compares any lift with the selected one. -/
noncomputable def isPointwiseLeftKanExtensionYonedaUnit
    [∀ Y : C, (costructuredArrowToDiscrete F Y).IsLeftAdjoint] :
    (Functor.LeftExtension.mk _ (yonedaUnit F)).IsPointwiseLeftKanExtension := by
  intro y
  let P := costructuredArrowToDiscrete F y.unop
  let adj := Adjunction.ofIsLeftAdjoint P
  refine ⟨fun s ↦ TypeCat.ofHom fun f ↦ s.ι.app (P.rightAdjoint.obj (.mk f)) PUnit.unit,
    ?_, ?_⟩
  · intro s a
    ext x
    -- All transition maps of the singleton diagram are identities.
    exact ConcreteCategory.congr_hom (s.w (adj.unit.app a)) x
  · intro s m h
    ext f
    have e := Discrete.eq_of_hom (adj.counit.app (.mk f))
    simp only [Functor.comp_obj, Functor.id_obj] at e
    have w := ConcreteCategory.congr_hom (h (P.rightAdjoint.obj (.mk f))) PUnit.unit
    -- The pointwise cocone sends the unique point to the component label.
    change m (P.obj (P.rightAdjoint.obj (.mk f))).as = _ at w
    rw [e] at w
    exact w

end CategoryTheory.Over
