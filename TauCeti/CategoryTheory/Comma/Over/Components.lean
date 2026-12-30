/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Yoneda

/-!
# Components of the comma category of a slice projection

For a functor `F : A ⥤ Over X` to a slice, consider the pointwise left Kan extension along
the opposite of its projection to the base. At `Y`, the objects of the indexing category are
labelled by arrows `Y ⟶ X`, and the objects with label `f` form the opposite of the category of
arrows from `Over.mk f` to values of `F`. Two conditions on `F` are used.

* If `F` is final, these categories are connected, so the left Kan extension of the constant
  point is the presheaf represented by `X` (`Over.isPointwiseLeftKanExtensionYonedaUnit`).
* If `F` is a right adjoint, they have terminal objects, so the projection
  `Over.costructuredArrowToDiscrete` to the discrete category of arrows is a left adjoint.

Every equivalence presenting the slice satisfies both.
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

/-- For a right adjoint `F`, the unit at `f` is the terminal lift of `f`. -/
private lemma hasTerminal_costructuredArrowToDiscrete [F.IsRightAdjoint] (f : Y ⟶ X) :
    HasTerminal (CostructuredArrow (costructuredArrowToDiscrete F Y) (.mk f)) := by
  let adj := Adjunction.ofIsRightAdjoint F
  let e := adj.unit.app (Over.mk f)
  let b : CostructuredArrow (F ⋙ forget X).op (op Y) :=
    CostructuredArrow.mk (Y := op (F.leftAdjoint.obj (Over.mk f))) e.left.op
  let t : CostructuredArrow (costructuredArrowToDiscrete F Y) (.mk f) :=
    CostructuredArrow.mk (Y := b) (eqToHom (Discrete.ext (Over.w e)))
  have (z : CostructuredArrow (costructuredArrowToDiscrete F Y) (.mk f)) : Nonempty (z ⟶ t) := by
    let k : Over.mk f ⟶ F.obj z.left.left.unop :=
      Over.homMk z.left.hom.unop (Discrete.eq_of_hom z.hom)
    refine ⟨CostructuredArrow.homMk (CostructuredArrow.homMk
      ((adj.homEquiv _ _).symm k).op ?_) (Subsingleton.elim _ _)⟩
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Functor.op_map, Quiver.Hom.unop_op, Functor.comp_map, forget_map, b]
    have hk := (adj.homEquiv _ _).apply_symm_apply k
    rw [adj.homEquiv_unit] at hk
    exact congrArg Over.Hom.left hk
  have (z : CostructuredArrow (costructuredArrowToDiscrete F Y) (.mk f)) :
      Subsingleton (z ⟶ t) := by
    constructor
    intro g h
    apply CostructuredArrow.hom_ext
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit]
    apply Over.OverMorphism.ext
    have w := (CostructuredArrow.w g.left).trans (CostructuredArrow.w h.left).symm
    -- The target of both lifts has structure arrow `e.left.op`.
    exact congrArg Quiver.Hom.unop w
  exact hasTerminal_of_unique t

/-- When `F` is a right adjoint, in particular when it is an equivalence, the components of
the comma category retract onto their terminal objects. -/
instance [F.IsRightAdjoint] : (costructuredArrowToDiscrete F Y).IsLeftAdjoint := by
  have (f : Discrete (Y ⟶ X)) :
      HasTerminal (CostructuredArrow (costructuredArrowToDiscrete F Y) f) :=
    hasTerminal_costructuredArrowToDiscrete F Y f.as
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

/-- A final functor to a slice computes the representable as the pointwise left Kan
extension of the singleton presheaf. Finality says that for every arrow `f : Y ⟶ X` the lifts
of `f` form a connected category, so a cocone takes a single value on all of them. This
applies to every right adjoint, in particular to every equivalence presenting the slice. -/
noncomputable def isPointwiseLeftKanExtensionYonedaUnit [F.Final] :
    (Functor.LeftExtension.mk _ (yonedaUnit F)).IsPointwiseLeftKanExtension := by
  intro y
  -- The lift of `f` given by an arrow from `Over.mk f` to a value of `F`.
  let lift (f : y.unop ⟶ X) (a : StructuredArrow (Over.mk f) F) :
      CostructuredArrow (F ⋙ forget X).op y := CostructuredArrow.mk (Y := op a.right) a.hom.left.op
  have hconst (s : Cocone (CostructuredArrow.proj (F ⋙ forget X).op y ⋙
      (Functor.const Aᵒᵖ).obj (PUnit.{v+1}))) (f : y.unop ⟶ X) :
      ∃ c, ∀ a, s.ι.app (lift f a) PUnit.unit = c :=
    constant_of_preserves_morphisms' _ fun a b g ↦ by
      let k : lift f b ⟶ lift f a := CostructuredArrow.homMk g.right.op
        (Quiver.Hom.unop_inj (congrArg Over.Hom.left (StructuredArrow.w g)))
      -- All transition maps of the singleton diagram are identities.
      exact ConcreteCategory.congr_hom (s.w k) PUnit.unit
  choose c hc using hconst
  refine ⟨fun s ↦ TypeCat.ofHom (c s), ?_, ?_⟩
  · intro s j
    ext x
    -- The component label of `j` is the arrow lifted by `j` itself.
    exact (hc s _ (StructuredArrow.mk (Y := j.left.unop) (Over.homMk j.hom.unop rfl))).symm
  · intro s m h
    ext f
    let a : StructuredArrow (Over.mk f) F := Classical.arbitrary _
    have w := ConcreteCategory.congr_hom (h (lift f a)) PUnit.unit
    -- The pointwise cocone sends the unique point to the component label, which is `f`.
    change m (a.hom.left ≫ (F.obj a.right).hom) = _ at w
    rw [Over.w a.hom] at w
    exact w.trans (hc s f a)

end CategoryTheory.Over
