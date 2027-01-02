/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Lifting.Basic

import TauCeti.CategoryTheory.CommSq
import TauCeti.Order.Interval.Set.Basic
import Mathlib.CategoryTheory.PEmpty
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
import Mathlib.Order.Interval.Set.SuccPred

/-!
# Lifting against a map of diagrams on a well-order

Let `J` be a well-order, and let `φ` and `π` be maps of diagrams on `J`. If for every `j` the
relative latching map of `φ` at `j` has the left lifting property against the component of `π` at
`j`, then `φ` has the left lifting property against `π`
(`CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_of_relativeLatchingMap`).

Partial lifts on the closed initial intervals of `J` form a presheaf. At a successor, one relative
latching map is lifted. At a limit, compatible partial lifts are glued pointwise before one further
relative latching map is lifted. A compatible family of lifts on all closed intervals is glued to a
lift on the whole order in the same way.

The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

namespace LiftOn

variable {S T X Y : J ⥤ C} {φ : S ⟶ T} {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y}
  {sq : a ≫ π = φ ≫ b} {j : J}

/-- The empty partial lift. -/
private def empty [OrderBot J] :
    (commSq_subsetMap φ π a b sq (Set.Iio (⊥ : J))).LiftStruct where
  l := (Functor.isEmptyExt _ _).hom
  fac_left := by
    ext a
    exact isEmptyElim a
  fac_right := by
    ext a
    exact isEmptyElim a

end LiftOn

/-- The presheaf of partial lifts on closed initial intervals. -/
@[implicit_reducible]
private def liftPresheaf {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)
    (sq : a ≫ π = φ ≫ b) : Jᵒᵖ ⥤ Type (max v w) where
  obj j := (commSq_subsetMap φ π a b sq (Set.Iic j.unop)).LiftStruct
  map := by
    intro i j f
    apply TypeCat.ofHom
    intro d
    exact d.map ((Functor.whiskeringLeft (Set.Iic j.unop) (Set.Iic i.unop) C).obj
      (Set.initialSegIicIicOfLE (leOfHom f.unop)).monotone.functor)
  map_id j := by
    ext d
    cat_disch
  map_comp f g := by
    ext d
    cat_disch

namespace LiftOn

variable {S T X Y : J ⥤ C} {φ : S ⟶ T} {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y}
  {sq : a ≫ π = φ ≫ b}

/-- The natural transformation obtained by gluing lifts along a monotone indexing functor. -/
private def glueL {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ liftPresheaf φ π a b sq).sections) : F ⋙ T ⟶ F ⋙ X where
  app k := (x.val (Opposite.op k)).l.app ⟨F.obj k, le_rfl⟩
  naturality {k₁ k₂} f := by
    have hx := x.property (homOfLE (leOfHom f)).op
    have hc := congr_app (congrArg CommSq.LiftStruct.l hx) ⟨F.obj k₁, le_rfl⟩
    rw [comp_map_eq_subsetDiagram_map, ← hc]
    exact (x.val (Opposite.op k₂)).l.naturality
      (homOfLE (leOfHom (F.map f)) :
        (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩)

/-- Glue a compatible section of partial lifts along a monotone indexing functor. -/
private def glue {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ liftPresheaf φ π a b sq).sections) :
    (((Functor.whiskeringLeft K J C).obj F).map_commSq (CommSq.mk sq)).LiftStruct where
  l := glueL F x
  fac_left := by
    apply NatTrans.ext
    funext k
    exact congr_app (x.val (Opposite.op k)).fac_left ⟨F.obj k, le_rfl⟩
  fac_right := by
    apply NatTrans.ext
    funext k
    exact congr_app (x.val (Opposite.op k)).fac_right ⟨F.obj k, le_rfl⟩

@[simp]
private lemma glue_l_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ liftPresheaf φ π a b sq).sections) (k : K) :
    (glue F x).l.app k = (x.val (Opposite.op k)).l.app ⟨F.obj k, le_rfl⟩ := rfl

/-- Restricting an extension to an earlier closed interval agrees with strict restriction. -/
private lemma restrict_extend {j : J}
    (d : (commSq_subsetMap φ π a b sq (Set.Iio j)).LiftStruct)
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] [HasPushouts C]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j))
    {i : J} (h : i < j) :
    (extend (sq := sq) d hlift).map ((Functor.whiskeringLeft (Set.Iic i) (Set.Iic j) C).obj
      (Set.initialSegIicIicOfLE h.le).monotone.functor) =
    d.map ((Functor.whiskeringLeft (Set.Iic i) (Set.Iio j) C).obj
      (Set.iicToIio h).monotone.functor) := by
  apply CommSq.LiftStruct.ext
  apply NatTrans.ext
  funext ⟨k, hk⟩
  -- Compute the two restrictions of the diagonal transformation.
  change (extend (sq := sq) d hlift).l.app ⟨k, hk.trans h.le⟩ =
    d.l.app (Set.iicToIio h ⟨k, hk⟩)
  rw [extend_l_app_of_lt (sq := sq) d hlift k (lt_of_le_of_lt hk h)]
  -- The strict interval inclusion has the same underlying index.
  rfl

/-- Restricting glued lifts to a closed interval recovers the corresponding section. -/
private lemma restrict_glue {j : J}
    (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
      liftPresheaf φ π a b sq).sections) {i : J} (hi : i < j) :
    (glue (Set.Iio j).subtypeVal_monotone.functor x).map
      ((Functor.whiskeringLeft (Set.Iic i) (Set.Iio j) C).obj (Set.iicToIio hi).monotone.functor) =
      x.val (Opposite.op ⟨i, hi⟩) := by
  apply CommSq.LiftStruct.ext
  apply NatTrans.ext
  funext ⟨k, hk⟩
  have hki : k ≤ i := hk
  have hx := x.property (homOfLE hki :
    (⟨k, lt_of_le_of_lt hk hi⟩ : Set.Iio j) ⟶ ⟨i, hi⟩).op
  have hc := congr_app (congrArg CommSq.LiftStruct.l hx) ⟨k, le_rfl⟩
  -- `liftPresheaf` restricts partial lifts, so the left side of `hc` is a component of the `i`-th.
  exact hc.symm

variable [∀ j : J, HasColimitsOfShape (latchingIndex (⊤ : MorphismProperty J) j).FullSubcategory C]
  [HasPushouts C]
  (h : ∀ j : J, HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j))

include h

/-- The partial lift at the least stage. -/
private noncomputable def botLift [OrderBot J] :
    (commSq_subsetMap φ π a b sq (Set.Iic (⊥ : J))).LiftStruct :=
  extend (sq := sq) (empty (sq := sq)) (h _)

/-- Successor and limit data for constructing a lift by transfinite recursion. -/
private noncomputable def inductionData [SuccOrder J] :
    (liftPresheaf φ π a b sq).WellOrderInductionData where
  succ j hj d := by
    let d' := d.map ((Functor.whiskeringLeft (Set.Iio (Order.succ j)) (Set.Iic j) C).obj
      (Set.orderIsoOfEq _ _ (Set.Iio_succ_eq_Iic_of_not_isMax hj)).equivalence.functor)
    exact extend (sq := sq) d' (h _)
  map_succ j hj d := by
    let d' := d.map ((Functor.whiskeringLeft (Set.Iio (Order.succ j)) (Set.Iic j) C).obj
      (Set.orderIsoOfEq _ _ (Set.Iio_succ_eq_Iic_of_not_isMax hj)).equivalence.functor)
    -- Unfold the successor value and the presheaf's restriction map.
    change (extend (sq := sq) d' (h (Order.succ j))).map
      ((Functor.whiskeringLeft (Set.Iic j) (Set.Iic (Order.succ j)) C).obj
        (Set.initialSegIicIicOfLE (Order.le_succ j)).monotone.functor) = d
    rw [restrict_extend d' _ (Order.lt_succ_of_not_isMax hj)]
    apply CommSq.LiftStruct.ext
    apply NatTrans.ext
    funext k
    simp only [d', CommSq.LiftStruct.map]
    congr 1
  lift j _hj x :=
    extend (sq := sq) (glue (Set.Iio j).subtypeVal_monotone.functor x)
      (h j)
  map_lift j _hj x i hi := by
    -- Unfold the limit value and the presheaf's restriction map.
    change (extend (sq := sq) (glue (Set.Iio j).subtypeVal_monotone.functor x)
      (h j)).map
        ((Functor.whiskeringLeft (Set.Iic i) (Set.Iic j) C).obj
          (Set.initialSegIicIicOfLE hi.le).monotone.functor) =
      x.val (Opposite.op ⟨i, hi⟩)
    rw [restrict_extend, restrict_glue]

/-- The case of a nonempty well-order in `hasLiftingProperty_of_relativeLatchingMap`. -/
private lemma hasLiftingProperty_of_relativeLatchingMap_of_orderBot [OrderBot J] [SuccOrder J]
    [WellFoundedLT J] : HasLiftingProperty φ π := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let d := inductionData (a := a) (b := b) (sq := sq.w) h
  obtain ⟨x, _⟩ := d.surjective
    (botLift (a := a) (b := b) (sq := sq.w) h)
  exact CommSq.HasLift.mk' (glue (sq := sq.w) (𝟭 J) x)

/-- Let `J` be a well-order, possibly empty, and let `φ` and `π` be morphisms of diagrams `J ⥤ C`.
If for every `j` the relative latching map of `φ` at `j` has the left lifting property against the
component of `π` at `j`, then `φ` has the left lifting property against `π`. -/
lemma hasLiftingProperty_of_relativeLatchingMap [WellFoundedLT J] : HasLiftingProperty φ π := by
  cases isEmpty_or_nonempty J with
  | inl hJ =>
      refine ⟨fun {a b} _ ↦ ?_⟩
      exact CommSq.HasLift.mk'
        { l := (Functor.isEmptyExt _ _).hom
          fac_left := by
            ext j
            exact (hJ.false j).elim
          fac_right := by
            ext j
            exact (hJ.false j).elim }
  | inr _ =>
      let _ : OrderBot J := WellFoundedLT.toOrderBot J
      let _ : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J
      exact hasLiftingProperty_of_relativeLatchingMap_of_orderBot h

end LiftOn

end CategoryTheory.MorphismProperty.WellOrder
