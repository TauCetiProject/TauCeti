/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Lifting
public import Mathlib.Order.Interval.Set.SuccPred
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Transfinite recursion for relative-latching problems

Partial lifts form a presheaf on a well-order. At a successor, one latching corner
is lifted. At a limit, compatible partial lifts glue pointwise before one further
corner is lifted. `WithTop T` supplies a final stage for an arbitrary nonempty `T`.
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

/-- Restrict a partial lift to a smaller closed initial interval. -/
private def restrictIic (d : LiftOn φ π a b sq (Set.Iic j)) {i : J} (h : i ≤ j) :
    LiftOn φ π a b sq (Set.Iic i) where
  l := Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor d.l
  fac_left := by
    apply NatTrans.ext
    funext k
    -- Unfold `LiftOn.restrictIic` and `subsetMap` in the first lift equation.
    change φ.app k.val ≫ d.l.app ⟨k.val, k.property.trans h⟩ = a.app k.val
    exact congr_app d.fac_left ⟨k.val, k.property.trans h⟩
  fac_right := by
    apply NatTrans.ext
    funext k
    -- Unfold `LiftOn.restrictIic` and `subsetMap` in the second lift equation.
    change d.l.app ⟨k.val, k.property.trans h⟩ ≫ π.app k.val = b.app k.val
    exact congr_app d.fac_right ⟨k.val, k.property.trans h⟩

@[simp]
private lemma restrictIic_l_app (d : LiftOn φ π a b sq (Set.Iic j)) {i : J} (h : i ≤ j)
    (k : Set.Iic i) :
    (d.restrictIic h).l.app k = d.l.app ⟨k.val, k.property.trans h⟩ := rfl

/-- The empty partial lift. -/
private def empty [OrderBot J] : LiftOn φ π a b sq (Set.Iio (⊥ : J)) where
  l :=
    { app := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      naturality := by
        intro ⟨i, hi⟩
        exact (not_lt_bot hi).elim }
  fac_left := by
    dsimp only
    apply NatTrans.ext
    funext ⟨i, hi⟩
    exact (not_lt_bot hi).elim
  fac_right := by
    apply NatTrans.ext
    funext ⟨i, hi⟩
    exact (not_lt_bot hi).elim

end LiftOn

/-- The presheaf of partial lifts on closed initial intervals. -/
@[implicit_reducible]
private def liftPresheaf {S T X Y : J ⥤ C} (φ : S ⟶ T) (π : X ⟶ Y) (a : S ⟶ X) (b : T ⟶ Y)
    (sq : a ≫ π = φ ≫ b) : Jᵒᵖ ⥤ Type (max v w) where
  obj j := LiftOn φ π a b sq (Set.Iic j.unop)
  map := by
    intro i j f
    apply TypeCat.ofHom
    intro d
    exact LiftOn.restrictIic (j := i.unop) (i := j.unop) d (leOfHom f.unop)
  map_id j := by
    ext d
    simp [LiftOn.restrictIic]
    congr 1
  map_comp f g := by
    ext d
    simp [LiftOn.restrictIic]
    congr 1

namespace LiftOn

variable {S T X Y : J ⥤ C} {φ : S ⟶ T} {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y}
  {sq : a ≫ π = φ ≫ b}

/-- The componentwise natural transformation determined by a section of partial lifts. -/
private def sectionLift {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}
    {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y} {sq : a ≫ π = φ ≫ b}
    (x : (liftPresheaf φ π a b sq).sections) : T ⟶ X where
  app j := (x.val (Opposite.op j)).l.app ⟨j, le_rfl⟩
  naturality {j₁ j₂} f := by
    have hx := x.property (homOfLE (leOfHom f)).op
    have hc := congr_app (congrArg LiftOn.l hx) ⟨j₁, le_rfl⟩
    -- Unfold `sectionLift` and its component maps.
    change T.map f ≫ (x.val (Opposite.op j₂)).l.app ⟨j₂, le_rfl⟩ =
      (x.val (Opposite.op j₁)).l.app ⟨j₁, le_rfl⟩ ≫ X.map f
    rw [← hc]
    exact (x.val (Opposite.op j₂)).l.naturality
      (homOfLE (leOfHom f) : (⟨j₁, leOfHom f⟩ : Set.Iic j₂) ⟶ ⟨j₂, le_rfl⟩)

@[simp]
private lemma sectionLift_app {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}
    {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y} {sq : a ≫ π = φ ≫ b}
    (x : (liftPresheaf φ π a b sq).sections) (j : K) :
    (sectionLift x).app j = (x.val (Opposite.op j)).l.app ⟨j, le_rfl⟩ := rfl

private lemma sectionLift_fac_left {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}
    {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y} {sq : a ≫ π = φ ≫ b}
    (x : (liftPresheaf φ π a b sq).sections) : φ ≫ sectionLift x = a := by
  apply NatTrans.ext
  funext j
  exact congr_app (x.val (Opposite.op j)).fac_left ⟨j, le_rfl⟩

private lemma sectionLift_fac_right {K : Type w} [LinearOrder K] {S T X Y : K ⥤ C} {φ : S ⟶ T}
    {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y} {sq : a ≫ π = φ ≫ b}
    (x : (liftPresheaf φ π a b sq).sections) : sectionLift x ≫ π = b := by
  apply NatTrans.ext
  funext j
  exact congr_app (x.val (Opposite.op j)).fac_right ⟨j, le_rfl⟩

/-- Inclusion of a closed interval into the strict interval of a later stage. -/
-- Restriction statements need the object values of this interval inclusion.
@[expose]
def iicToIio {i j : J} (h : i < j) : Set.Iic i →o Set.Iio j where
  toFun k := ⟨k.val, lt_of_le_of_lt k.property h⟩
  monotone' _ _ h := h

/-- Restrict a partial lift on a strict interval to a smaller closed interval. -/
private def restrictIicOfLT (d : LiftOn φ π a b sq (Set.Iio j)) {i : J} (h : i < j) :
    LiftOn φ π a b sq (Set.Iic i) where
  l := Functor.whiskerLeft (iicToIio h).toFunctor d.l
  fac_left := by
    apply NatTrans.ext
    funext k
    -- Unfold `LiftOn.restrictIicOfLT` and `subsetMap` in the first lift equation.
    change φ.app k.val ≫ d.l.app (iicToIio h k) = a.app k.val
    exact congr_app d.fac_left (iicToIio h k)
  fac_right := by
    apply NatTrans.ext
    funext k
    -- Unfold `LiftOn.restrictIicOfLT` and `subsetMap` in the second lift equation.
    change d.l.app (iicToIio h k) ≫ π.app k.val = b.app k.val
    exact congr_app d.fac_right (iicToIio h k)

@[simp]
private lemma restrictIicOfLT_l_app (d : LiftOn φ π a b sq (Set.Iio j)) {i : J} (h : i < j)
    (k : Set.Iic i) :
    (d.restrictIicOfLT h).l.app k = d.l.app (iicToIio h k) := rfl

/-- Restricting an extension to a strict earlier interval recovers the old lift. -/
private lemma restrictIicOfLT_extend {j : J} (d : LiftOn φ π a b sq (Set.Iio j))
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] [HasPushouts C]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j)) {i : J}
    (h : i < j) : (d.extend hlift).restrictIic h.le = d.restrictIicOfLT h := by
  apply LiftOn.ext
  apply NatTrans.ext
  funext ⟨k, hk⟩
  rw [restrictIic_l_app, extend_l_app,
    toLastFixed_app_of_lt _ _ _ _ (lt_of_le_of_lt hk h)]
  rfl

/-- The natural transformation obtained by gluing a compatible family. -/
private def glueL {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    liftPresheaf φ π a b sq).sections) : restriction T j ⟶ restriction X j where
  app i := (x.val (Opposite.op i)).l.app ⟨i.val, le_rfl⟩
  naturality {i₁ i₂} f := by
    have hx := x.property (homOfLE (leOfHom f)).op
    have hc := congr_app (congrArg LiftOn.l hx) ⟨i₁, le_rfl⟩
    -- Unfold `glueL` and its component maps.
    change T.map f ≫ (x.val (Opposite.op i₂)).l.app ⟨i₂, le_rfl⟩ =
      (x.val (Opposite.op i₁)).l.app ⟨i₁, le_rfl⟩ ≫ X.map f
    rw [← hc]
    exact (x.val (Opposite.op i₂)).l.naturality
      (homOfLE (leOfHom f) : (⟨i₁.val, leOfHom f⟩ : Set.Iic i₂.val) ⟶
        ⟨i₂.val, le_rfl⟩)

/-- Glue a compatible family on a strict interval. -/
private def glue {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    liftPresheaf φ π a b sq).sections) : LiftOn φ π a b sq (Set.Iio j) where
  l := glueL x
  fac_left := by
    apply NatTrans.ext
    funext i
    exact congr_app (x.val (Opposite.op i)).fac_left ⟨i.val, le_rfl⟩
  fac_right := by
    apply NatTrans.ext
    funext i
    exact congr_app (x.val (Opposite.op i)).fac_right ⟨i.val, le_rfl⟩

@[simp]
private lemma glue_l_app {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    liftPresheaf φ π a b sq).sections) (i : Set.Iio j) :
    (glue x).l.app i = (x.val (Opposite.op i)).l.app ⟨i.val, le_rfl⟩ := rfl

/-- Restricting glued data to an earlier closed interval recovers its section. -/
private lemma restrictIicOfLT_glue {j : J} (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    liftPresheaf φ π a b sq).sections) {i : J} (hi : i < j) :
    (glue x).restrictIicOfLT hi = x.val (Opposite.op ⟨i, hi⟩) := by
  apply LiftOn.ext
  apply NatTrans.ext
  funext ⟨k, hk⟩
  have hki : k ≤ i := hk
  have hx := x.property (homOfLE hki :
    (⟨k, lt_of_le_of_lt hk hi⟩ : Set.Iio j) ⟶ ⟨i, hi⟩).op
  have hc := congr_app (congrArg LiftOn.l hx) ⟨k, le_rfl⟩
  exact hc.symm

end LiftOn

namespace LiftOn

variable {S T X Y : J ⥤ C} {φ : S ⟶ T} {π : X ⟶ Y} {a : S ⟶ X} {b : T ⟶ Y}
  {sq : a ≫ π = φ ≫ b} {I K : MorphismProperty C}

/-- The order isomorphism between a closed interval and its successor's strict interval. -/
-- Successor reindexing statements need the object values of this interval equivalence.
@[expose]
def iicIioSuccEquiv [SuccOrder J] {j : J} (hj : ¬IsMax j) :
    Set.Iic j ≃o Set.Iio (Order.succ j) where
  toFun k := ⟨k.val, (Order.lt_succ_iff_of_not_isMax hj).2 k.property⟩
  invFun k := ⟨k.val, (Order.lt_succ_iff_of_not_isMax hj).1 k.property⟩
  left_inv k := Subtype.ext rfl
  right_inv k := Subtype.ext rfl
  map_rel_iff' := by
    intro k l
    rfl

/-- Reindex a partial lift to the strict interval of the successor. -/
def reindexSucc [SuccOrder J] {j : J} (hj : ¬IsMax j)
    (d : LiftOn φ π a b sq (Set.Iic j)) : LiftOn φ π a b sq (Set.Iio (Order.succ j)) where
  l := Functor.whiskerLeft (iicIioSuccEquiv hj).symm.equivalence.functor d.l
  fac_left := by
    apply NatTrans.ext
    funext k
    -- Unfold `LiftOn.reindexSucc` and `subsetMap` in the first lift equation.
    change φ.app k.val ≫ d.l.app ((iicIioSuccEquiv hj).symm k) = a.app k.val
    exact congr_app d.fac_left ((iicIioSuccEquiv hj).symm k)
  fac_right := by
    apply NatTrans.ext
    funext k
    -- Unfold `LiftOn.reindexSucc` and `subsetMap` in the second lift equation.
    change d.l.app ((iicIioSuccEquiv hj).symm k) ≫ π.app k.val = b.app k.val
    exact congr_app d.fac_right ((iicIioSuccEquiv hj).symm k)

/-- Base lifting supplies the upstream relative-latching lifting problem at every stage. -/
private lemma hasLiftingProperty_relativeLatchingMap
    [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    (hφ : reedyLeft (⊤ : MorphismProperty J) I φ)
    (hlift : ∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'),
      I i → K p → HasLiftingProperty i p)
    (hπ : K.functorCategory J π) (j : J) :
    HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j) :=
  hlift _ _ ((reedyLeft_iff (⊤ : MorphismProperty J) I φ).1 hφ j) (hπ j)

/-- The base partial lift at the least stage. -/
private noncomputable def initial [OrderBot J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    (hφ : reedyLeft (⊤ : MorphismProperty J) I φ)
    (hlift : ∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'),
      I i → K p → HasLiftingProperty i p)
    (hπ : K.functorCategory J π) : LiftOn φ π a b sq (Set.Iic (⊥ : J)) :=
  empty.extend (hasLiftingProperty_relativeLatchingMap hφ hlift hπ _)

/-- Successor and limit data for constructing a lift by transfinite recursion. -/
private noncomputable def inductionData [SuccOrder J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    (hφ : reedyLeft (⊤ : MorphismProperty J) I φ)
    (hlift : ∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'),
      I i → K p → HasLiftingProperty i p)
    (hπ : K.functorCategory J π) :
    (liftPresheaf φ π a b sq).WellOrderInductionData where
  succ j hj d := by
    let d' := reindexSucc hj d
    exact d'.extend (hasLiftingProperty_relativeLatchingMap hφ hlift hπ _)
  map_succ j hj d := by
    let d' := reindexSucc hj d
    -- Unfold `closedSection`, `LiftOn.extend`, and `restrictIic`.
    change (d'.extend (hasLiftingProperty_relativeLatchingMap hφ hlift hπ
      (Order.succ j))).restrictIic (Order.le_succ j) = d
    rw [restrictIicOfLT_extend d' _ (Order.lt_succ_of_not_isMax hj)]
    apply LiftOn.ext
    apply NatTrans.ext
    funext k
    simp only [d', LiftOn.restrictIicOfLT, iicToIio, reindexSucc]
    congr 1
  lift j _hj x :=
    (glue x).extend (hasLiftingProperty_relativeLatchingMap hφ hlift hπ j)
  map_lift j _hj x i hi := by
    -- Unfold `LiftOn.glue`, `extend`, and `restrictIic`.
    change ((glue x).extend (hasLiftingProperty_relativeLatchingMap hφ hlift hπ
      j)).restrictIic hi.le = x.val (Opposite.op ⟨i, hi⟩)
    rw [restrictIicOfLT_extend, restrictIicOfLT_glue]

/-- A relative-latching map on a nonempty well order has the left lifting property against
every levelwise map. -/
private lemma hasLiftingProperty_of_reedyLeft_nonempty [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    (hφ : reedyLeft (⊤ : MorphismProperty J) I φ)
    (hlift : ∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'),
      I i → K p → HasLiftingProperty i p)
    (hπ : K.functorCategory J π) : HasLiftingProperty φ π := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let d := inductionData (a := a) (b := b) (sq := sq.w) hφ hlift hπ
  obtain ⟨x, _⟩ := d.surjective
    (initial (a := a) (b := b) (sq := sq.w) hφ hlift hπ)
  exact CommSq.HasLift.mk'
    { l := sectionLift x
      fac_left := sectionLift_fac_left x
      fac_right := sectionLift_fac_right x }

/-- A relative-latching map has the left lifting property against every levelwise map.
The well order may be empty. -/
lemma hasLiftingProperty_of_reedyLeft [WellFoundedLT J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    (hφ : reedyLeft (⊤ : MorphismProperty J) I φ)
    (hlift : ∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'),
      I i → K p → HasLiftingProperty i p)
    (hπ : K.functorCategory J π) : HasLiftingProperty φ π := by
  cases isEmpty_or_nonempty J with
  | inl hJ =>
      refine ⟨fun {a b} _ ↦ ?_⟩
      exact CommSq.HasLift.mk'
        { l :=
            { app := fun j ↦ (hJ.false j).elim
              naturality := by intro j; exact (hJ.false j).elim }
          fac_left := by
            apply NatTrans.ext
            funext j
            exact (hJ.false j).elim
          fac_right := by
            apply NatTrans.ext
            funext j
            exact (hJ.false j).elim }
  | inr hJ =>
      let _ : Nonempty J := hJ
      let _ : OrderBot J := WellFoundedLT.toOrderBot J
      let _ : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J
      exact hasLiftingProperty_of_reedyLeft_nonempty hφ hlift hπ

end LiftOn

end CategoryTheory.MorphismProperty.WellOrder

namespace CategoryTheory.MorphismProperty.WellOrder

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

namespace FactorizationOn

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {j : J}

/-- Restrict a factorization to a smaller closed initial interval. -/
-- Restriction statements in the recursive construction need these component values.
@[expose]
def restrictIic (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j) :
    FactorizationOn φ (Set.Iic i) where
  Z := (Set.initialSegIicIicOfLE h).monotone.functor ⋙ d.Z
  i := Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor d.i
  p := Functor.whiskerLeft (Set.initialSegIicIicOfLE h).monotone.functor d.p
  fac := by
    apply NatTrans.ext
    funext k
    -- Unfold `FactorizationOn.restrictIic` and `subsetMap`.
    change d.i.app ⟨k.val, k.property.trans h⟩ ≫ d.p.app ⟨k.val, k.property.trans h⟩ =
      φ.app k.val
    exact fac_app d ⟨k.val, k.property.trans h⟩

@[simp]
private lemma restrictIic_Z_obj (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j)
    (k : Set.Iic i) : (d.restrictIic h).Z.obj k = d.Z.obj ⟨k.val, k.property.trans h⟩ := rfl

@[simp]
private lemma restrictIic_i_app (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j)
    (k : Set.Iic i) :
    (d.restrictIic h).i.app k = d.i.app ⟨k.val, k.property.trans h⟩ := rfl

@[simp]
private lemma restrictIic_p_app (d : FactorizationOn φ (Set.Iic j)) {i : J} (h : i ≤ j)
    (k : Set.Iic i) :
    (d.restrictIic h).p.app k = d.p.app ⟨k.val, k.property.trans h⟩ := rfl

end FactorizationOn

/-- The presheaf of factorizations on closed initial intervals. -/
-- Section statements need the objects of this presheaf to compute to interval factorizations.
@[expose, implicit_reducible]
def factorizationPresheaf {X Y : J ⥤ C} (φ : X ⟶ Y) : Jᵒᵖ ⥤ Type (max (max u v) w) where
  obj j := FactorizationOn φ (Set.Iic j.unop)
  map := by
    intro i j f
    apply TypeCat.ofHom
    intro d
    exact FactorizationOn.restrictIic (j := i.unop) (i := j.unop) d (leOfHom f.unop)
  map_id j := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext d
    -- Unfold the identity map of `factorizationPresheaf` as `restrictIic`.
    change FactorizationOn.restrictIic (j := j.unop) (i := j.unop) d
      (leOfHom (𝟙 j.unop)) = d
    apply FactorizationOn.ext <;> cat_disch
  map_comp {i j k} f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext d
    -- Unfold the composite map of `factorizationPresheaf` as `restrictIic`.
    change FactorizationOn.restrictIic (j := i.unop) (i := k.unop) d
        (leOfHom (f ≫ g).unop) =
      FactorizationOn.restrictIic (j := j.unop) (i := k.unop)
        (FactorizationOn.restrictIic (j := i.unop) (i := j.unop) d
          (leOfHom f.unop)) (leOfHom g.unop)
    apply FactorizationOn.ext <;> cat_disch

end CategoryTheory.MorphismProperty.WellOrder

namespace CategoryTheory.MorphismProperty.WellOrder.FactorizationOn

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {j : J}

/-- A section component, with its intended factorization type. -/
abbrev stage (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) (i : Set.Iio j) : FactorizationOn φ (Set.Iic i.val) :=
  x.val (Opposite.op i)

/-- Congruence of the intermediate diagram at a component map. -/
lemma congr_Z_map {s : Set J} {d d' : FactorizationOn φ s} (h : d = d') {a b : s}
    (f : a ⟶ b) :
    d.Z.map f = eqToHom (by rw [h]) ≫ d'.Z.map f ≫ eqToHom (by rw [h]) := by
  cases h
  simp

/-- Congruence of the first factorization map at a component. -/
lemma congr_i_app {s : Set J} {d d' : FactorizationOn φ s} (h : d = d') (a : s) :
    d.i.app a = d'.i.app a ≫ eqToHom (by rw [h]) := by
  cases h
  simp

/-- Congruence of the second factorization map at a component. -/
lemma congr_p_app {s : Set J} {d d' : FactorizationOn φ s} (h : d = d') (a : s) :
    d.p.app a = eqToHom (by rw [h]) ≫ d'.p.app a := by
  cases h
  simp

/-- Equality of intermediate objects coming from compatibility of a section. -/
lemma compareObj (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :
    (stage x i₁).Z.obj ⟨i₁.val, le_rfl⟩ =
      (stage x i₂).Z.obj ⟨i₁.val, h⟩ := by
  have hx := x.property (homOfLE h).op
  exact (Functor.congr_obj (congrArg FactorizationOn.Z hx) ⟨i₁.val, le_rfl⟩).symm

/-- Compatibility of a map to the current top at two stages. -/
private lemma stage_Z_map_to_top (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) {i₁ i₂ i₃ : Set.Iio j}
    (h₁₂ : i₁ ≤ i₂) (h₂₃ : i₂ ≤ i₃) :
    (stage x i₂).Z.map (homOfLE h₁₂ :
      (⟨i₁.val, h₁₂⟩ : Set.Iic i₂.val) ⟶ ⟨i₂.val, le_rfl⟩) =
    eqToHom (compareObj x h₁₂).symm ≫ eqToHom (compareObj x (h₁₂.trans h₂₃)) ≫
      (stage x i₃).Z.map (homOfLE h₁₂ :
        (⟨i₁.val, h₁₂.trans h₂₃⟩ : Set.Iic i₃.val) ⟶ ⟨i₂.val, h₂₃⟩) ≫
      eqToHom (compareObj x h₂₃).symm := by
  have hx := x.property (homOfLE h₂₃).op
  convert congr_Z_map hx.symm (homOfLE h₁₂ :
    (⟨i₁.val, h₁₂⟩ : Set.Iic i₂.val) ⟶ ⟨i₂.val, le_rfl⟩) using 1; cat_disch

/-- Compatibility of the first map at two stages. -/
private lemma stage_i_app (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :
    (stage x i₁).i.app ⟨i₁.val, le_rfl⟩ =
      (stage x i₂).i.app ⟨i₁.val, h⟩ ≫ eqToHom (compareObj x h).symm := by
  have hx := x.property (homOfLE h).op
  have hc := congr_i_app hx ⟨i₁.val, le_rfl⟩
  apply (Iso.eq_comp_inv (eqToIso (compareObj x h))).2
  -- Unfold `stage` and the object equality in `compareObj`.
  change (stage x i₁).i.app ⟨i₁.val, le_rfl⟩ ≫ eqToHom (compareObj x h) =
    (stage x i₂).i.app ⟨i₁.val, h⟩
  exact hc.symm

/-- Compatibility of the second map at two stages. -/
private lemma stage_p_app (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) {i₁ i₂ : Set.Iio j} (h : i₁ ≤ i₂) :
    (stage x i₁).p.app ⟨i₁.val, le_rfl⟩ =
      eqToHom (compareObj x h) ≫ (stage x i₂).p.app ⟨i₁.val, h⟩ := by
  have hx := x.property (homOfLE h).op
  have hc := congr_p_app hx ⟨i₁.val, le_rfl⟩
  apply (Iso.eq_inv_comp (eqToIso (compareObj x h)).symm).2
  -- Unfold `stage` and the object equality in `compareObj`.
  change eqToHom (compareObj x h).symm ≫ (stage x i₁).p.app ⟨i₁.val, le_rfl⟩ =
    (stage x i₂).p.app ⟨i₁.val, h⟩
  exact hc.symm

/-- Glue intermediate diagrams on a strict interval. -/
-- Assembly statements about glued factorizations reduce through these components.
@[expose]
noncomputable def glueZ (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) : Set.Iio j ⥤ C where
  obj i := (stage x i).Z.obj ⟨i.val, le_rfl⟩
  map {i₁ i₂} f := eqToHom (compareObj x (leOfHom f)) ≫
    (stage x i₂).Z.map (homOfLE (leOfHom f) :
      (⟨i₁.val, leOfHom f⟩ : Set.Iic i₂.val) ⟶ ⟨i₂.val, le_rfl⟩)
  map_id i := by
    dsimp
    simp
  map_comp {i₁ i₂ i₃} f g := by
    have hcomp := (stage x i₃).Z.map_comp
      (homOfLE (leOfHom f) : (⟨i₁.val, (leOfHom f).trans (leOfHom g)⟩ :
          Set.Iic i₃.val) ⟶ ⟨i₂.val, leOfHom g⟩)
      (homOfLE (leOfHom g) : (⟨i₂.val, leOfHom g⟩ : Set.Iic i₃.val) ⟶
        ⟨i₃.val, le_rfl⟩)
    rw [stage_Z_map_to_top x (leOfHom f) (leOfHom g)]
    cat_disch


/-- Glue the first factorization map. -/
-- Assembly statements about glued factorizations reduce through these components.
@[expose]
noncomputable def glueI (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) : restriction X j ⟶ glueZ x where
  app i := (stage x i).i.app ⟨i.val, le_rfl⟩
  naturality {i₁ i₂} f := by
    -- Unfold `glueI` and the map of `subsetDiagram`.
    change (subsetDiagram X (Set.Iic i₂.val)).map
        (homOfLE (leOfHom f) : (⟨i₁.val, leOfHom f⟩ : Set.Iic i₂.val) ⟶
          ⟨i₂.val, le_rfl⟩) ≫ (stage x i₂).i.app ⟨i₂, le_rfl⟩ =
      (stage x i₁).i.app ⟨i₁, le_rfl⟩ ≫
        (eqToHom (compareObj x (leOfHom f)) ≫
          (stage x i₂).Z.map (homOfLE (leOfHom f) :
            (⟨i₁.val, leOfHom f⟩ : Set.Iic i₂.val) ⟶ ⟨i₂.val, le_rfl⟩))
    rw [(stage x i₂).i.naturality
      (homOfLE (leOfHom f) : (⟨i₁.val, leOfHom f⟩ : Set.Iic i₂.val) ⟶
        ⟨i₂.val, le_rfl⟩), stage_i_app x (leOfHom f)]
    cat_disch


/-- Glue the second factorization map. -/
-- Assembly statements about glued factorizations reduce through these components.
@[expose]
noncomputable def glueP (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) : glueZ x ⟶ restriction Y j where
  app i := (stage x i).p.app ⟨i.val, le_rfl⟩
  naturality {i₁ i₂} f := by
    -- Unfold `glueP` and the map of `glueZ`.
    change (eqToHom (compareObj x (leOfHom f)) ≫
        (stage x i₂).Z.map (homOfLE (leOfHom f) :
          (⟨i₁.val, leOfHom f⟩ : Set.Iic i₂.val) ⟶ ⟨i₂.val, le_rfl⟩)) ≫
        (stage x i₂).p.app ⟨i₂, le_rfl⟩ =
      (stage x i₁).p.app ⟨i₁, le_rfl⟩ ≫
        (subsetDiagram Y (Set.Iic i₂.val)).map
          (homOfLE (leOfHom f) : (⟨i₁.val, leOfHom f⟩ : Set.Iic i₂.val) ⟶
            ⟨i₂.val, le_rfl⟩)
    rw [Category.assoc, (stage x i₂).p.naturality
      (homOfLE (leOfHom f) : (⟨i₁.val, leOfHom f⟩ : Set.Iic i₂.val) ⟶
        ⟨i₂.val, le_rfl⟩), stage_p_app x (leOfHom f)]
    cat_disch


/-- Glue a compatible family of factorizations on a strict interval. -/
-- Assembly statements about glued factorizations need these component values.
@[expose]
noncomputable def glue (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) : FactorizationOn φ (Set.Iio j) where
  Z := glueZ x
  i := glueI x
  p := glueP x
  fac := by
    apply NatTrans.ext
    funext i
    -- Unfold `glue` and the factorization equation at `stage`.
    change (stage x i).i.app ⟨i.val, le_rfl⟩ ≫
      (stage x i).p.app ⟨i.val, le_rfl⟩ = φ.app i.val
    exact fac_app (stage x i) ⟨i.val, le_rfl⟩

@[simp]
private lemma glue_i_app (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) (i : Set.Iio j) :
    (glue x).i.app i = (stage x i).i.app ⟨i.val, le_rfl⟩ := rfl

@[simp]
private lemma glue_p_app (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) (i : Set.Iio j) :
    (glue x).p.app i = (stage x i).p.app ⟨i.val, le_rfl⟩ := rfl

/-- Restrict a factorization on a strict interval to a smaller closed interval. -/
-- Restriction statements in the recursive construction need these component values.
@[expose]
def restrictIicOfLT (d : FactorizationOn φ (Set.Iio j)) {i : J} (h : i < j) :
    FactorizationOn φ (Set.Iic i) where
  Z := (LiftOn.iicToIio h).toFunctor ⋙ d.Z
  i := Functor.whiskerLeft (LiftOn.iicToIio h).toFunctor d.i
  p := Functor.whiskerLeft (LiftOn.iicToIio h).toFunctor d.p
  fac := by
    apply NatTrans.ext
    funext k
    -- Unfold `FactorizationOn.restrictIicOfLT` and `subsetMap`.
    change d.i.app (LiftOn.iicToIio h k) ≫ d.p.app (LiftOn.iicToIio h k) = φ.app k.val
    exact fac_app d (LiftOn.iicToIio h k)

/-- Heterogeneous equality of natural transformations from componentwise equality. -/
lemma natTrans_heq_of_heq_app {D : Type w} [Category D] {F G H K : D ⥤ C}
    (hF : F = G) (hH : H = K) (α : F ⟶ H) (β : G ⟶ K)
    (happ : ∀ a, α.app a ≍ β.app a) : α ≍ β := by
  cases hF
  cases hH
  apply heq_of_eq
  apply NatTrans.ext
  funext a
  exact eq_of_heq (happ a)

/-- Restricting glued factorizations recovers the corresponding section. -/
lemma restrictIicOfLT_glue (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections) {i : J} (hi : i < j) :
    (glue x).restrictIicOfLT hi = x.val (Opposite.op ⟨i, hi⟩) := by
  have hZ : ((glue x).restrictIicOfLT hi).Z = (stage x ⟨i, hi⟩).Z := by
    refine CategoryTheory.Functor.hext
      (fun a ↦ compareObj x (show LiftOn.iicToIio hi a ≤ ⟨i, hi⟩ from a.property)) ?_
    intro a b f
    -- Unfold `restrictIicOfLT`, `glueZ`, and `compareObj`.
    change (eqToHom (compareObj x (leOfHom f)) ≫
      (stage x (LiftOn.iicToIio hi b)).Z.map (homOfLE (leOfHom f) :
        (⟨(LiftOn.iicToIio hi a).val, leOfHom f⟩ :
          Set.Iic (LiftOn.iicToIio hi b).val) ⟶
        ⟨(LiftOn.iicToIio hi b).val, le_rfl⟩)) ≍
      (stage x ⟨i, hi⟩).Z.map f
    rw [stage_Z_map_to_top x (show LiftOn.iicToIio hi a ≤ LiftOn.iicToIio hi b from
      leOfHom f) (show LiftOn.iicToIio hi b ≤ ⟨i, hi⟩ from b.property)]
    simp only [eqToHom_trans_assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
    exact heq_of_eq (congrArg (fun q : a ⟶ b ↦ (stage x ⟨i, hi⟩).Z.map q)
      (Subsingleton.elim _ _))
  apply FactorizationOn.ext hZ
  · refine natTrans_heq_of_heq_app rfl hZ _ _ ?_
    intro a
    -- Unfold `restrictIicOfLT` and the first component of `glueI`.
    change (stage x (LiftOn.iicToIio hi a)).i.app
      ⟨(LiftOn.iicToIio hi a).val, le_rfl⟩ ≍
      (stage x ⟨i, hi⟩).i.app a
    rw [stage_i_app x (show LiftOn.iicToIio hi a ≤ ⟨i, hi⟩ from a.property)]
    simp only [comp_eqToHom_heq_iff]
    rfl
  · refine natTrans_heq_of_heq_app hZ rfl _ _ ?_
    intro a
    -- Unfold `restrictIicOfLT` and the second component of `glueP`.
    change (stage x (LiftOn.iicToIio hi a)).p.app
      ⟨(LiftOn.iicToIio hi a).val, le_rfl⟩ ≍
      (stage x ⟨i, hi⟩).p.app a
    rw [stage_p_app x (show LiftOn.iicToIio hi a ≤ ⟨i, hi⟩ from a.property)]
    simp only [eqToHom_comp_heq_iff]
    rfl

end CategoryTheory.MorphismProperty.WellOrder.FactorizationOn
