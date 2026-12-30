/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Lifting
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

import TauCeti.CategoryTheory.NatTrans

/-!
# Transfinite recursion for relative-latching problems

Partial lifts on the closed initial intervals of a well-order form a presheaf. At a successor, one
relative latching map is lifted. At a limit, compatible partial lifts are glued pointwise before one
further relative latching map is lifted. A compatible family of lifts on all closed intervals is
glued to a lift on the whole order in the same way
(`CategoryTheory.MorphismProperty.WellOrder.LiftOn.hasLiftingProperty_of_reedyLeft`).

Partial factorizations form a presheaf as well. The second half of the file glues compatible
families of them, for the recursion in `Factorization/Recursion.lean`.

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
    (restrictedSquare φ π a b sq (Set.Iio (⊥ : J))).LiftStruct where
  l := natTransIioBot
  fac_left := by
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
  obj j := (restrictedSquare φ π a b sq (Set.Iic j.unop)).LiftStruct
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
    have hmap : (F ⋙ T).map f = (subsetDiagram T (Set.Iic (F.obj k₂))).map
        (homOfLE (leOfHom (F.map f)) :
          (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=
      congrArg (fun q ↦ T.map q) (Subsingleton.elim _ _)
    rw [hmap, ← hc]
    exact (x.val (Opposite.op k₂)).l.naturality
      (homOfLE (leOfHom (F.map f)) :
        (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩)

/-- Glue a compatible section of canonical lift structures along a monotone indexing functor. -/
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
    (d : (restrictedSquare φ π a b sq (Set.Iio j)).LiftStruct)
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ S)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ T)]
    [HasColimit (latchingDiagram (⊤ : MorphismProperty J) j ⋙ X)] [HasPushouts C]
    (hlift : HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j))
    {i : J} (h : i < j) :
    (extend (sq := sq) d hlift).map ((Functor.whiskeringLeft (Set.Iic i) (Set.Iic j) C).obj
      (Set.initialSegIicIicOfLE h.le).monotone.functor) =
    d.map ((Functor.whiskeringLeft (Set.Iic i) (Set.Iio j) C).obj
      (iicToIio h).monotone.functor) := by
  apply CommSq.LiftStruct.ext
  apply NatTrans.ext
  funext ⟨k, hk⟩
  -- Compute the two restrictions of the diagonal transformation.
  change (extend (sq := sq) d hlift).l.app ⟨k, hk.trans h.le⟩ =
    d.l.app (iicToIio h ⟨k, hk⟩)
  rw [extend_l_app_of_lt (sq := sq) d hlift k (lt_of_le_of_lt hk h)]
  -- The strict interval inclusion has the same underlying index.
  rfl

/-- Restricting glued lifts to a closed interval recovers the corresponding section. -/
private lemma restrict_glue {j : J}
    (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
      liftPresheaf φ π a b sq).sections) {i : J} (hi : i < j) :
    (glue (Set.Iio j).subtypeVal_monotone.functor x).map
      ((Functor.whiskeringLeft (Set.Iic i) (Set.Iio j) C).obj (iicToIio hi).monotone.functor) =
      x.val (Opposite.op ⟨i, hi⟩) := by
  apply CommSq.LiftStruct.ext
  apply NatTrans.ext
  funext ⟨k, hk⟩
  have hki : k ≤ i := hk
  have hx := x.property (homOfLE hki :
    (⟨k, lt_of_le_of_lt hk hi⟩ : Set.Iio j) ⟶ ⟨i, hi⟩).op
  have hc := congr_app (congrArg CommSq.LiftStruct.l hx) ⟨k, le_rfl⟩
  exact hc.symm

variable {I K : MorphismProperty C} [HasColimitsOfSize.{w, w} C] [HasPushouts C]
  (hφ : reedyLeft (⊤ : MorphismProperty J) I φ)
  (hlift : ∀ {A B X' Y' : C} (i : A ⟶ B) (p : X' ⟶ Y'),
    I i → K p → HasLiftingProperty i p)
  (hπ : K.functorCategory J π)

include hφ hlift hπ

/-- Every relative latching map of `φ` has the left lifting property against the component of `π`
at the same stage. -/
private lemma hasLiftingProperty_relativeLatchingMap (j : J) :
    HasLiftingProperty (MorphismProperty.relativeLatchingMap ⊤ j φ) (π.app j) :=
  hlift _ _ ((reedyLeft_iff (⊤ : MorphismProperty J) I φ).1 hφ j) (hπ j)

/-- The base partial lift at the least stage. -/
private noncomputable def initial [OrderBot J] :
    (restrictedSquare φ π a b sq (Set.Iic (⊥ : J))).LiftStruct :=
  extend (sq := sq) (empty (sq := sq)) (hasLiftingProperty_relativeLatchingMap hφ hlift hπ _)

/-- Successor and limit data for constructing a lift by transfinite recursion. -/
private noncomputable def inductionData [SuccOrder J] :
    (liftPresheaf φ π a b sq).WellOrderInductionData where
  succ j hj d := by
    let d' := d.map ((Functor.whiskeringLeft (Set.Iio (Order.succ j)) (Set.Iic j) C).obj
      (iicIioSuccEquiv hj).symm.equivalence.functor)
    exact extend (sq := sq) d' (hasLiftingProperty_relativeLatchingMap hφ hlift hπ _)
  map_succ j hj d := by
    let d' := d.map ((Functor.whiskeringLeft (Set.Iio (Order.succ j)) (Set.Iic j) C).obj
      (iicIioSuccEquiv hj).symm.equivalence.functor)
    -- Unfold the successor value and the presheaf's restriction map.
    change (extend (sq := sq) d' (hasLiftingProperty_relativeLatchingMap hφ hlift hπ
      (Order.succ j))).map ((Functor.whiskeringLeft (Set.Iic j) (Set.Iic (Order.succ j)) C).obj
        (Set.initialSegIicIicOfLE (Order.le_succ j)).monotone.functor) = d
    rw [restrict_extend d' _ (Order.lt_succ_of_not_isMax hj)]
    apply CommSq.LiftStruct.ext
    apply NatTrans.ext
    funext k
    simp only [d', CommSq.LiftStruct.map, iicToIio, iicIioSuccEquiv]
    congr 1
  lift j _hj x :=
    extend (sq := sq) (glue (Set.Iio j).subtypeVal_monotone.functor x)
      (hasLiftingProperty_relativeLatchingMap hφ hlift hπ j)
  map_lift j _hj x i hi := by
    -- Unfold the limit value and the presheaf's restriction map.
    change (extend (sq := sq) (glue (Set.Iio j).subtypeVal_monotone.functor x)
      (hasLiftingProperty_relativeLatchingMap hφ hlift hπ j)).map
        ((Functor.whiskeringLeft (Set.Iic i) (Set.Iic j) C).obj
          (Set.initialSegIicIicOfLE hi.le).monotone.functor) =
      x.val (Opposite.op ⟨i, hi⟩)
    rw [restrict_extend, restrict_glue]

/-- The case of a nonempty well-order in `hasLiftingProperty_of_reedyLeft`. -/
private lemma hasLiftingProperty_of_reedyLeft_nonempty [OrderBot J] [SuccOrder J]
    [WellFoundedLT J] : HasLiftingProperty φ π := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let d := inductionData (a := a) (b := b) (sq := sq.w) hφ hlift hπ
  obtain ⟨x, _⟩ := d.surjective
    (initial (a := a) (b := b) (sq := sq.w) hφ hlift hπ)
  exact CommSq.HasLift.mk' (glue (sq := sq.w) (𝟭 J) x)

/-- Let `J` be a well-order, possibly empty, and suppose that every morphism in `I` has the left
lifting property against every morphism in `K`. Then a morphism of diagrams `J ⥤ C` whose relative
latching maps are in `I` has the left lifting property against every morphism of diagrams that is
levelwise in `K`. -/
lemma hasLiftingProperty_of_reedyLeft [WellFoundedLT J] : HasLiftingProperty φ π := by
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

/-- The presheaf of canonical factorizations on closed initial intervals. -/
-- Section statements need the objects of this presheaf to compute to interval factorizations.
@[expose, implicit_reducible]
def factorizationPresheaf {X Y : J ⥤ C} (φ : X ⟶ Y) : Jᵒᵖ ⥤ Type (max (max u v) w) where
  obj j := Factorisation (subsetMap φ (Set.Iic j.unop))
  map := by
    intro i j f
    apply TypeCat.ofHom
    intro d
    exact Factorisation.whiskerLeft
      (Set.initialSegIicIicOfLE (leOfHom f.unop)).monotone.functor d
  map_id j := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext d
    apply Factorisation.ext <;> cat_disch
  map_comp {i j k} f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext d
    apply Factorisation.ext <;> cat_disch

end CategoryTheory.MorphismProperty.WellOrder

namespace CategoryTheory.MorphismProperty.WellOrder.FactorizationOn

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {j : J}

/-- A section component, with its intended canonical factorization type. -/
abbrev stage {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) := x.val (Opposite.op k)

/-- Equality of intermediate objects coming from compatibility of a section. -/
lemma compareObj {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) :
    (stage F x k₁).mid.obj ⟨F.obj k₁, le_rfl⟩ =
      (stage F x k₂).mid.obj ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩ := by
  have hx := x.property (homOfLE h).op
  exact (Functor.congr_obj (congrArg Factorisation.mid hx) ⟨F.obj k₁, le_rfl⟩).symm

/-- Congruence of the first canonical factor at a component. -/
lemma congr_ι_app {s : Set J} {d d' : Factorisation (subsetMap φ s)}
    (h : d = d') (a : s) : d.ι.app a = d'.ι.app a ≫ eqToHom (by rw [h]) := by
  cases h
  simp

/-- Congruence of the second canonical factor at a component. -/
lemma congr_π_app {s : Set J} {d d' : Factorisation (subsetMap φ s)}
    (h : d = d') (a : s) : d.π.app a = eqToHom (by rw [h]) ≫ d'.π.app a := by
  cases h
  simp

private lemma stage_mid_map_to_top {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ k₃ : K}
    (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃) :
    (stage F x k₂).mid.map (homOfLE (leOfHom (F.map (homOfLE h₁₂))) :
      (⟨F.obj k₁, leOfHom (F.map (homOfLE h₁₂))⟩ : Set.Iic (F.obj k₂)) ⟶
        ⟨F.obj k₂, le_rfl⟩) =
    eqToHom (compareObj F x h₁₂).symm ≫ eqToHom (compareObj F x (h₁₂.trans h₂₃)) ≫
      (stage F x k₃).mid.map (homOfLE (leOfHom (F.map (homOfLE h₁₂))) :
        (⟨F.obj k₁, leOfHom (F.map (homOfLE (h₁₂.trans h₂₃)))⟩ :
          Set.Iic (F.obj k₃)) ⟶ ⟨F.obj k₂, leOfHom (F.map (homOfLE h₂₃))⟩) ≫
      eqToHom (compareObj F x h₂₃).symm := by
  have hx := x.property (homOfLE h₂₃).op
  convert Functor.congr_hom (congrArg Factorisation.mid hx.symm)
    (homOfLE (leOfHom (F.map (homOfLE h₁₂))) :
      (⟨F.obj k₁, leOfHom (F.map (homOfLE h₁₂))⟩ : Set.Iic (F.obj k₂)) ⟶
        ⟨F.obj k₂, le_rfl⟩) using 1; cat_disch

private lemma stage_ι_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) :
    (stage F x k₁).ι.app ⟨F.obj k₁, le_rfl⟩ =
      (stage F x k₂).ι.app ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩ ≫
        eqToHom (compareObj F x h).symm := by
  have hx := x.property (homOfLE h).op
  have hc := congr_ι_app hx ⟨F.obj k₁, le_rfl⟩
  apply (Iso.eq_comp_inv (eqToIso (compareObj F x h))).2
  exact hc.symm

private lemma stage_π_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) :
    (stage F x k₁).π.app ⟨F.obj k₁, le_rfl⟩ =
      eqToHom (compareObj F x h) ≫
        (stage F x k₂).π.app ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩ := by
  have hx := x.property (homOfLE h).op
  have hc := congr_π_app hx ⟨F.obj k₁, le_rfl⟩
  apply (Iso.eq_inv_comp (eqToIso (compareObj F x h)).symm).2
  exact hc.symm

/-- The intermediate diagram obtained by gluing a compatible section. -/
@[expose, implicit_reducible]
noncomputable def glueMid {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) : K ⥤ C where
  obj k := (stage F x k).mid.obj ⟨F.obj k, le_rfl⟩
  map {k₁ k₂} f := eqToHom (compareObj F x (leOfHom f)) ≫
    (stage F x k₂).mid.map (homOfLE (leOfHom (F.map f)) :
      (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩)
  map_id k := by
    dsimp
    rw [F.map_id, Category.id_comp]
    exact (stage F x k).mid.map_id _
  map_comp {k₁ k₂ k₃} f g := by
    have hcomp := (stage F x k₃).mid.map_comp
      (homOfLE (leOfHom (F.map f)) :
        (⟨F.obj k₁, (leOfHom (F.map f)).trans (leOfHom (F.map g))⟩ :
          Set.Iic (F.obj k₃)) ⟶ ⟨F.obj k₂, leOfHom (F.map g)⟩)
      (homOfLE (leOfHom (F.map g)) :
        (⟨F.obj k₂, leOfHom (F.map g)⟩ : Set.Iic (F.obj k₃)) ⟶ ⟨F.obj k₃, le_rfl⟩)
    rw [stage_mid_map_to_top F x (leOfHom f) (leOfHom g)]
    cat_disch

private lemma glueMid_map {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (f : k₁ ⟶ k₂) :
    (glueMid F x).map f = eqToHom (compareObj F x (leOfHom f)) ≫
      (stage F x k₂).mid.map (homOfLE (leOfHom (F.map f)) :
        (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=
  -- The exposed glued midpoint computes to this transition map.
  rfl

/-- Glue a compatible section along an arbitrary monotone indexing functor. -/
@[expose, implicit_reducible]
noncomputable def glue {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) : Factorisation (Functor.whiskerLeft F φ) where
  mid := glueMid F x
  ι :=
    { app k := (stage F x k).ι.app ⟨F.obj k, le_rfl⟩
      naturality {k₁ k₂} f := by
        have hmap : (F ⋙ X).map f = (subsetDiagram X (Set.Iic (F.obj k₂))).map
            (homOfLE (leOfHom (F.map f)) :
              (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶
                ⟨F.obj k₂, le_rfl⟩) :=
          congrArg (fun q ↦ X.map q) (Subsingleton.elim _ _)
        rw [hmap, glueMid_map, (stage F x k₂).ι.naturality
          (homOfLE (leOfHom (F.map f)) :
            (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩),
          stage_ι_app F x (leOfHom f)]
        cat_disch }
  π :=
    { app k := (stage F x k).π.app ⟨F.obj k, le_rfl⟩
      naturality {k₁ k₂} f := by
        have hmap : (F ⋙ Y).map f = (subsetDiagram Y (Set.Iic (F.obj k₂))).map
            (homOfLE (leOfHom (F.map f)) :
              (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶
                ⟨F.obj k₂, le_rfl⟩) :=
          congrArg (fun q ↦ Y.map q) (Subsingleton.elim _ _)
        rw [glueMid_map, Category.assoc, (stage F x k₂).π.naturality
          (homOfLE (leOfHom (F.map f)) :
            (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩),
          stage_π_app F x (leOfHom f), hmap]
        cat_disch }
  ι_π := by
    apply NatTrans.ext
    funext k
    exact congr_app (stage F x k).ι_π ⟨F.obj k, le_rfl⟩

/-- The intermediate object of glued data at a stage. -/
@[simp]
lemma glue_mid_obj {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) :
    (glue F x).mid.obj k = (stage F x k).mid.obj ⟨F.obj k, le_rfl⟩ := rfl

/-- The intermediate transition map of glued data. -/
lemma glue_mid_map {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (f : k₁ ⟶ k₂) :
    (glue F x).mid.map f = eqToHom (compareObj F x (leOfHom f)) ≫
      (stage F x k₂).mid.map (homOfLE (leOfHom (F.map f)) :
        (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=
  glueMid_map F x f

/-- The first canonical component of glued data at a stage. -/
@[simp]
lemma glue_ι_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) :
    (glue F x).ι.app k = (stage F x k).ι.app ⟨F.obj k, le_rfl⟩ := rfl

/-- The second canonical component of glued data at a stage. -/
@[simp]
lemma glue_π_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) :
    (glue F x).π.app k = (stage F x k).π.app ⟨F.obj k, le_rfl⟩ := rfl

/-- The intermediate diagram obtained by restricting glued factorizations to a closed interval. -/
private lemma restrict_glue_mid {j : J}
    (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
      factorizationPresheaf φ).sections) {i : J} (hi : i < j) :
    (Factorisation.whiskerLeft (iicToIio hi).monotone.functor
      (glue (Set.Iio j).subtypeVal_monotone.functor x)).mid =
        (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).mid := by
  refine CategoryTheory.Functor.hext
    (fun a ↦ compareObj (Set.Iio j).subtypeVal_monotone.functor x (iicToIio_le hi a)) ?_
  intro a b f
  -- Compute general restriction, the glued midpoint, and the interval inclusion.
  change (eqToHom (compareObj (Set.Iio j).subtypeVal_monotone.functor x
      (leOfHom ((iicToIio hi).monotone.functor.map f))) ≫
    (stage (Set.Iio j).subtypeVal_monotone.functor x ((iicToIio hi).monotone.functor.obj b)).mid.map
      (homOfLE (leOfHom ((Set.Iio j).subtypeVal_monotone.functor.map
        ((iicToIio hi).monotone.functor.map f))) :
        (⟨(iicToIio hi a).val, leOfHom ((iicToIio hi).monotone.functor.map f)⟩ :
          Set.Iic (iicToIio hi b).val) ⟶
          ⟨(iicToIio hi b).val, le_rfl⟩)) ≍
    (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).mid.map f
  -- The interval inclusion maps `f` to the unique preorder morphism with the same endpoints.
  rw [show (iicToIio hi).monotone.functor.map f =
    homOfLE (leOfHom ((iicToIio hi).monotone.functor.map f)) from Subsingleton.elim _ _]
  rw [stage_mid_map_to_top (Set.Iio j).subtypeVal_monotone.functor x
    (leOfHom ((iicToIio hi).monotone.functor.map f)) (iicToIio_le hi b)]
  simp only [eqToHom_trans_assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact heq_of_eq (congrArg (fun q : a ⟶ b ↦
    (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).mid.map q)
      (Subsingleton.elim _ _))

/-- Restricting glued factorizations to a closed interval recovers its section. -/
lemma restrict_glue {j : J}
    (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
      factorizationPresheaf φ).sections) {i : J} (hi : i < j) :
    Factorisation.whiskerLeft (iicToIio hi).monotone.functor
      (glue (Set.Iio j).subtypeVal_monotone.functor x) =
      x.val (Opposite.op ⟨i, hi⟩) := by
  have hmid := restrict_glue_mid x hi
  apply Factorisation.ext hmid
  -- The source functors are definitionally equal; compare their components heterogeneously.
  · refine NatTrans.heq_of_heq_app rfl hmid _ _ ?_
    intro a
    -- Compute restriction and the first component of `glue`.
    change (stage (Set.Iio j).subtypeVal_monotone.functor x (iicToIio hi a)).ι.app
      ⟨(Set.Iio j).subtypeVal_monotone.functor.obj (iicToIio hi a), le_rfl⟩ ≍
      (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).ι.app a
    rw [stage_ι_app (Set.Iio j).subtypeVal_monotone.functor x (iicToIio_le hi a)]
    simp only [comp_eqToHom_heq_iff]
    -- The transport cancellations leave identical first components.
    rfl
  -- The target functors are definitionally equal; compare their components heterogeneously.
  · refine NatTrans.heq_of_heq_app hmid rfl _ _ ?_
    intro a
    -- Compute restriction and the second component of `glue`.
    change (stage (Set.Iio j).subtypeVal_monotone.functor x (iicToIio hi a)).π.app
      ⟨(Set.Iio j).subtypeVal_monotone.functor.obj (iicToIio hi a), le_rfl⟩ ≍
      (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).π.app a
    rw [stage_π_app (Set.Iio j).subtypeVal_monotone.functor x (iicToIio_le hi a)]
    simp only [eqToHom_comp_heq_iff]
    -- The transport cancellations leave identical second components.
    rfl

end CategoryTheory.MorphismProperty.WellOrder.FactorizationOn
