/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Reedy.WellOrder.Latching
public import TauCeti.CategoryTheory.Category.Factorisation
public import Mathlib.Order.Interval.Set.InitialSeg

import TauCeti.CategoryTheory.NatTrans

/-!
# Gluing factorizations on initial intervals

Let `φ` be a map of diagrams on a linear order `J`. The factorizations of the restrictions of `φ` to
the closed initial intervals of `J` form a presheaf on `J`
(`CategoryTheory.MorphismProperty.WellOrder.factorizationPresheaf`). A compatible family of such
factorizations, indexed by a monotone family of elements of `J`, glues to a factorization along this
family (`CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.glue`). For the elements below a
given `j`, the restrictions of the glued factorization are the given ones
(`CategoryTheory.MorphismProperty.WellOrder.FactorizationOn.restrict_glue`).

The declarations in `CategoryTheory.MorphismProperty.WellOrder` are auxiliary API for
the Reedy factorization and lifting constructions; no model structure is assumed.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace CategoryTheory.MorphismProperty.WellOrder

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The presheaf sending `j` to the factorizations of the restriction of `φ` to `Set.Iic j`. -/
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

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {j : J}

/-- The value at `k` of a section, as a factorization over `Set.Iic (F.obj k)`. -/
abbrev stage {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) := x.val (Opposite.op k)

/-- The intermediate objects at `F.obj k₁` of the `k₁`-th and the `k₂`-th factorization of a section
are equal. -/
lemma stage_mid_obj_eq {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) :
    (stage F x k₁).mid.obj ⟨F.obj k₁, le_rfl⟩ =
      (stage F x k₂).mid.obj ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩ := by
  have hx := x.property (homOfLE h).op
  -- `factorizationPresheaf` restricts factorizations; this keeps the object at `F.obj k₁`.
  exact (Functor.congr_obj (congrArg Factorisation.mid hx) ⟨F.obj k₁, le_rfl⟩).symm

private lemma stage_mid_map_to_top {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ k₃ : K}
    (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ ≤ k₃) :
    (stage F x k₂).mid.map (homOfLE (leOfHom (F.map (homOfLE h₁₂))) :
      (⟨F.obj k₁, leOfHom (F.map (homOfLE h₁₂))⟩ : Set.Iic (F.obj k₂)) ⟶
        ⟨F.obj k₂, le_rfl⟩) =
    eqToHom (stage_mid_obj_eq F x h₁₂).symm ≫ eqToHom (stage_mid_obj_eq F x (h₁₂.trans h₂₃)) ≫
      (stage F x k₃).mid.map (homOfLE (leOfHom (F.map (homOfLE h₁₂))) :
        (⟨F.obj k₁, leOfHom (F.map (homOfLE (h₁₂.trans h₂₃)))⟩ :
          Set.Iic (F.obj k₃)) ⟶ ⟨F.obj k₂, leOfHom (F.map (homOfLE h₂₃))⟩) ≫
      eqToHom (stage_mid_obj_eq F x h₂₃).symm := by
  have hx := x.property (homOfLE h₂₃).op
  convert Functor.congr_hom (congrArg Factorisation.mid hx.symm)
    (homOfLE (leOfHom (F.map (homOfLE h₁₂))) :
      (⟨F.obj k₁, leOfHom (F.map (homOfLE h₁₂))⟩ : Set.Iic (F.obj k₂)) ⟶
        ⟨F.obj k₂, le_rfl⟩) using 1; cat_disch

private lemma stage_ι_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) :
    (stage F x k₁).ι.app ⟨F.obj k₁, le_rfl⟩ =
      (stage F x k₂).ι.app ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩ ≫
        eqToHom (stage_mid_obj_eq F x h).symm := by
  have hx := x.property (homOfLE h).op
  have hc := Factorisation.congr_ι_app hx ⟨F.obj k₁, le_rfl⟩
  apply (Iso.eq_comp_inv (eqToIso (stage_mid_obj_eq F x h))).2
  -- `factorizationPresheaf` restricts factorizations, so `hc` is on components of the `k₂`-th one.
  exact hc.symm

private lemma stage_π_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (h : k₁ ≤ k₂) :
    (stage F x k₁).π.app ⟨F.obj k₁, le_rfl⟩ =
      eqToHom (stage_mid_obj_eq F x h) ≫
        (stage F x k₂).π.app ⟨F.obj k₁, leOfHom (F.map (homOfLE h))⟩ := by
  have hx := x.property (homOfLE h).op
  have hc := Factorisation.congr_π_app hx ⟨F.obj k₁, le_rfl⟩
  apply (Iso.eq_inv_comp (eqToIso (stage_mid_obj_eq F x h)).symm).2
  -- `factorizationPresheaf` restricts factorizations, so `hc` is on components of the `k₂`-th one.
  exact hc.symm

/-- The intermediate diagram obtained by gluing a compatible section. -/
@[expose, implicit_reducible]
noncomputable def glueMid {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) : K ⥤ C where
  obj k := (stage F x k).mid.obj ⟨F.obj k, le_rfl⟩
  map {k₁ k₂} f := eqToHom (stage_mid_obj_eq F x (leOfHom f)) ≫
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
    (glueMid F x).map f = eqToHom (stage_mid_obj_eq F x (leOfHom f)) ≫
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
        rw [comp_map_eq_subsetDiagram_map, glueMid_map, (stage F x k₂).ι.naturality
          (homOfLE (leOfHom (F.map f)) :
            (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩),
          stage_ι_app F x (leOfHom f)]
        cat_disch }
  π :=
    { app k := (stage F x k).π.app ⟨F.obj k, le_rfl⟩
      naturality {k₁ k₂} f := by
        rw [glueMid_map, Category.assoc, (stage F x k₂).π.naturality
          (homOfLE (leOfHom (F.map f)) :
            (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩),
          stage_π_app F x (leOfHom f), comp_map_eq_subsetDiagram_map]
        cat_disch }
  ι_π := by
    apply NatTrans.ext
    funext k
    exact congr_app (stage F x k).ι_π ⟨F.obj k, le_rfl⟩

/-- The intermediate object of the glued factorization at a stage. -/
@[simp]
lemma glue_mid_obj {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) :
    (glue F x).mid.obj k = (stage F x k).mid.obj ⟨F.obj k, le_rfl⟩ := rfl

/-- The transition maps of the glued intermediate diagram. -/
lemma glue_mid_map {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) {k₁ k₂ : K} (f : k₁ ⟶ k₂) :
    (glue F x).mid.map f = eqToHom (stage_mid_obj_eq F x (leOfHom f)) ≫
      (stage F x k₂).mid.map (homOfLE (leOfHom (F.map f)) :
        (⟨F.obj k₁, leOfHom (F.map f)⟩ : Set.Iic (F.obj k₂)) ⟶ ⟨F.obj k₂, le_rfl⟩) :=
  glueMid_map F x f

/-- The first map of the glued factorization at a stage. -/
@[simp]
lemma glue_ι_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) :
    (glue F x).ι.app k = (stage F x k).ι.app ⟨F.obj k, le_rfl⟩ := rfl

/-- The second map of the glued factorization at a stage. -/
@[simp]
lemma glue_π_app {K : Type*} [Preorder K] (F : K ⥤ J)
    (x : (F.op ⋙ factorizationPresheaf φ).sections) (k : K) :
    (glue F x).π.app k = (stage F x k).π.app ⟨F.obj k, le_rfl⟩ := rfl

/-- The intermediate diagram obtained by restricting glued factorizations to a closed interval. -/
private lemma restrict_glue_mid {j : J}
    (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
      factorizationPresheaf φ).sections) {i : J} (hi : i < j) :
    (Factorisation.whiskerLeft (Set.iicToIio hi).monotone.functor
      (glue (Set.Iio j).subtypeVal_monotone.functor x)).mid =
        (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).mid := by
  refine CategoryTheory.Functor.hext
    (fun a ↦ stage_mid_obj_eq (Set.Iio j).subtypeVal_monotone.functor x (Set.iicToIio_le hi a)) ?_
  intro a b f
  -- The midpoint of a whiskered factorization computes to a composite functor.
  change (glue (Set.Iio j).subtypeVal_monotone.functor x).mid.map
    ((Set.iicToIio hi).monotone.functor.map f) ≍ _
  rw [glue_mid_map]
  -- The interval inclusion maps `f` to the unique preorder morphism with the same endpoints.
  rw [show (Set.iicToIio hi).monotone.functor.map f =
    homOfLE (leOfHom ((Set.iicToIio hi).monotone.functor.map f)) from Subsingleton.elim _ _]
  rw [stage_mid_map_to_top (Set.Iio j).subtypeVal_monotone.functor x
    (leOfHom ((Set.iicToIio hi).monotone.functor.map f)) (Set.iicToIio_le hi b)]
  simp only [eqToHom_trans_assoc, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact heq_of_eq (congrArg (fun q : a ⟶ b ↦
    (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).mid.map q)
      (Subsingleton.elim _ _))

/-- Restricting glued factorizations to a closed interval recovers its section. -/
lemma restrict_glue {j : J}
    (x : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
      factorizationPresheaf φ).sections) {i : J} (hi : i < j) :
    Factorisation.whiskerLeft (Set.iicToIio hi).monotone.functor
      (glue (Set.Iio j).subtypeVal_monotone.functor x) =
      x.val (Opposite.op ⟨i, hi⟩) := by
  have hmid := restrict_glue_mid x hi
  apply Factorisation.ext hmid
  -- The source functors are definitionally equal; compare their components heterogeneously.
  · refine NatTrans.heq_of_heq_app rfl hmid _ _ ?_
    intro a
    -- Compute restriction and the first component of `glue`.
    change (stage (Set.Iio j).subtypeVal_monotone.functor x (Set.iicToIio hi a)).ι.app
      ⟨(Set.Iio j).subtypeVal_monotone.functor.obj (Set.iicToIio hi a), le_rfl⟩ ≍
      (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).ι.app a
    rw [stage_ι_app (Set.Iio j).subtypeVal_monotone.functor x (Set.iicToIio_le hi a)]
    simp only [comp_eqToHom_heq_iff]
    -- The transport cancellations leave identical first components.
    rfl
  -- The target functors are definitionally equal; compare their components heterogeneously.
  · refine NatTrans.heq_of_heq_app hmid rfl _ _ ?_
    intro a
    -- Compute restriction and the second component of `glue`.
    change (stage (Set.Iio j).subtypeVal_monotone.functor x (Set.iicToIio hi a)).π.app
      ⟨(Set.Iio j).subtypeVal_monotone.functor.obj (Set.iicToIio hi a), le_rfl⟩ ≍
      (stage (Set.Iio j).subtypeVal_monotone.functor x ⟨i, hi⟩).π.app a
    rw [stage_π_app (Set.Iio j).subtypeVal_monotone.functor x (Set.iicToIio_le hi a)]
    simp only [eqToHom_comp_heq_iff]
    -- The transport cancellations leave identical second components.
    rfl

end CategoryTheory.MorphismProperty.WellOrder.FactorizationOn
