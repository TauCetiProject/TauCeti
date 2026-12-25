/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Cat.FilteredColimitFinite
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.Presentable.Finite

import Mathlib.Basic.Finite.Sigma

/-!
# Finite categories are finitely presentable in `Cat`

A finite family of objects and total arrows is a finite presentation of a
functor when it satisfies the source, target, identity and composition
equations. We lift such a presentation to a stage of a filtered colimit and
then prove essential uniqueness. This is the direct object/morphism proof of
finite presentability for categories with finitely many objects and morphisms.
-/

@[expose] public section

noncomputable section

universe v

namespace CategoryTheory.Cat.FilteredColimitModel

open CategoryTheory Limits

variable {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ Cat.{v, v})

/-- Object and total-arrow data for a functor, before imposing its equations. -/
structure FiniteData {C : Type v} [SmallCategory C] {c : Cocone D}
    (G : C ⥤ c.pt) (k : J) where
  /-- Images of objects. -/
  obj : C → D.obj k
  /-- Images of total arrows. -/
  arr : TotalArrows (Cat.of C) → TotalArrows (D.obj k)
  /-- Compatibility of objects with the colimit cocone. -/
  obj_cocone : ∀ X, (c.ι.app k).toFunctor.obj (obj X) = G.obj X
  /-- Compatibility of arrows with the colimit cocone. -/
  arr_cocone : ∀ a, TotalArrows.map (c.ι.app k) (arr a) = TotalArrows.map G.toCatHom a

namespace FiniteData

variable {C : Type v} [SmallCategory C] {c : Cocone D} {G : C ⥤ c.pt} {k : J}

/-- Source equations for a finite presentation. -/
def IsSource (L : FiniteData D G k) : Prop :=
  ∀ a, (L.arr a).1 = L.obj a.1

/-- Target equations for a finite presentation. -/
def IsTarget (L : FiniteData D G k) : Prop :=
  ∀ a, (L.arr a).2.1 = L.obj a.2.1

/-- Identity equations for a finite presentation. -/
def IsId (L : FiniteData D G k) : Prop :=
  ∀ X, L.arr (TotalArrows.id X) = TotalArrows.id (L.obj X)

/-- Composition equations, including the finite limit of composable pairs. -/
def IsComp (L : FiniteData D G k) (hs : L.IsSource) (ht : L.IsTarget) : Prop :=
  ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
    L.arr ⟨X, Z, f ≫ g⟩ = TotalArrows.comp (f := L.arr ⟨X, Y, f⟩)
      (g := L.arr ⟨Y, Z, g⟩) ((ht ⟨X, Y, f⟩).trans (hs ⟨Y, Z, g⟩).symm)

/-- Transport finite data along a diagram morphism. -/
def map {l : J} (u : k ⟶ l) (L : FiniteData D G k) : FiniteData D G l where
  obj X := (D.map u).toFunctor.obj (L.obj X)
  arr a := TotalArrows.map (D.map u) (L.arr a)
  obj_cocone X := by
    rw [← Cat.Hom.comp_obj, c.w u, L.obj_cocone]
  arr_cocone a := by
    rw [TotalArrows.map_map, c.w u, L.arr_cocone]

omit [IsFiltered J] in
lemma map_isSource {l : J} (u : k ⟶ l) (L : FiniteData D G k) (h : L.IsSource) :
    (L.map D u).IsSource := by
  intro a
  simpa [map, TotalArrows.map] using congrArg (D.map u).toFunctor.obj (h a)

omit [IsFiltered J] in
lemma map_isTarget {l : J} (u : k ⟶ l) (L : FiniteData D G k) (h : L.IsTarget) :
    (L.map D u).IsTarget := by
  intro a
  simpa [map, TotalArrows.map] using congrArg (D.map u).toFunctor.obj (h a)

omit [IsFiltered J] in
lemma map_isId {l : J} (u : k ⟶ l) (L : FiniteData D G k) (h : L.IsId) :
    (L.map D u).IsId := by
  intro X
  change TotalArrows.map (D.map u) (L.arr (TotalArrows.id X)) =
    TotalArrows.id ((D.map u).toFunctor.obj (L.obj X))
  rw [h]
  exact TotalArrows.map_id _ _

omit [IsFiltered J] in
lemma map_isComp {l : J} (u : k ⟶ l) (L : FiniteData D G k)
    (hs : L.IsSource) (ht : L.IsTarget) (h : FiniteData.IsComp D L hs ht) :
    FiniteData.IsComp D (L.map D u) (FiniteData.map_isSource D u L hs)
      (FiniteData.map_isTarget D u L ht) := by
  intro X Y Z f g
  change TotalArrows.map (D.map u) (L.arr ⟨X, Z, f ≫ g⟩) = _
  rw [h, TotalArrows.map_comp]
  rfl

/-- Source equations can be realized after one further stage map. -/
lemma exists_source [FinCategory C] (hc : IsColimit c) (L : FiniteData D G k) :
    ∃ (l : J) (u : k ⟶ l), (L.map D u).IsSource := by
  let _ : Finite (TotalArrows (Cat.of C)) := inferInstanceAs (Finite (Σ X Y : C, (X ⟶ Y)))
  obtain ⟨l, u, h⟩ := exists_map_forall_obj_eq D hc
    (fun a ↦ (L.arr a).1) (fun a ↦ L.obj a.1) (fun a ↦ by
      calc
        _ = G.obj a.1 := congrArg (fun z : TotalArrows c.pt ↦ z.1) (L.arr_cocone a)
        _ = _ := (L.obj_cocone a.1).symm)
  exact ⟨l, u, h⟩

/-- Target equations can be realized after one further stage map. -/
lemma exists_target [FinCategory C] (hc : IsColimit c) (L : FiniteData D G k) :
    ∃ (l : J) (u : k ⟶ l), (L.map D u).IsTarget := by
  let _ : Finite (TotalArrows (Cat.of C)) := inferInstanceAs (Finite (Σ X Y : C, (X ⟶ Y)))
  obtain ⟨l, u, h⟩ := exists_map_forall_obj_eq D hc
    (fun a ↦ (L.arr a).2.1) (fun a ↦ L.obj a.2.1) (fun a ↦ by
      calc
        _ = G.obj a.2.1 := congrArg (fun z : TotalArrows c.pt ↦ z.2.1) (L.arr_cocone a)
        _ = _ := (L.obj_cocone a.2.1).symm)
  exact ⟨l, u, h⟩

/-- Identity equations can be realized after one further stage map. -/
lemma exists_id [FinCategory C] (hc : IsColimit c) (L : FiniteData D G k) :
    ∃ (l : J) (u : k ⟶ l), (L.map D u).IsId := by
  let _ : Finite (Cat.of C) := inferInstanceAs (Finite C)
  obtain ⟨l, u, h⟩ := exists_map_forall_arrow_eq D hc
    (fun X ↦ L.arr (TotalArrows.id X)) (fun X ↦ TotalArrows.id (L.obj X)) (fun X ↦ by
      calc
        _ = TotalArrows.map G.toCatHom (TotalArrows.id X) := L.arr_cocone _
        _ = TotalArrows.id (G.obj X) := TotalArrows.map_id _ _
        _ = TotalArrows.map (c.ι.app k) (TotalArrows.id (L.obj X)) :=
          ((TotalArrows.map_id (c.ι.app k) (L.obj X)).trans
            (TotalArrows.id_congr (L.obj_cocone X))).symm)
  refine ⟨l, u, ?_⟩
  intro X
  simpa only [FiniteData.map, TotalArrows.map_id] using h X

/-- Composition equations can be realized after one further stage map. -/
lemma exists_comp [FinCategory C] (hc : IsColimit c) (L : FiniteData D G k)
    (hs : L.IsSource) (ht : L.IsTarget) :
    ∃ (l : J) (u : k ⟶ l),
      FiniteData.IsComp D (L.map D u) (FiniteData.map_isSource D u L hs)
        (FiniteData.map_isTarget D u L ht) := by
  let _ : Finite (TotalArrows (Cat.of C)) := inferInstanceAs (Finite (Σ X Y : C, (X ⟶ Y)))
  obtain ⟨l, u, h⟩ := exists_map_forall_arrow_eq D hc
    (fun p : Σ X Y Z : C, (X ⟶ Y) × (Y ⟶ Z) ↦
      L.arr ⟨p.1, p.2.2.1, p.2.2.2.1 ≫ p.2.2.2.2⟩)
    (fun p : Σ X Y Z : C, (X ⟶ Y) × (Y ⟶ Z) ↦
      TotalArrows.comp (f := L.arr ⟨p.1, p.2.1, p.2.2.2.1⟩)
        (g := L.arr ⟨p.2.1, p.2.2.1, p.2.2.2.2⟩)
        ((ht ⟨p.1, p.2.1, p.2.2.2.1⟩).trans
          (hs ⟨p.2.1, p.2.2.1, p.2.2.2.2⟩).symm)) (fun p ↦ by
      rcases p with ⟨X, Y, Z, f, g⟩
      calc
        _ = TotalArrows.map G.toCatHom ⟨X, Z, f ≫ g⟩ := L.arr_cocone _
        _ = TotalArrows.comp (f := TotalArrows.map G.toCatHom ⟨X, Y, f⟩)
            (g := TotalArrows.map G.toCatHom ⟨Y, Z, g⟩) (by rfl) := by
          change (⟨G.obj X, G.obj Z, G.map (f ≫ g)⟩ : TotalArrows c.pt) = _
          simpa only [G.map_comp] using
            totalArrows_comp_transport (TotalArrows.map G.toCatHom ⟨X, Y, f⟩)
              (TotalArrows.map G.toCatHom ⟨Y, Z, g⟩) (G.map f) (G.map g)
              rfl rfl rfl rfl rfl rfl
        _ = TotalArrows.map (c.ι.app k) (TotalArrows.comp
            (f := L.arr ⟨X, Y, f⟩) (g := L.arr ⟨Y, Z, g⟩)
            ((ht ⟨X, Y, f⟩).trans (hs ⟨Y, Z, g⟩).symm)) := by
          rw [TotalArrows.map_comp]
          apply TotalArrows.comp_congr
          · exact (L.arr_cocone _).symm
          · exact (L.arr_cocone _).symm)
  refine ⟨l, u, ?_⟩
  intro X Y Z f g
  simpa only [FiniteData.map, TotalArrows.map_comp] using h ⟨X, Y, Z, f, g⟩

/-- The functor determined by a finite presentation satisfying all equations. -/
def functor (L : FiniteData D G k) (hs : L.IsSource) (ht : L.IsTarget)
    (hi : L.IsId) (hc : FiniteData.IsComp D L hs ht) : C ⥤ D.obj k where
  obj := L.obj
  map {X Y} f := eqToHom (hs ⟨X, Y, f⟩).symm ≫ (L.arr ⟨X, Y, f⟩).2.2 ≫
    eqToHom (ht ⟨X, Y, f⟩)
  map_id X := by
    apply totalArrows_hom_ext
    calc
      _ = L.arr (TotalArrows.id X) :=
        totalArrows_eq_transport _ (hs (TotalArrows.id X)) (ht (TotalArrows.id X))
      _ = TotalArrows.id (L.obj X) := hi X
  map_comp {X Y Z} f g := by
    apply totalArrows_hom_ext
    calc
      _ = L.arr ⟨X, Z, f ≫ g⟩ :=
        totalArrows_eq_transport _ (hs ⟨X, Z, f ≫ g⟩) (ht ⟨X, Z, f ≫ g⟩)
      _ = TotalArrows.comp (f := L.arr ⟨X, Y, f⟩) (g := L.arr ⟨Y, Z, g⟩)
          ((ht ⟨X, Y, f⟩).trans (hs ⟨Y, Z, g⟩).symm) := hc X Y Z f g
      _ = _ := (totalArrows_comp_transport _ _ _ _
          (totalArrows_eq_transport _ (hs ⟨X, Y, f⟩) (ht ⟨X, Y, f⟩))
          (totalArrows_eq_transport _ (hs ⟨Y, Z, g⟩) (ht ⟨Y, Z, g⟩))
          (hs ⟨X, Y, f⟩) (ht ⟨X, Y, f⟩) (hs ⟨Y, Z, g⟩) (ht ⟨Y, Z, g⟩)).symm

omit [IsFiltered J] in
/-- The presented functor composed with the colimit injection is the original functor. -/
lemma functor_comp_cocone (L : FiniteData D G k) (hs : L.IsSource) (ht : L.IsTarget)
    (hi : L.IsId) (hc : FiniteData.IsComp D L hs ht) :
    (L.functor D hs ht hi hc).toCatHom ≫ c.ι.app k = G.toCatHom := by
  apply Cat.Hom.ext
  change (L.functor D hs ht hi hc) ⋙ (c.ι.app k).toFunctor = G
  refine Functor.hext (F := (L.functor D hs ht hi hc) ⋙ (c.ι.app k).toFunctor)
    (G := G) (fun X ↦ by
    change (c.ι.app k).toFunctor.obj (L.obj X) = G.obj X
    exact L.obj_cocone X) ?_
  intro X Y f
  apply hom_heq_of_totalArrows_eq
  calc
    _ = TotalArrows.map (c.ι.app k)
        (TotalArrows.map (L.functor D hs ht hi hc).toCatHom ⟨X, Y, f⟩) := by
      rw [TotalArrows.map_map]
      rfl
    _ = TotalArrows.map (c.ι.app k) (L.arr ⟨X, Y, f⟩) :=
      congrArg (TotalArrows.map (c.ι.app k))
        (totalArrows_eq_transport _ (hs ⟨X, Y, f⟩) (ht ⟨X, Y, f⟩))
    _ = _ := L.arr_cocone _

/-- A finite presentation of a functor at one stage. -/
structure FinitePresentation (G : C ⥤ c.pt) (k : J) extends FiniteData D G k where
  /-- Source equations. -/
  source : toFiniteData.IsSource
  /-- Target equations. -/
  target : toFiniteData.IsTarget
  /-- Identity equations. -/
  id : toFiniteData.IsId
  /-- Composition equations. -/
  comp : FiniteData.IsComp D toFiniteData source target

/-- The functor determined by a finite presentation. -/
def FinitePresentation.functor (P : FinitePresentation D G k) : C ⥤ D.obj k :=
  P.toFiniteData.functor D P.source P.target P.id P.comp

omit [IsFiltered J] in
/-- The presented functor composed with the colimit injection is the original functor. -/
lemma FinitePresentation.functor_comp_cocone (P : FinitePresentation D G k) :
    P.functor.toCatHom ≫ c.ι.app k = G.toCatHom :=
  P.toFiniteData.functor_comp_cocone D P.source P.target P.id P.comp


/-- Every functor out of a finite category has a presentation at a filtered-colimit stage. -/
lemma exists_presentation [FinCategory C] (hc : IsColimit c) (G : C ⥤ c.pt) :
    ∃ (k : J), Nonempty (FinitePresentation D G k) := by
  let _ : Finite (Cat.of C) := inferInstanceAs (Finite C)
  let _ : Finite (TotalArrows (Cat.of C)) := inferInstanceAs (Finite (Σ X Y : C, (X ⟶ Y)))
  classical
  cases nonempty_fintype C
  cases nonempty_fintype (TotalArrows (Cat.of C))
  choose j₀ x₀ hx₀ using fun X ↦ exists_obj_of_isColimit D hc (G.obj X)
  choose j₁ a₁ ha₁ using fun a : TotalArrows (Cat.of C) ↦
    exists_arrow_of_isColimit D hc (X := G.obj a.1) (Y := G.obj a.2.1) (G.map a.2.2)
  obtain ⟨k₀, ⟨u⟩⟩ := exists_common_stage (Sum.elim j₀ j₁)
  let u₀ (X : C) : j₀ X ⟶ k₀ := u (Sum.inl X)
  let u₁ (a : TotalArrows (Cat.of C)) : j₁ a ⟶ k₀ := u (Sum.inr a)
  let L₀ : FiniteData D G k₀ :=
    { obj := fun X ↦ (D.map (u₀ X)).toFunctor.obj (x₀ X)
      arr := fun a ↦ TotalArrows.map (D.map (u₁ a)) (a₁ a)
      obj_cocone := fun X ↦ by
        rw [← Cat.Hom.comp_obj, c.w (u₀ X), hx₀]
      arr_cocone := fun a ↦ by
        rw [TotalArrows.map_map, c.w (u₁ a), ha₁]
        rfl }
  obtain ⟨k₁, u₁, hs₁⟩ := FiniteData.exists_source D hc L₀
  let L₁ := L₀.map D u₁
  obtain ⟨k₂, u₂, ht₂⟩ := FiniteData.exists_target D hc L₁
  have hs₂ := FiniteData.map_isSource D u₂ L₁ hs₁
  let L₂ := L₁.map D u₂
  obtain ⟨k₃, u₃, hi₃⟩ := FiniteData.exists_id D hc L₂
  have hs₃ := FiniteData.map_isSource D u₃ L₂ hs₂
  have ht₃ := FiniteData.map_isTarget D u₃ L₂ ht₂
  let L₃ := L₂.map D u₃
  obtain ⟨k₄, u₄, hc₄⟩ := FiniteData.exists_comp D hc L₃ hs₃ ht₃
  let L₄ := L₃.map D u₄
  have hs₄ := FiniteData.map_isSource D u₄ L₃ hs₃
  have ht₄ := FiniteData.map_isTarget D u₄ L₃ ht₃
  have hi₄ := FiniteData.map_isId D u₄ L₃ hi₃
  exact ⟨k₄, ⟨{ toFiniteData := L₄
                source := hs₄
                target := ht₄
                id := hi₄
                comp := hc₄ }⟩⟩

end FiniteData

end CategoryTheory.Cat.FilteredColimitModel

namespace CategoryTheory.Cat

open CategoryTheory Limits FilteredColimitModel

variable {J : Type v} [SmallCategory J] [IsFiltered J] {D : J ⥤ Cat.{v, v}}

/-- Two functors out of a finite category that agree at a filtered colimit agree at a stage. -/
lemma exists_stage_eq_of_finCategory {C : Type v} [SmallCategory C] [FinCategory C]
    {c : Cocone D} (hc : IsColimit c) {j : J} (F₁ F₂ : Cat.of C ⟶ D.obj j)
    (h : F₁ ≫ c.ι.app j = F₂ ≫ c.ι.app j) :
    ∃ (k : J) (u : j ⟶ k), F₁ ≫ D.map u = F₂ ≫ D.map u := by
  let _ : Finite (Cat.of C) := inferInstanceAs (Finite C)
  let _ : Finite (TotalArrows (Cat.of C)) := inferInstanceAs (Finite (Σ X Y : C, (X ⟶ Y)))
  have hobj : ∀ X, (c.ι.app j).toFunctor.obj (F₁.toFunctor.obj X) =
      (c.ι.app j).toFunctor.obj (F₂.toFunctor.obj X) := by
    intro X
    exact congrArg (fun F : Cat.of C ⟶ c.pt ↦ F.toFunctor.obj X) h
  obtain ⟨k₁, u₁, hu₁⟩ := exists_map_forall_obj_eq D hc
    (fun X ↦ F₁.toFunctor.obj X) (fun X ↦ F₂.toFunctor.obj X) hobj
  have harr : ∀ a, TotalArrows.map (c.ι.app k₁)
      (TotalArrows.map (D.map u₁) (TotalArrows.map F₁ a)) =
      TotalArrows.map (c.ι.app k₁) (TotalArrows.map (D.map u₁) (TotalArrows.map F₂ a)) := by
    intro a
    simp only [TotalArrows.map_map]
    simpa only [TotalArrows.map_map, Category.assoc, c.w u₁] using
      congrArg (fun F : Cat.of C ⟶ c.pt ↦ TotalArrows.map F a) h
  obtain ⟨k₂, u₂, hu₂⟩ := exists_map_forall_arrow_eq D hc _ _ harr
  refine ⟨k₂, u₁ ≫ u₂, ?_⟩
  apply Cat.Hom.ext
  refine Functor.hext (F := F₁.toFunctor ⋙ (D.map (u₁ ≫ u₂)).toFunctor)
    (G := F₂.toFunctor ⋙ (D.map (u₁ ≫ u₂)).toFunctor) (fun X ↦ ?_) ?_
  · simpa only [D.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj] using
      congrArg (D.map u₂).toFunctor.obj (hu₁ X)
  · intro X Y f
    apply hom_heq_of_totalArrows_eq
    change TotalArrows.map (F₁ ≫ D.map (u₁ ≫ u₂)) ⟨X, Y, f⟩ =
      TotalArrows.map (F₂ ≫ D.map (u₁ ≫ u₂)) ⟨X, Y, f⟩
    simpa only [TotalArrows.map_map, Category.assoc, D.map_comp] using hu₂ ⟨X, Y, f⟩

/-- A category with finitely many objects and finitely many morphisms is finitely
presentable in `Cat`. -/
theorem isFinitelyPresentable_of_finCategory (C : Type v) [SmallCategory C] [FinCategory C] :
    IsFinitelyPresentable.{v} (Cat.of C) := by
  apply IsCardinalPresentable.mk
  intro J _ _ D c hc
  let _ := isFiltered_of_isCardinalFiltered J Cardinal.aleph0
  constructor
  · intro G
    let _ : FinCategory (Cat.of C) := inferInstanceAs (FinCategory C)
    obtain ⟨k, ⟨P⟩⟩ := FiniteData.exists_presentation D hc G.toFunctor
    refine ⟨k, P.functor.toCatHom, ?_⟩
    exact P.functor_comp_cocone
  · intro j F₁ F₂ h
    exact exists_stage_eq_of_finCategory hc F₁ F₂ h

end CategoryTheory.Cat
