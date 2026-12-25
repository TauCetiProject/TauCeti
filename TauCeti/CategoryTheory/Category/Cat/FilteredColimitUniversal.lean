/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Cat.FilteredColimit

/-!
# The universal property of the concrete filtered-colimit model

We construct the cocone of a filtered diagram of categories with point the
object/morphism quotient model, and prove its universal property directly on
stage representatives.
-/

@[expose] public section

noncomputable section

universe v

namespace CategoryTheory.Cat

/-- Transporting a total morphism to prescribed endpoints recovers it. -/
lemma totalArrows_eq_transport {C : Cat.{v, v}} {X Y : C} (a : TotalArrows C)
    (hs : a.1 = X) (ht : a.2.1 = Y) :
    (⟨X, Y, eqToHom hs.symm ≫ a.2.2 ≫ eqToHom ht⟩ : TotalArrows C) = a := by
  rcases a with ⟨A, B, g⟩
  dsimp only at hs ht
  subst A
  subst B
  simp

/-- Two ordinary morphisms with the same endpoints are equal when their total arrows are. -/
lemma totalArrows_hom_ext {C : Cat.{v, v}} {X Y : C} {f g : X ⟶ Y}
    (h : (⟨X, Y, f⟩ : TotalArrows C) = ⟨X, Y, g⟩) : f = g := by
  cases h
  rfl

/-- Equality of total arrows gives heterogeneous equality of their morphisms. -/
lemma hom_heq_of_totalArrows_eq {C : Cat.{v, v}} {X Y X' Y' : C}
    {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : (⟨X, Y, f⟩ : TotalArrows C) = ⟨X', Y', g⟩) : HEq f g := by
  cases h
  rfl

/-- Transporting the two factors of a composite computes its total arrow. -/
lemma totalArrows_comp_transport {C : Cat.{v, v}} {X Y Z : C}
    (a b : TotalArrows C) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : (⟨X, Y, f⟩ : TotalArrows C) = a) (hg : (⟨Y, Z, g⟩ : TotalArrows C) = b) :
    (⟨X, Z, f ≫ g⟩ : TotalArrows C) =
      TotalArrows.comp (f := a) (g := b)
        (((congrArg (fun z : TotalArrows C ↦ z.2.1) hf).symm).trans
          (congrArg (fun z : TotalArrows C ↦ z.1) hg)) := by
  subst a
  subst b
  simp [TotalArrows.comp]

end CategoryTheory.Cat

namespace CategoryTheory.Cat.FilteredColimitModel

open CategoryTheory Limits

variable {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ Cat.{v, v})

omit [IsFiltered J] in
/-- Equality of unlabelled morphisms gives heterogeneous equality with any endpoints. -/
lemma hom_heq_of_arr_eq {X Y X' Y' : Obj D} {f : Hom D X Y} {g : Hom D X' Y'}
    (h : f.val = g.val) : HEq f g := by
  have hX : X = X' := f.property.1.symm.trans (h ▸ g.property.1)
  have hY : Y = Y' := f.property.2.symm.trans (h ▸ g.property.2)
  subst X'
  subst Y'
  exact heq_of_eq (Subtype.ext h)

/-- A morphism represented at one stage, with its stage source and target. -/
def stageHom (j : J) (f : TotalArrows (D.obj j)) :
    Hom D (objι D j f.1) (objι D j f.2.1) :=
  ⟨arrι D j f, rfl, rfl⟩

/-- Composition data for two morphisms already living at the same stage. -/
def stageCompData {j : J} {X Y Z : D.obj j} (f : X ⟶ Y) (g : Y ⟶ Z) :
    CompData D (stageHom D j ⟨X, Y, f⟩) (stageHom D j ⟨Y, Z, g⟩) where
  left := ⟨j, ⟨X, Y, f⟩, rfl⟩
  right := ⟨j, ⟨Y, Z, g⟩, rfl⟩
  k := j
  u := 𝟙 j
  v := 𝟙 j
  mid := rfl

/-- The stage functor into the concrete filtered-colimit model. -/
def stageFunctor (j : J) : D.obj j ⥤ Obj D where
  obj := objι D j
  map f := stageHom D j ⟨_, _, f⟩
  map_id X := (id_eq D (⟨j, X, rfl⟩ : ObjRep D (objι D j X))).symm
  map_comp {X Y Z} f g := by
    let c := stageCompData D f g
    change stageHom D j ⟨X, Z, f ≫ g⟩ =
      comp D (stageHom D j ⟨X, Y, f⟩) (stageHom D j ⟨Y, Z, g⟩)
    rw [comp_eq D c]
    symm
    apply Subtype.ext
    change arrι D j c.arrow = arrι D j ⟨X, Z, f ≫ g⟩
    congr 1
    have hl : c.leftMap = ⟨X, Y, f⟩ := TotalArrows.map_id_stage D j _
    have hr : c.rightMap = ⟨Y, Z, g⟩ := TotalArrows.map_id_stage D j _
    have e₁ : c.arrow = TotalArrows.comp (f := ⟨X, Y, f⟩) (g := ⟨Y, Z, g⟩)
        (show Y = Y from rfl) :=
      TotalArrows.comp_congr (h := c.mid) hl hr
    have e₂ : TotalArrows.comp (f := ⟨X, Y, f⟩) (g := ⟨Y, Z, g⟩)
        (show Y = Y from rfl) = ⟨X, Z, f ≫ g⟩ := by
      simp [TotalArrows.comp]
    exact e₁.trans e₂

/-- The concrete filtered-colimit cocone. -/
noncomputable def cocone : Cocone D where
  pt := Cat.of (Obj D)
  ι.app j := (stageFunctor D j).toCatHom
  ι.naturality {i j} f := by
    apply Cat.Hom.ext
    change (D.map f).toFunctor ⋙ stageFunctor D j = stageFunctor D i
    apply Functor.hext (fun X ↦ objι_map D f X)
    intro X Y g
    apply hom_heq_of_arr_eq
    exact arrι_map D f ⟨X, Y, g⟩

/-- The cocone of objects induced by any cocone of categories. -/
def objCocone (s : Cocone D) : (D ⋙ Cat.objects).CoconeTypes where
  pt := s.pt
  ι j := (s.ι.app j).toFunctor.obj
  ι_naturality f := by
    funext X
    change (s.ι.app _).toFunctor.obj ((D.map f).toFunctor.obj X) = _
    exact congrArg (fun F ↦ F.toFunctor.obj X) (s.w f)

/-- The cocone of total morphisms induced by any cocone of categories. -/
def arrCocone (s : Cocone D) : (D ⋙ totalArrowsFunctor).CoconeTypes where
  pt := TotalArrows s.pt
  ι j := TotalArrows.map (s.ι.app j)
  ι_naturality f := by
    funext a
    change TotalArrows (D.obj _) at a
    change TotalArrows.map _ (TotalArrows.map (D.map f) a) = _
    rw [TotalArrows.map_map, s.w f]

/-- The object map out of the concrete model induced by a cocone. -/
def descObj (s : Cocone D) : Obj D → s.pt :=
  (D ⋙ Cat.objects).descColimitType (objCocone D s)

/-- The total-morphism map out of the concrete model induced by a cocone. -/
def descArr (s : Cocone D) : Arr D → TotalArrows s.pt :=
  (D ⋙ totalArrowsFunctor).descColimitType (arrCocone D s)

omit [IsFiltered J] in
@[simp] lemma descObj_objι (s : Cocone D) (j : J) (X : D.obj j) :
    descObj D s (objι D j X) = (s.ι.app j).toFunctor.obj X := rfl

omit [IsFiltered J] in
@[simp] lemma descArr_arrι (s : Cocone D) (j : J) (f : TotalArrows (D.obj j)) :
    descArr D s (arrι D j f) = TotalArrows.map (s.ι.app j) f := rfl

omit [IsFiltered J] in
/-- The induced total-morphism map is compatible with sources. -/
lemma descArr_source (s : Cocone D) (f : Arr D) :
    (descArr D s f).1 = descObj D s (source D f) := by
  obtain ⟨j, g, h⟩ := (D ⋙ totalArrowsFunctor).ιColimitType_jointly_surjective f
  calc
    (descArr D s f).1 = (descArr D s (arrι D j g)).1 :=
      congrArg (fun a ↦ (descArr D s a).1) h.symm
    _ = descObj D s (source D (arrι D j g)) := rfl
    _ = descObj D s (source D f) :=
      congrArg (descObj D s) (congrArg (source D) h)

omit [IsFiltered J] in
/-- The induced total-morphism map is compatible with targets. -/
lemma descArr_target (s : Cocone D) (f : Arr D) :
    (descArr D s f).2.1 = descObj D s (target D f) := by
  obtain ⟨j, g, h⟩ := (D ⋙ totalArrowsFunctor).ιColimitType_jointly_surjective f
  calc
    (descArr D s f).2.1 = (descArr D s (arrι D j g)).2.1 :=
      congrArg (fun a ↦ (descArr D s a).2.1) h.symm
    _ = descObj D s (target D (arrι D j g)) := rfl
    _ = descObj D s (target D f) :=
      congrArg (descObj D s) (congrArg (target D) h)
omit [IsFiltered J] in
/-- The source equation for a morphism with prescribed endpoints. -/
lemma descArr_source_hom (s : Cocone D) {X Y : Obj D} (f : Hom D X Y) :
    (descArr D s f.val).1 = descObj D s X :=
  (descArr_source D s f.val).trans (congrArg (descObj D s) f.property.1)

omit [IsFiltered J] in
/-- The target equation for a morphism with prescribed endpoints. -/
lemma descArr_target_hom (s : Cocone D) {X Y : Obj D} (f : Hom D X Y) :
    (descArr D s f.val).2.1 = descObj D s Y :=
  (descArr_target D s f.val).trans (congrArg (descObj D s) f.property.2)

/-- The map on morphisms induced by a cocone, transported to the computed endpoints. -/
def descMap (s : Cocone D) {X Y : Obj D} (f : Hom D X Y) :
    descObj D s X ⟶ descObj D s Y :=
  eqToHom (descArr_source_hom D s f).symm ≫ (descArr D s f.val).2.2 ≫
    eqToHom (descArr_target_hom D s f)

omit [IsFiltered J] in
/-- The induced morphism has the same total-arrow representative as the input. -/
lemma descMap_total (s : Cocone D) {X Y : Obj D} (f : Hom D X Y) :
    (⟨descObj D s X, descObj D s Y, descMap D s f⟩ : TotalArrows s.pt) =
      descArr D s f.val :=
  totalArrows_eq_transport (descArr D s f.val) (descArr_source_hom D s f)
    (descArr_target_hom D s f)

omit [IsFiltered J] in
/-- The induced map preserves the first factor of a composition datum. -/
lemma descArr_leftMap (s : Cocone D) {X Y Z : Obj D} {f : Hom D X Y} {g : Hom D Y Z}
    (c : CompData D f g) :
    descArr D s f.val = TotalArrows.map (s.ι.app c.k) c.leftMap := by
  rw [← c.left.eq]
  change TotalArrows.map (s.ι.app c.left.j) c.left.mor =
    TotalArrows.map (s.ι.app c.k) (TotalArrows.map (D.map c.u) c.left.mor)
  rw [TotalArrows.map_map, s.w c.u]

omit [IsFiltered J] in
/-- The induced map preserves the second factor of a composition datum. -/
lemma descArr_rightMap (s : Cocone D) {X Y Z : Obj D} {f : Hom D X Y} {g : Hom D Y Z}
    (c : CompData D f g) :
    descArr D s g.val = TotalArrows.map (s.ι.app c.k) c.rightMap := by
  rw [← c.right.eq]
  change TotalArrows.map (s.ι.app c.right.j) c.right.mor =
    TotalArrows.map (s.ι.app c.k) (TotalArrows.map (D.map c.v) c.right.mor)
  rw [TotalArrows.map_map, s.w c.v]

omit [IsFiltered J] in
/-- The induced map preserves a stage-level composite. -/
lemma descArr_comp_arrow (s : Cocone D) {X Y Z : Obj D} {f : Hom D X Y} {g : Hom D Y Z}
    (c : CompData D f g) :
    TotalArrows.comp (f := descArr D s f.val) (g := descArr D s g.val)
      ((descArr_target_hom D s f).trans (descArr_source_hom D s g).symm) =
        TotalArrows.map (s.ι.app c.k) c.arrow := by
  apply (TotalArrows.comp_congr (descArr_leftMap D s c) (descArr_rightMap D s c)).trans
  exact (TotalArrows.map_comp (s.ι.app c.k) c.mid).symm

omit [IsFiltered J] in
/-- The total arrow of a composite of induced morphisms. -/
lemma descMap_comp_total (s : Cocone D) {X Y Z : Obj D} (f : Hom D X Y) (g : Hom D Y Z) :
    (⟨descObj D s X, descObj D s Z, descMap D s f ≫ descMap D s g⟩ : TotalArrows s.pt) =
      TotalArrows.comp (f := descArr D s f.val) (g := descArr D s g.val)
        ((descArr_target_hom D s f).trans (descArr_source_hom D s g).symm) :=
  totalArrows_comp_transport _ _ _ _ (descMap_total D s f) (descMap_total D s g)

/-- The functor out of the concrete model induced by a cocone. -/
def descFunctor (s : Cocone D) : Obj D ⥤ s.pt where
  obj := descObj D s
  map := descMap D s
  map_id X := by
    -- Expose the identity law of the induced functor on total arrows.
    change descMap D s (id D X) = 𝟙 (descObj D s X)
    let r := objectRep D X
    rw [id_eq D r]
    apply totalArrows_hom_ext
    calc
      _ = descArr D s r.idHom.val := descMap_total D s r.idHom
      _ = TotalArrows.id ((s.ι.app r.j).toFunctor.obj r.obj) := TotalArrows.map_id _ _
      _ = TotalArrows.id (descObj D s X) := congrArg TotalArrows.id
        ((descObj_objι D s r.j r.obj).symm.trans (congrArg (descObj D s) r.eq))
  map_comp {X Y Z} f g := by
    -- Expose the composition law of the induced functor on total arrows.
    change descMap D s (comp D f g) = descMap D s f ≫ descMap D s g
    let c := compData D f g
    rw [comp_eq D c]
    apply totalArrows_hom_ext
    calc
      _ = descArr D s c.hom.val := descMap_total D s c.hom
      _ = TotalArrows.map (s.ι.app c.k) c.arrow := rfl
      _ = TotalArrows.comp (f := descArr D s f.val) (g := descArr D s g.val)
          ((descArr_target_hom D s f).trans (descArr_source_hom D s g).symm) :=
        (descArr_comp_arrow D s c).symm
      _ = _ := (descMap_comp_total D s f g).symm

/-- The cocone morphism induced by a cocone. -/
def desc (s : Cocone D) : (cocone D).pt ⟶ s.pt := (descFunctor D s).toCatHom

/-- The induced cocone morphism restricts to the given stage functor. -/
lemma stage_comp_desc (s : Cocone D) (j : J) :
    (cocone D).ι.app j ≫ desc D s = s.ι.app j := by
  apply Cat.Hom.ext
  change stageFunctor D j ⋙ descFunctor D s = (s.ι.app j).toFunctor
  refine Functor.hext (F := stageFunctor D j ⋙ descFunctor D s)
    (G := (s.ι.app j).toFunctor) (fun X ↦ rfl) ?_
  intro X Y f
  apply heq_of_eq
  apply totalArrows_hom_ext
  change _ = TotalArrows.map (s.ι.app j) ⟨X, Y, f⟩
  exact descMap_total D s (stageHom D j ⟨X, Y, f⟩)

/-- A morphism of the concrete model as a total arrow of its underlying category. -/
def modelTotal {X Y : Obj D} (f : Hom D X Y) : TotalArrows (Cat.of (Obj D)) := ⟨X, Y, f⟩

/-- Equality of unlabelled stage arrows gives equality of total arrows in the model. -/
lemma modelTotal_eq_of_arr_eq {X Y X' Y' : Obj D} {f : Hom D X Y} {g : Hom D X' Y'}
    (h : f.val = g.val) : modelTotal D f = modelTotal D g := by
  have hX : X = X' := f.property.1.symm.trans (h ▸ g.property.1)
  have hY : Y = Y' := f.property.2.symm.trans (h ▸ g.property.2)
  subst X'
  subst Y'
  congr 1
  exact Subtype.ext h

/-- The induced cocone morphism is the unique one restricting to every stage. -/
lemma desc_unique (s : Cocone D) (m : (cocone D).pt ⟶ s.pt)
    (hm : ∀ j, (cocone D).ι.app j ≫ m = s.ι.app j) : m = desc D s := by
  apply Cat.Hom.ext
  have hobj : ∀ X, m.toFunctor.obj X = (descFunctor D s).obj X := by
    intro X
    obtain ⟨j, X, rfl⟩ := (D ⋙ Cat.objects).ιColimitType_jointly_surjective X
    exact congrArg (fun F : D.obj j ⟶ s.pt ↦ F.toFunctor.obj X) (hm j)
  refine Functor.hext (F := m.toFunctor) (G := descFunctor D s) hobj ?_
  intro X Y f
  apply hom_heq_of_totalArrows_eq
  let r := rep D f
  calc
    _ = TotalArrows.map m (modelTotal D f) := rfl
    _ = TotalArrows.map m (modelTotal D (stageHom D r.j r.mor)) :=
      congrArg (TotalArrows.map m) (modelTotal_eq_of_arr_eq D r.eq.symm)
    _ = TotalArrows.map ((cocone D).ι.app r.j ≫ m) r.mor := by
      change TotalArrows.map m (TotalArrows.map ((cocone D).ι.app r.j) r.mor) = _
      exact TotalArrows.map_map ((cocone D).ι.app r.j) m r.mor
    _ = TotalArrows.map (s.ι.app r.j) r.mor :=
      congrArg (fun F : D.obj r.j ⟶ s.pt ↦ TotalArrows.map F r.mor) (hm r.j)
    _ = TotalArrows.map (desc D s) (modelTotal D (stageHom D r.j r.mor)) :=
      (descMap_total D s (stageHom D r.j r.mor)).symm
    _ = TotalArrows.map (desc D s) (modelTotal D f) :=
      congrArg (TotalArrows.map (desc D s)) (modelTotal_eq_of_arr_eq D r.eq)
    _ = _ := rfl

/-- The concrete object/morphism quotient is a filtered colimit in `Cat`. -/
noncomputable def isColimit : IsColimit (cocone D) where
  desc := desc D
  fac := stage_comp_desc D
  uniq := desc_unique D

end CategoryTheory.Cat.FilteredColimitModel
