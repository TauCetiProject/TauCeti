/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Category.Cat.FilteredColimitUniversal

/-!
# Object and morphism computations for filtered colimits in `Cat`

We transport the concrete quotient computation along the unique isomorphism
between two filtered-colimit cocones. The statements use total arrows, so no
transport along equalities of source or target objects is hidden.
-/

@[expose] public section

noncomputable section

universe v

namespace CategoryTheory.Cat.FilteredColimitModel

open CategoryTheory Limits

variable {J : Type v} [SmallCategory J] [IsFiltered J] (D : J ⥤ Cat.{v, v})

/-- The isomorphism from the concrete model to any other filtered-colimit cocone. -/
noncomputable def colimitIso {c : Cocone D} (hc : IsColimit c) : (cocone D).pt ≅ c.pt :=
  (isColimit D).coconePointUniqueUpToIso hc

/-- The inverse-then-forward object identity of the comparison isomorphism. -/
lemma colimitIso_inv_hom_obj {c : Cocone D} (hc : IsColimit c) (X : c.pt) :
    (colimitIso D hc).hom.toFunctor.obj ((colimitIso D hc).inv.toFunctor.obj X) = X :=
  congrArg (fun F : c.pt ⟶ c.pt ↦ F.toFunctor.obj X) (colimitIso D hc).inv_hom_id

/-- The forward-then-inverse object identity of the comparison isomorphism. -/
lemma colimitIso_hom_inv_obj {c : Cocone D} (hc : IsColimit c) (X : (cocone D).pt) :
    (colimitIso D hc).inv.toFunctor.obj ((colimitIso D hc).hom.toFunctor.obj X) = X :=
  congrArg (fun F : (cocone D).pt ⟶ (cocone D).pt ↦ F.toFunctor.obj X)
    (colimitIso D hc).hom_inv_id

/-- The inverse-then-forward total-arrow identity of the comparison isomorphism. -/
lemma colimitIso_inv_hom_total {c : Cocone D} (hc : IsColimit c) (a : TotalArrows c.pt) :
    TotalArrows.map (colimitIso D hc).hom (TotalArrows.map (colimitIso D hc).inv a) = a := by
  rw [TotalArrows.map_map]
  exact congrArg (fun F : c.pt ⟶ c.pt ↦ TotalArrows.map F a) (colimitIso D hc).inv_hom_id

/-- The forward-then-inverse total-arrow identity of the comparison isomorphism. -/
lemma colimitIso_hom_inv_total {c : Cocone D} (hc : IsColimit c)
    (a : TotalArrows (cocone D).pt) :
    TotalArrows.map (colimitIso D hc).inv (TotalArrows.map (colimitIso D hc).hom a) = a := by
  rw [TotalArrows.map_map]
  exact congrArg (fun F : (cocone D).pt ⟶ (cocone D).pt ↦ TotalArrows.map F a)
    (colimitIso D hc).hom_inv_id

/-- Every object of a filtered colimit is represented at a stage. -/
lemma exists_obj_of_isColimit {c : Cocone D} (hc : IsColimit c) (X : c.pt) :
    ∃ (j : J) (x : D.obj j), (c.ι.app j).toFunctor.obj x = X := by
  obtain ⟨j, x, hx⟩ := (D ⋙ Cat.objects).ιColimitType_jointly_surjective
    ((colimitIso D hc).inv.toFunctor.obj X)
  change D.obj j at x
  refine ⟨j, x, ?_⟩
  have hj := (isColimit D).comp_coconePointUniqueUpToIso_hom hc j
  have hj' := congrArg (fun F : D.obj j ⟶ c.pt ↦ F.toFunctor.obj x) hj
  rw [← hj']
  change (colimitIso D hc).hom.toFunctor.obj ((D ⋙ Cat.objects).ιColimitType j x) = X
  rw [hx]
  exact colimitIso_inv_hom_obj D hc X

/-- Equality of objects in a filtered colimit is detected at a later stage. -/
lemma exists_stage_eq_of_obj_eq {c : Cocone D} (hc : IsColimit c)
    {i j : J} {x : D.obj i} {y : D.obj j}
    (h : (c.ι.app i).toFunctor.obj x = (c.ι.app j).toFunctor.obj y) :
    ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k),
      (D.map u).toFunctor.obj x = (D.map v).toFunctor.obj y := by
  have hi := (isColimit D).comp_coconePointUniqueUpToIso_hom hc i
  have hj := (isColimit D).comp_coconePointUniqueUpToIso_hom hc j
  have hi' : (colimitIso D hc).inv.toFunctor.obj ((c.ι.app i).toFunctor.obj x) = objι D i x := by
    rw [← hi]
    exact colimitIso_hom_inv_obj D hc (objι D i x)
  have hj' : (colimitIso D hc).inv.toFunctor.obj ((c.ι.app j).toFunctor.obj y) = objι D j y := by
    rw [← hj]
    exact colimitIso_hom_inv_obj D hc (objι D j y)
  apply exists_stage_eq_of_objι_eq D
  exact hi'.symm.trans ((congrArg (colimitIso D hc).inv.toFunctor.obj h).trans hj')

/-- Every arrow of a filtered colimit is represented by a total arrow at a stage. -/
lemma exists_arrow_of_isColimit {c : Cocone D} (hc : IsColimit c)
    {X Y : c.pt} (f : X ⟶ Y) :
    ∃ (j : J) (a : TotalArrows (D.obj j)),
      TotalArrows.map (c.ι.app j) a = ⟨X, Y, f⟩ := by
  let f' : Hom D ((colimitIso D hc).inv.toFunctor.obj X)
      ((colimitIso D hc).inv.toFunctor.obj Y) := (colimitIso D hc).inv.toFunctor.map f
  let r := rep D f'
  refine ⟨r.j, r.mor, ?_⟩
  have hj := (isColimit D).comp_coconePointUniqueUpToIso_hom hc r.j
  change (cocone D).ι.app r.j ≫ (colimitIso D hc).hom = c.ι.app r.j at hj
  calc
    _ = TotalArrows.map (colimitIso D hc).hom (modelTotal D (stageHom D r.j r.mor)) := by
      change TotalArrows.map (c.ι.app r.j) r.mor =
        TotalArrows.map (colimitIso D hc).hom (TotalArrows.map ((cocone D).ι.app r.j) r.mor)
      rw [TotalArrows.map_map, hj]
    _ = TotalArrows.map (colimitIso D hc).hom (modelTotal D f') :=
      congrArg (TotalArrows.map (colimitIso D hc).hom) (modelTotal_eq_of_arr_eq D r.eq)
    _ = _ := colimitIso_inv_hom_total D hc ⟨X, Y, f⟩

/-- Equality of total arrows in a filtered colimit is detected at a later stage. -/
lemma exists_stage_eq_of_arrow_eq {c : Cocone D} (hc : IsColimit c)
    {i j : J} {a : TotalArrows (D.obj i)} {b : TotalArrows (D.obj j)}
    (h : TotalArrows.map (c.ι.app i) a = TotalArrows.map (c.ι.app j) b) :
    ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k),
      TotalArrows.map (D.map u) a = TotalArrows.map (D.map v) b := by
  have hi := (isColimit D).comp_coconePointUniqueUpToIso_hom hc i
  have hj := (isColimit D).comp_coconePointUniqueUpToIso_hom hc j
  have hi' : TotalArrows.map (colimitIso D hc).inv (TotalArrows.map (c.ι.app i) a) =
      modelTotal D (stageHom D i a) := by
    rw [← hi, ← TotalArrows.map_map]
    exact colimitIso_hom_inv_total D hc (modelTotal D (stageHom D i a))
  have hj' : TotalArrows.map (colimitIso D hc).inv (TotalArrows.map (c.ι.app j) b) =
      modelTotal D (stageHom D j b) := by
    rw [← hj, ← TotalArrows.map_map]
    exact colimitIso_hom_inv_total D hc (modelTotal D (stageHom D j b))
  have hab : modelTotal D (stageHom D i a) = modelTotal D (stageHom D j b) :=
    hi'.symm.trans ((congrArg (TotalArrows.map (colimitIso D hc).inv) h).trans hj')
  apply exists_stage_eq_of_arrι_eq D
  exact congrArg (fun z : Σ X Y : Obj D, Hom D X Y ↦ z.2.2.val) hab

end CategoryTheory.Cat.FilteredColimitModel
