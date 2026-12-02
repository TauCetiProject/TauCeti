/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# Coends over essentially small categories

A coend can be computed after restricting both arguments to a small model. This allows coends
in a target category with small colimits even when the indexing category has a larger object
universe. The comparison `CategoryTheory.Functor.coendWhiskerEquivalenceIso` identifies the coend
of the restricted diagram with the coend of the original one.
-/

public section

open Opposite

namespace CategoryTheory.Limits

universe w

variable {J K D : Type*} [Category* J] [Category* K] [Category* D]

namespace Cowedge

/-- Restrict a cowedge along a functor in both arguments of its diagram. -/
abbrev whisker {F : Jᵒᵖ ⥤ J ⥤ D} (c : Cowedge F) (H : K ⥤ J) :
    Cowedge ((((Functor.whiskeringLeft₂ D).obj H.op).obj H).obj F) :=
  Cowedge.mk c.pt (fun k ↦ c.π (H.obj k)) fun _ _ f ↦ c.condition (H.map f)

@[simp]
lemma whisker_π {F : Jᵒᵖ ⥤ J ⥤ D} (c : Cowedge F) (H : K ⥤ J) (k : K) :
    (c.whisker H).π k = c.π (H.obj k) :=
  (rfl)

variable {F : Jᵒᵖ ⥤ J ⥤ D} {e : K ≌ J}

/-- The cowedge relation for a diagram restricted in both arguments along a functor. -/
lemma condition_whiskeringLeft₂ {H : K ⥤ J}
    (c : Cowedge ((((Functor.whiskeringLeft₂ D).obj H.op).obj H).obj F))
    {i j : K} (f : i ⟶ j) :
    (F.map (H.map f).op).app (H.obj i) ≫ c.π i =
      (F.obj (op (H.obj j))).map (H.map f) ≫ c.π j :=
  c.condition f

/-- Extend a cowedge on the restriction along an equivalence to the original diagram,
using the same vertex. The vertex is definitionally preserved so that the legs have the
same codomain. -/
@[expose] def ofWhiskerEquivalence (c : Cowedge ((((Functor.whiskeringLeft₂ D).obj
    e.functor.op).obj e.functor).obj F)) : Cowedge F :=
  Cowedge.mk c.pt
    (fun j ↦ (F.map (e.counit.app j).op).app j ≫ (F.obj (op (e.functor.obj (e.inverse.obj j)))).map
      (e.counitInv.app j) ≫ c.π (e.inverse.obj j)) (fun i j f ↦ by
    have naturality := (F.map (e.functor.map (e.inverse.map f)).op).naturality (e.counitInv.app i)
    have naturality' := (F.map (e.counit.app j).op).naturality f
    simp only [Functor.id_obj, Functor.comp_obj] at naturality naturality'
    let T := F.obj (op (e.functor.obj (e.inverse.obj j)))
    calc (F.map f.op).app i ≫ (F.map (e.counit.app i).op).app i ≫
          (F.obj (op (e.functor.obj (e.inverse.obj i)))).map (e.counitInv.app i) ≫
            c.π (e.inverse.obj i)
      _ = (F.map (e.counit.app j).op).app i ≫
          (F.map (e.functor.map (e.inverse.map f)).op).app i ≫
            (F.obj (op (e.functor.obj (e.inverse.obj i)))).map (e.counitInv.app i) ≫
              c.π (e.inverse.obj i) := by
        -- Naturality of the counit in the contravariant variable.
        rw [← NatTrans.comp_app_assoc, ← F.map_comp, ← op_comp, ← e.counit_naturality f]
        simp only [op_comp, F.map_comp, NatTrans.comp_app, Category.assoc]
      _ = (F.map (e.counit.app j).op).app i ≫ T.map (e.counitInv.app i) ≫
          (F.map (e.functor.map (e.inverse.map f)).op).app (e.functor.obj (e.inverse.obj i)) ≫
            c.π (e.inverse.obj i) := by
        rw [← (reassoc_of% naturality) (c.π (e.inverse.obj i))]
      _ = (F.map (e.counit.app j).op).app i ≫ T.map (e.counitInv.app i) ≫
          T.map (e.functor.map (e.inverse.map f)) ≫ c.π (e.inverse.obj j) := by
        -- The cowedge relation of the restricted diagram.
        rw [condition_whiskeringLeft₂ (H := e.functor) c (e.inverse.map f)]
      _ = (F.map (e.counit.app j).op).app i ≫ T.map f ≫ T.map (e.counitInv.app j) ≫
          c.π (e.inverse.obj j) := by
        -- Naturality of the inverse counit in the covariant variable.
        rw [← T.map_comp_assoc (e.counitInv.app i) (e.functor.map (e.inverse.map f))
          (c.π (e.inverse.obj j)), e.counitInv_naturality f,
          T.map_comp_assoc f (e.counitInv.app j) (c.π (e.inverse.obj j))]
      _ = _ := ((reassoc_of% naturality') (_ ≫ c.π (e.inverse.obj j))).symm)

@[simp]
lemma ofWhiskerEquivalence_pt (c : Cowedge ((((Functor.whiskeringLeft₂ D).obj
    e.functor.op).obj e.functor).obj F)) : c.ofWhiskerEquivalence.pt = c.pt :=
  (rfl)

/-- The extended leg at `j` is obtained by applying the counit to the two diagram variables. -/
lemma ofWhiskerEquivalence_π (c : Cowedge ((((Functor.whiskeringLeft₂ D).obj
    e.functor.op).obj e.functor).obj F)) (j : J) :
    c.ofWhiskerEquivalence.π j =
      (F.map (e.counit.app j).op).app j ≫ (F.obj (op (e.functor.obj (e.inverse.obj j)))).map
        (e.counitInv.app j) ≫ c.π (e.inverse.obj j) :=
  (rfl)

/-- Extending the restriction of a cowedge along an equivalence recovers its legs. -/
@[simp]
lemma ofWhiskerEquivalence_whisker_π (c : Cowedge F) (j : J) :
    ((c.whisker e.functor).ofWhiskerEquivalence (e := e)).π j = c.π j := by
  have naturality := (F.map (e.counit.app j).op).naturality (e.counitInv.app j)
  have h := c.condition (e.counit.app j)
  simp only [Functor.id_obj, Functor.comp_obj] at naturality
  simp only [Functor.id_obj, Functor.comp_obj] at h
  have h' : (F.map (e.counit.app j).op).app (e.functor.obj (e.inverse.obj j)) ≫
        (c.whisker e.functor).π (e.inverse.obj j) = (F.obj (op j)).map (e.counit.app j) ≫ c.π j :=
    (congrArg (_ ≫ ·) (whisker_π c e.functor (e.inverse.obj j))).trans h
  rw [ofWhiskerEquivalence_π (e := e),
    ← (reassoc_of% naturality) ((c.whisker e.functor).π (e.inverse.obj j)), h']
  exact (e.counitIso.app j).inv_hom_id_map_assoc (F.obj (op j)) (c.π j)

/-- On the image of the equivalence, the extended legs are the original legs. -/
@[simp]
lemma ofWhiskerEquivalence_π_obj (c : Cowedge ((((Functor.whiskeringLeft₂ D).obj
    e.functor.op).obj e.functor).obj F)) (k : K) :
    c.ofWhiskerEquivalence.π (e.functor.obj k) = c.π k := by
  have naturality := (F.map (e.functor.map (e.unitInv.app k)).op).naturality
    (e.counitInv.app (e.functor.obj k))
  simp only [Functor.id_obj, Functor.comp_obj] at naturality
  have h := condition_whiskeringLeft₂ (H := e.functor) c (e.unitInv.app k)
  simp only [Functor.id_obj, Functor.comp_obj] at h
  rw [ofWhiskerEquivalence_π (e := e), e.counit_app_functor,
    ← (reassoc_of% naturality) (c.π (e.inverse.obj (e.functor.obj k))),
    h, ← e.counit_app_functor]
  exact (e.counitIso.app (e.functor.obj k)).inv_hom_id_map_assoc
    (F.obj (op (e.functor.obj k))) (c.π k)

/-- A colimiting cowedge stays colimiting when extended along the equivalence. -/
def isColimitOfWhiskerEquivalence (c : Cowedge ((((Functor.whiskeringLeft₂ D).obj
    e.functor.op).obj e.functor).obj F)) (hc : IsColimit c) :
    IsColimit c.ofWhiskerEquivalence := by
  have fac (s : Cowedge F) (j : J) :
      c.ofWhiskerEquivalence.π j ≫ hc.desc (s.whisker e.functor) = s.π j := by
    have h : c.π (e.inverse.obj j) ≫ hc.desc (s.whisker e.functor) =
        (s.whisker e.functor).π (e.inverse.obj j) :=
      hc.fac (s.whisker e.functor) (.right (e.inverse.obj j))
    rw [ofWhiskerEquivalence_π (e := e)]
    refine (Category.assoc _ _ _).trans ?_
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h)) |>.trans ?_
    exact ofWhiskerEquivalence_whisker_π (e := e) s j
  refine Multicofork.IsColimit.mk _ (fun s ↦ hc.desc (Cowedge.whisker s e.functor)) fac ?_
  intro s m hm
  apply Cowedge.IsColimit.hom_ext hc
  intro k
  rw [← ofWhiskerEquivalence_π_obj (e := e) c k]
  exact (hm (e.functor.obj k)).trans (fac s (e.functor.obj k)).symm

end Cowedge

/-- A colimiting cowedge for the restriction along an equivalence gives a colimiting cowedge
for the original diagram. -/
theorem hasCoend_of_equivalence (F : Jᵒᵖ ⥤ J ⥤ D) (e : K ≌ J)
    [HasCoend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F)] :
    HasCoend F :=
  ⟨⟨_, Cowedge.isColimitOfWhiskerEquivalence (e := e) _ (colimit.isColimit _)⟩⟩

/-- A bifunctor on an essentially small category has a coend in a category with colimits
in the universe of the small model. -/
theorem hasCoend_of_essentiallySmall [EssentiallySmall.{w} J] [HasColimitsOfSize.{w, w} D]
    (F : Jᵒᵖ ⥤ J ⥤ D) : HasCoend F :=
  hasCoend_of_equivalence F (equivSmallModel.{w} J).symm

end CategoryTheory.Limits

namespace CategoryTheory.Functor

open Limits

variable {J K D : Type*} [Category* J] [Category* K] [Category* D]

/-- The coend of the restriction of a diagram along an equivalence in both arguments is the coend
of the original diagram. -/
noncomputable def coendWhiskerEquivalenceIso (F : Jᵒᵖ ⥤ J ⥤ D) (e : K ≌ J)
    [HasCoend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F)]
    [HasCoend F] :
    coend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F) ≅ coend F :=
  (Cowedge.isColimitOfWhiskerEquivalence (e := e) _
    (colimit.isColimit _)).coconePointUniqueUpToIso (colimit.isColimit _)

/-- The comparison of coends along an equivalence sends the leg at `k` to the leg at the image
of `k`. -/
@[reassoc (attr := simp)]
lemma ι_coendWhiskerEquivalenceIso_hom (F : Jᵒᵖ ⥤ J ⥤ D) (e : K ≌ J)
    [HasCoend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F)]
    [HasCoend F] (k : K) :
    coend.ι _ k ≫ (F.coendWhiskerEquivalenceIso e).hom = coend.ι F (e.functor.obj k) := by
  -- On the image of `e`, the extended legs of the colimit cowedge are its original legs.
  refine (congrArg (· ≫ (F.coendWhiskerEquivalenceIso e).hom)
    (Cowedge.ofWhiskerEquivalence_π_obj (e := e) (colimit.cocone _) k).symm).trans ?_
  exact (Cowedge.isColimitOfWhiskerEquivalence (e := e) _
    (colimit.isColimit _)).comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
      (.right (e.functor.obj k))

/-- The inverse coend comparison sends the leg at the image of `k` to the restricted leg at
`k`. -/
@[reassoc (attr := simp)]
lemma ι_coendWhiskerEquivalenceIso_inv (F : Jᵒᵖ ⥤ J ⥤ D) (e : K ≌ J)
    [HasCoend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F)]
    [HasCoend F] (k : K) :
    coend.ι F (e.functor.obj k) ≫ (F.coendWhiskerEquivalenceIso e).inv =
      coend.ι ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F) k :=
  ((F.coendWhiskerEquivalenceIso e).eq_comp_inv.mpr
    (F.ι_coendWhiskerEquivalenceIso_hom e k)).symm

/-- The comparison of coends along an equivalence is natural in the diagram. -/
@[reassoc]
lemma coendWhiskerEquivalenceIso_hom_naturality {F F' : Jᵒᵖ ⥤ J ⥤ D} (α : F ⟶ F') (e : K ≌ J)
    [HasCoend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F)]
    [HasCoend F]
    [HasCoend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F')]
    [HasCoend F'] :
    coend.map ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).map α) ≫
        (F'.coendWhiskerEquivalenceIso e).hom =
      (F.coendWhiskerEquivalenceIso e).hom ≫ coend.map α :=
  coend.hom_ext fun k ↦ by simp

/-- The inverse of the comparison of coends along an equivalence is natural in the diagram. -/
@[reassoc]
lemma coendWhiskerEquivalenceIso_inv_naturality {F F' : Jᵒᵖ ⥤ J ⥤ D} (α : F ⟶ F') (e : K ≌ J)
    [HasCoend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F)]
    [HasCoend F]
    [HasCoend ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).obj F')]
    [HasCoend F'] :
    coend.map α ≫ (F'.coendWhiskerEquivalenceIso e).inv =
      (F.coendWhiskerEquivalenceIso e).inv ≫
        coend.map ((((Functor.whiskeringLeft₂ D).obj e.functor.op).obj e.functor).map α) := by
  rw [Iso.comp_inv_eq, Category.assoc, coendWhiskerEquivalenceIso_hom_naturality,
    Iso.inv_hom_id_assoc]

end CategoryTheory.Functor
