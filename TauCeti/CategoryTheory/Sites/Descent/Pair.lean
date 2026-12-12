/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.WalkingPair
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Descent along a pair of monomorphisms

An isomorphism on the overlap of two subobjects gives descent data. The self-comparisons
are identities, and the comparison in the other direction is the inverse isomorphism.
When descent is effective, `exists_obj_ofPair` glues the pair to an object with the given
overlap transition. The construction `isoMkOfPair` builds an isomorphism of descent data
from component isomorphisms that commute with the overlap transition.
-/

public section

open CategoryTheory Limits Opposite

universe u v u' v'

namespace CategoryTheory.Pseudofunctor.DescentData

open LocallyDiscreteOpToCat WalkingPair

variable {C : Type u} [Category.{v} C] {S U V W : C}

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  {f : U ⟶ S} {g : V ⟶ S} [Mono f] [Mono g]
  {a : W ⟶ U} {b : W ⟶ V} (H : IsPullback a b f g)
  (M : F.obj (.mk (op U))) (N : F.obj (.mk (op V)))

private abbrev pairArrows (f : U ⟶ S) (g : V ⟶ S) : ∀ j, (WalkingPair.casesOn j U V) ⟶ S :=
  fun j ↦ WalkingPair.casesOn j f g

private abbrev pairValue : ∀ j, F.obj (.mk (op ((WalkingPair.casesOn j U V))))
  | left => M
  | right => N

variable (e : (F.map a.op.toLoc).toFunctor.obj M ≅ (F.map b.op.toLoc).toFunctor.obj N)

private noncomputable def pairHom {Y : C} (q : Y ⟶ S) {j k : WalkingPair}
    (c : Y ⟶ (WalkingPair.casesOn j U V)) (d : Y ⟶ (WalkingPair.casesOn k U V))
    (hc : c ≫ pairArrows f g j = q) (hd : d ≫ pairArrows f g k = q) :
    (F.map c.op.toLoc).toFunctor.obj (pairValue M N j) ⟶
      (F.map d.op.toLoc).toFunctor.obj (pairValue M N k) := by
  cases j <;> cases k
  · have h : c = d := (cancel_mono f).mp (hc.trans hd.symm)
    subst d
    exact 𝟙 _
  · exact pullHom e.hom (H.lift c d (hc.trans hd.symm)) c d
      (H.lift_fst _ _ _) (H.lift_snd _ _ _)
  · exact pullHom e.inv (H.lift d c (hd.trans hc.symm)) c d
      (H.lift_snd _ _ _) (H.lift_fst _ _ _)
  · have h : c = d := (cancel_mono g).mp (hc.trans hd.symm)
    subst d
    exact 𝟙 _

private theorem pairHom_self {Y : C} (q : Y ⟶ S) {j : WalkingPair}
    (c : Y ⟶ (WalkingPair.casesOn j U V)) (hc : c ≫ pairArrows f g j = q) :
    pairHom H M N e q c c hc hc = 𝟙 _ := by
  cases j <;> rfl

private theorem pairHom_pull {Y Z : C} (r : Z ⟶ Y) (q : Y ⟶ S) (q' : Z ⟶ S)
    {j k : WalkingPair} (c : Y ⟶ (WalkingPair.casesOn j U V)) (d : Y ⟶ (WalkingPair.casesOn k U V))
    (hc : c ≫ pairArrows f g j = q) (hd : d ≫ pairArrows f g k = q)
    (c' : Z ⟶ (WalkingPair.casesOn j U V)) (d' : Z ⟶ (WalkingPair.casesOn k U V))
    (hc' : c' ≫ pairArrows f g j = q') (hd' : d' ≫ pairArrows f g k = q')
    (hrc : r ≫ c = c') (hrd : r ≫ d = d') :
    pullHom (pairHom H M N e q c d hc hd) r c' d' hrc hrd =
      pairHom H M N e q' c' d' hc' hd' := by
  cases j <;> cases k
  · obtain rfl : d = c := (cancel_mono f).mp (hd.trans hc.symm)
    obtain rfl : d' = c' := hrd.symm.trans hrc
    simp only [pairHom_self, pullHom_id_self]
  · simp only [pairHom]
    rw [pullHom_pullHom e.hom]
    congr 1
    exact H.comp_lift r hrc hrd _ _
  · simp only [pairHom]
    rw [pullHom_pullHom e.inv]
    congr 1
    exact H.comp_lift r hrd hrc _ _
  · obtain rfl : d = c := (cancel_mono g).mp (hd.trans hc.symm)
    obtain rfl : d' = c' := hrd.symm.trans hrc
    simp only [pairHom_self, pullHom_id_self]

private theorem pairHom_comp {Y : C} (q : Y ⟶ S) {i j k : WalkingPair}
    (c : Y ⟶ (WalkingPair.casesOn i U V)) (d : Y ⟶ (WalkingPair.casesOn j U V))
    (r : Y ⟶ (WalkingPair.casesOn k U V))
    (hc : c ≫ pairArrows f g i = q) (hd : d ≫ pairArrows f g j = q)
    (hr : r ≫ pairArrows f g k = q) :
    pairHom H M N e q c d hc hd ≫ pairHom H M N e q d r hd hr =
      pairHom H M N e q c r hc hr := by
  cases i <;> cases j <;> cases k
  · obtain rfl : d = c := (cancel_mono f).mp (hd.trans hc.symm)
    simp only [pairHom_self, Category.id_comp]
  · obtain rfl : d = c := (cancel_mono f).mp (hd.trans hc.symm)
    simp only [pairHom_self, Category.id_comp]
  · obtain rfl : r = c := (cancel_mono f).mp (hr.trans hc.symm)
    simp only [pairHom]
    rw [← pullHom_comp e.hom e.inv, Iso.hom_inv_id, pullHom_id_self]
  · obtain rfl : r = d := (cancel_mono g).mp (hr.trans hd.symm)
    simp only [pairHom_self, Category.comp_id]
  · obtain rfl : r = d := (cancel_mono f).mp (hr.trans hd.symm)
    simp only [pairHom_self, Category.comp_id]
  · obtain rfl : r = c := (cancel_mono g).mp (hr.trans hc.symm)
    simp only [pairHom]
    rw [← pullHom_comp e.inv e.hom, Iso.inv_hom_id, pullHom_id_self]
  · obtain rfl : d = c := (cancel_mono g).mp (hd.trans hc.symm)
    simp only [pairHom_self, Category.id_comp]
  · obtain rfl : d = c := (cancel_mono g).mp (hd.trans hc.symm)
    simp only [pairHom_self, Category.id_comp]

/-- An isomorphism of restrictions to the intersection of two subobjects gives descent data. -/
noncomputable def ofPair :
    F.DescentData (X := pairFunction U V) (fun j ↦ WalkingPair.casesOn j f g) where
  obj := pairValue M N
  hom := by
    intro Y q j k c d hc hd
    exact pairHom H M N e q c d hc hd
  pullHom_hom := by
    intro Z Y r q q' hq j k c d hc hd c' d' hrc hrd
    let arrows : ∀ j, pairFunction U V j ⟶ S := fun j ↦ WalkingPair.casesOn j f g
    have hc' : c' ≫ arrows j = q' := by rw [← hrc, Category.assoc, hc, hq]
    have hd' : d' ≫ arrows k = q' := by rw [← hrd, Category.assoc, hd, hq]
    exact pairHom_pull H M N e r q q' c d hc hd c' d' hc' hd' hrc hrd
  hom_self := by
    intro Y q j c hc
    exact pairHom_self H M N e q c hc
  hom_comp := by
    intro Y q i j k c d r hc hd hr
    exact pairHom_comp H M N e q c d r hc hd hr

/-- The first object of descent data built from a pair. -/
@[simp]
theorem ofPair_obj_left : (ofPair H M N e).obj left = M := by rfl

/-- The second object of descent data built from a pair. -/
@[simp]
theorem ofPair_obj_right : (ofPair H M N e).obj right = N := by rfl

/-- The transition on the chosen overlap is the given morphism, transported along the
identifications of the two chart objects. -/
@[simp]
theorem ofPair_hom_left_right :
    (ofPair H M N e).hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      eqToHom (congrArg (F.map a.op.toLoc).toFunctor.obj (ofPair_obj_left H M N e)) ≫
        e.hom ≫
          eqToHom (congrArg (F.map b.op.toLoc).toFunctor.obj (ofPair_obj_right H M N e)).symm := by
  have hLift : H.lift a b H.w = 𝟙 W := by
    apply H.hom_ext <;> simp
  -- On these two indices the constructor computes the chart objects definitionally.
  change pullHom e.hom (H.lift a b H.w) a b (H.lift_fst _ _ _) (H.lift_snd _ _ _) =
    𝟙 _ ≫ e.hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  -- The pullback lift of the chosen overlap maps is the identity.
  exact (show pullHom e.hom (H.lift a b H.w) a b (H.lift_fst _ _ _) (H.lift_snd _ _ _) =
      pullHom e.hom (𝟙 W) a b by
    congr 1).trans (pullHom_id _)

/-- If descent is effective for two subobjects, a compatible pair glues with the prescribed
overlap isomorphism. -/
theorem exists_obj_ofPair
    [(F.toDescentData (X := pairFunction U V) (fun j ↦ WalkingPair.casesOn j f g)).EssSurj] :
    ∃ (P : F.obj (.mk (op S)))
      (s : (F.map f.op.toLoc).toFunctor.obj P ≅ M)
      (t : (F.map g.op.toLoc).toFunctor.obj P ≅ N),
      (F.map a.op.toLoc).toFunctor.map s.hom ≫ e.hom =
        ((F.toDescentData (X := pairFunction U V) (fun j ↦ WalkingPair.casesOn j f g)).obj P).hom
          (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
          (F.map b.op.toLoc).toFunctor.map t.hom := by
  let D := F.toDescentData (X := pairFunction U V) (fun j ↦ WalkingPair.casesOn j f g)
  let P := D.objPreimage (ofPair H M N e)
  let iso := D.objObjPreimageIso (ofPair H M N e)
  let s : (F.map f.op.toLoc).toFunctor.obj P ≅ M := isoApp iso left
  let t : (F.map g.op.toLoc).toFunctor.obj P ≅ N := isoApp iso right
  refine ⟨P, s, t, ?_⟩
  have comm := isoApp_hom_comm iso (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm
  rw [ofPair_hom_left_right] at comm
  -- The objects of `ofPair` at left and right are definitionally `M` and `N`, so
  -- the two transports in the overlap formula are identities.
  change (F.map a.op.toLoc).toFunctor.map s.hom ≫ 𝟙 _ ≫ e.hom ≫ 𝟙 _ =
    ((F.toDescentData (X := pairFunction U V) (fun j ↦ WalkingPair.casesOn j f g)).obj P).hom
      (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
      (F.map b.op.toLoc).toFunctor.map t.hom at comm
  simpa only [Category.id_comp, Category.comp_id] using comm

private abbrev pairOverlap : WalkingPair → WalkingPair → C
  | left, left => U
  | right, right => V
  | _, _ => W

private abbrev pairFst :
    ∀ i j, pairOverlap (U := U) (V := V) (W := W) i j ⟶ WalkingPair.casesOn i U V
  | left, left => 𝟙 U
  | left, right => a
  | right, left => b
  | right, right => 𝟙 V

private abbrev pairSnd :
    ∀ i j, pairOverlap (U := U) (V := V) (W := W) i j ⟶ WalkingPair.casesOn j U V
  | left, left => 𝟙 U
  | left, right => b
  | right, left => a
  | right, right => 𝟙 V

include H in
private theorem pairIsPullback (i j : WalkingPair) :
    IsPullback (pairFst (a := a) (b := b) i j) (pairSnd (a := a) (b := b) i j)
      (pairArrows f g i) (pairArrows f g j) := by
  cases i <;> cases j
  · exact IsPullback.of_horiz_isIso_mono (fst := 𝟙 U) (g := f) ⟨rfl⟩
  · exact H
  · exact H.flip
  · exact IsPullback.of_horiz_isIso_mono (fst := 𝟙 V) (g := g) ⟨rfl⟩

private theorem isoMkOfPair_comm {D E : F.DescentData (pairArrows f g)}
    (s : ∀ j, D.obj j ≅ E.obj j)
    (hs : (F.map a.op.toLoc).toFunctor.map (s left).hom ≫
        E.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
        (F.map b.op.toLoc).toFunctor.map (s right).hom) :
    ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : WalkingPair⦄
      (c : Y ⟶ WalkingPair.casesOn i U V) (d : Y ⟶ WalkingPair.casesOn j U V)
      (hc : c ≫ pairArrows f g i = q) (hd : d ≫ pairArrows f g j = q),
      (F.map c.op.toLoc).toFunctor.map (s i).hom ≫ E.hom q c d hc hd =
        D.hom q c d hc hd ≫ (F.map d.op.toLoc).toFunctor.map (s j).hom := by
  let hom : D ⟶ E := homMkOfIsPullback (fun j ↦ (s j).hom) (pairIsPullback H) (by
    intro i j
    cases i <;> cases j
    · simp only [pairFst, pairSnd, hom_self, Category.comp_id, Category.id_comp]
    · exact hs
    · -- Identify the base map of the reverse overlap with that of the forward overlap.
      simp only [pairFst, pairSnd]
      rw [E.hom_congr (b ≫ g) (a ≫ f) (i₁ := right) (i₂ := left) b a rfl H.w H.w.symm,
        D.hom_congr (b ≫ g) (a ≫ f) (i₁ := right) (i₂ := left) b a rfl H.w H.w.symm]
      apply (cancel_mono (E.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm)).mp
      simp only [Category.assoc, E.hom_comp]
      rw [E.hom_self (a ≫ f) (i := right) b H.w.symm, Category.comp_id,
        hs, ← Category.assoc, D.hom_comp, D.hom_self (a ≫ f) (i := right) b H.w.symm,
        Category.id_comp]
    · simp only [pairFst, pairSnd, hom_self, Category.comp_id, Category.id_comp])
  intro Y q i j c d hc hd
  simpa only [hom, homMkOfIsPullback_hom] using hom.comm q c d hc hd

/-- For a pair of subobjects, local isomorphisms of descent data glue if they commute with the
comparison on the intersection. -/
def isoMkOfPair {D E : F.DescentData (X := pairFunction U V) (fun j ↦ WalkingPair.casesOn j f g)}
    (s : ∀ j, D.obj j ≅ E.obj j)
    (hs : (F.map a.op.toLoc).toFunctor.map (s left).hom ≫
        E.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
        (F.map b.op.toLoc).toFunctor.map (s right).hom) :
    D ≅ E :=
  isoMk s (isoMkOfPair_comm H s hs)

/-- The forward component of the glued isomorphism is the given forward component. -/
@[simp]
theorem isoMkOfPair_hom_hom
    {D E : F.DescentData (X := pairFunction U V) (fun j ↦ WalkingPair.casesOn j f g)}
    (s : ∀ j, D.obj j ≅ E.obj j)
    (hs : (F.map a.op.toLoc).toFunctor.map (s left).hom ≫
        E.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
        (F.map b.op.toLoc).toFunctor.map (s right).hom) (j : WalkingPair) :
    (isoMkOfPair H s hs).hom.hom j = (s j).hom := by rfl

/-- The inverse component of the glued isomorphism is the given inverse component. -/
@[simp]
theorem isoMkOfPair_inv_hom
    {D E : F.DescentData (X := pairFunction U V) (fun j ↦ WalkingPair.casesOn j f g)}
    (s : ∀ j, D.obj j ≅ E.obj j)
    (hs : (F.map a.op.toLoc).toFunctor.map (s left).hom ≫
        E.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm =
      D.hom (a ≫ f) (i₁ := left) (i₂ := right) a b rfl H.w.symm ≫
        (F.map b.op.toLoc).toFunctor.map (s right).hom) (j : WalkingPair) :
    (isoMkOfPair H s hs).inv.hom j = (s j).inv := by rfl

end CategoryTheory.Pseudofunctor.DescentData
