/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Precomposition
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-!
# Direct images of stacks

A functor preserving covers and pullbacks takes double and triple overlaps to double and
triple overlaps. Consequently precomposing a stack with its opposite gives a stack
(`CategoryTheory.Pseudofunctor.isStack_comp_of_preservesPullbacks`). This applies in
particular to the base change functor between slice sites, as used to form moduli of
objects over a fixed family.

We compare descent data using `DescentData.precomp` from
`TauCeti.CategoryTheory.Sites.Descent.Precomposition`. To recover transitions on arbitrary
test objects we use Joël Riou and Christian Merten's `DescentData'.pullHom'` from Mathlib.
-/

public section

universe t v' v₂ v₁ u' u₂ u₁

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory LocallyDiscreteOpToCat Limits

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (P : D ⥤ C) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})
  {ι : Type t} {S : D} {X : ι → D} (f : ∀ i, X i ⟶ S)

namespace DescentData

section Pair

variable [∀ i j, HasPullback (f i) (f j)]
  [∀ i j, PreservesLimit (cospan (f i) (f j)) P]

/-- Restriction of descent data along a functor preserving the pairwise pullbacks of
the family is full. Compatibility can be tested on the images of those pullbacks. -/
theorem full_precomp_of_preservesPullbacks : (precomp P F f).Full where
  map_surjective {A B} φ := by
    let h (i j : ι) := (IsPullback.of_hasPullback (f i) (f j)).map P
    refine ⟨homMkOfIsPullback (D₁ := A) (D₂ := B) φ.hom h ?_, ?_⟩
    · intro i j
      have e := (P.map_comp (pullback.fst (f i) (f j)) (f i)).symm
      rw [A.hom_congr _ _ _ _ rfl (h i j).w.symm e, B.hom_congr _ _ _ _ rfl (h i j).w.symm e]
      exact φ.comm _ (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j))
        rfl pullback.condition.symm
    · exact hom_ext fun i ↦ homMkOfIsPullback_hom _ _ _ i

private noncomputable abbrev imageSquare (i j : ι) :
    ChosenPullback (P.map (f i)) (P.map (f j)) :=
  ((IsPullback.of_hasPullback (f i) (f j)).map P).chosenPullback

variable {P F f} (E : (P.op.toPseudofunctor.comp F).DescentData f)

private noncomputable def pairHom (i j : ι) :
    (F.map (imageSquare P f i j).p₁.op.toLoc).toFunctor.obj (E.obj i) ⟶
      (F.map (imageSquare P f i j).p₂.op.toLoc).toFunctor.obj (E.obj j) :=
  E.hom _ (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) rfl pullback.condition.symm

/-- Restrict the transition on a double overlap to an arbitrary test object. -/
private noncomputable def overlapHom {Y : C} (q : Y ⟶ P.obj S) {i j : ι}
    (a : Y ⟶ P.obj (X i)) (b : Y ⟶ P.obj (X j))
    (ha : a ≫ P.map (f i) = q) (hb : b ≫ P.map (f j) = q) :
    (F.map a.op.toLoc).toFunctor.obj (E.obj i) ⟶
      (F.map b.op.toLoc).toFunctor.obj (E.obj j) :=
  DescentData'.pullHom' (F := F) (obj := E.obj) (obj' := E.obj)
    (sq := imageSquare P f) (pairHom E) q a b ha hb

/-- On a test object in the image, the transition is the original one. -/
private lemma overlapHom_map {Z : D} (z : Z ⟶ S) {i j : ι}
    (v : Z ⟶ X i) (w : Z ⟶ X j) (hv : v ≫ f i = z) (hw : w ≫ f j = z) :
    overlapHom E (P.map z) (P.map v) (P.map w) (by rw [← hv, P.map_comp])
      (by rw [← hw, P.map_comp]) = E.hom z v w hv hw := by
  let l := pullback.lift v w (hv.trans hw.symm)
  have hl : l ≫ pullback.fst (f i) (f j) = v := pullback.lift_fst _ _ _
  have hr : l ≫ pullback.snd (f i) (f j) = w := pullback.lift_snd _ _ _
  refine (DescentData'.pullHom'_eq_pullHom (sq := imageSquare P f) (obj := E.obj)
    (obj' := E.obj) (pairHom E) (P.map z) (P.map v) (P.map w) (P.map l)
    (by rw [← hv, P.map_comp]) (by rw [← hw, P.map_comp])
    (by rw [← hl, P.map_comp]; rfl) (by rw [← hr, P.map_comp]; rfl)).trans ?_
  exact (pullHom_toPseudofunctor_comp (F := F) P
    (E.hom _ (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) rfl pullback.condition.symm)
    l v w hl hr).symm.trans (E.pullHom_hom l _ z (by rw [reassoc_of% hl, hv])
      (pullback.fst (f i) (f j)) (pullback.snd (f i) (f j)) rfl pullback.condition.symm v w hl hr)

/-- On any test object over the image of a span, one may restrict the original
transition along that span instead of using the universal double overlap. -/
private lemma overlapHom_eq_pullHom {Z : D} (z : Z ⟶ S) {i j : ι}
    (v : Z ⟶ X i) (w : Z ⟶ X j) (hv : v ≫ f i = z) (hw : w ≫ f j = z)
    {Y : C} (g : Y ⟶ P.obj Z) (q : Y ⟶ P.obj S) (hq : g ≫ P.map z = q)
    (a : Y ⟶ P.obj (X i)) (b : Y ⟶ P.obj (X j))
    (ha : g ≫ P.map v = a) (hb : g ≫ P.map w = b) :
    overlapHom E q a b (by rw [← ha, Category.assoc, ← P.map_comp, hv, hq])
      (by rw [← hb, Category.assoc, ← P.map_comp, hw, hq]) =
      pullHom (F := F) (M₁ := E.obj i) (M₂ := E.obj j)
        (E.hom z v w hv hw) g a b ha hb := by
  rw [← overlapHom_map E z v w hv hw]
  exact (DescentData'.pullHom_pullHom' (sq := imageSquare P f) (obj := E.obj)
    (obj' := E.obj) (pairHom E) g (P.map z) q (P.map v) (P.map w) a b hq
    (by rw [← P.map_comp, hv]) (by rw [← P.map_comp, hw]) ha hb).symm

end Pair

variable [HasPullbacks D] [PreservesLimitsOfShape WalkingCospan P]

section

variable {P F f} (E : (P.op.toPseudofunctor.comp F).DescentData f)

/-- The cocycle on the image of the triple overlap implies the cocycle everywhere. -/
private lemma overlapHom_comp {Y : C} (q : Y ⟶ P.obj S) {i j k : ι}
    (a : Y ⟶ P.obj (X i)) (b : Y ⟶ P.obj (X j)) (c : Y ⟶ P.obj (X k))
    (ha : a ≫ P.map (f i) = q) (hb : b ≫ P.map (f j) = q)
    (hc : c ≫ P.map (f k) = q) :
    overlapHom E q a b ha hb ≫ overlapHom E q b c hb hc = overlapHom E q a c ha hc := by
  let p := pullback.fst (f i) (f j)
  let r := pullback.snd (f i) (f j)
  let u := pullback.fst (p ≫ f i) (f k)
  let v := pullback.snd (p ≫ f i) (f k)
  let z := v ≫ f k
  have h₁ : (u ≫ p) ≫ f i = z := by rw [Category.assoc]; exact pullback.condition
  have h₂ : (u ≫ r) ≫ f j = z := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, h₁]
  let H := (IsPullback.of_hasPullback (f i) (f j)).map P
  let l := H.lift a b (ha.trans hb.symm)
  have hl : l ≫ P.map (p ≫ f i) = q := by rw [P.map_comp, H.lift_fst_assoc, ha]
  let T := (IsPullback.of_hasPullback (p ≫ f i) (f k)).map P
  let g := T.lift l c (hl.trans hc.symm)
  have hg₁ : g ≫ P.map (u ≫ p) = a := by rw [P.map_comp, T.lift_fst_assoc, H.lift_fst]
  have hg₂ : g ≫ P.map (u ≫ r) = b := by rw [P.map_comp, T.lift_fst_assoc, H.lift_snd]
  have hg₃ : g ≫ P.map v = c := T.lift_snd _ _ _
  have hg : g ≫ P.map z = q := by rw [P.map_comp, reassoc_of% hg₃, hc]
  rw [overlapHom_eq_pullHom E z _ _ h₁ h₂ g q hg a b hg₁ hg₂,
    overlapHom_eq_pullHom E z _ v h₂ rfl g q hg b c hg₂ hg₃,
    overlapHom_eq_pullHom E z _ v h₁ rfl g q hg a c hg₁ hg₃]
  -- Regard the transitions of the composite as arrows in the fibre of F.
  erw [← pullHom_comp]
  exact congrArg (pullHom · g a c hg₁ hg₃) (E.hom_comp z _ _ _ h₁ h₂ rfl)

/-- Extend a descent datum using the images of the double overlaps. -/
private noncomputable def ofOverlaps : F.DescentData (fun i ↦ P.map (f i)) where
  obj := E.obj
  hom _ q _ _ a b ha hb := overlapHom E q a b ha hb
  pullHom_hom _ _ g q q' hq _ _ a b ha hb a' b' ha' hb' :=
    DescentData'.pullHom_pullHom' (sq := imageSquare P f) (obj := E.obj)
      (obj' := E.obj) (pairHom E) g q q' a b a' b' hq ha hb ha' hb'
  hom_self Y q i a ha := by
    have h : a ≫ P.map (𝟙 (X i)) = a := by simp
    rw [overlapHom_eq_pullHom E (f i) (𝟙 _) (𝟙 _) (Category.id_comp _)
      (Category.id_comp _) a q ha a a h h]
    -- The identity is in the fibre of the composite pseudofunctor.
    erw [E.hom_self _ _ (Category.id_comp _), pullHom_id_self]
  hom_comp _ q _ _ _ a b c ha hb hc := overlapHom_comp E q a b c ha hb hc

end

/-- For a pullback-preserving functor, descent data for the image family are equivalent
to descent data for the restricted pseudofunctor. -/
theorem isEquivalence_precomp_of_preservesPullbacks : (precomp P F f).IsEquivalence where
  full := full_precomp_of_preservesPullbacks P F f
  essSurj := ⟨fun E ↦ ⟨ofOverlaps E, ⟨isoMk (fun _ ↦ Iso.refl _)
    (fun _ q _ _ a b ha hb ↦ by
      -- The objects agree by the definitions of precomposition and ofOverlaps.
      erw [Iso.refl_hom, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
      exact (overlapHom_map E q a b ha hb).symm)⟩⟩⟩

end DescentData

variable {P} {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The direct image of a stack along a functor preserving covers and pullbacks is a stack. -/
theorem isStack_comp_of_preservesPullbacks [HasPullbacks D]
    [PreservesLimitsOfShape WalkingCospan P] (hP : CoverPreserving K J P) [F.IsStack J] :
    (P.op.toPseudofunctor.comp F).IsStack K := by
  refine .of_isStackFor fun S R hR ↦ ⟨?_⟩
  let f := fun g : R.arrows.category ↦ g.obj.hom
  have h := F.isEquivalence_toDescentData _ (hP.ofArrows_map_mem (by rwa [R.ofArrows_category]))
  have := DescentData.isEquivalence_precomp_of_preservesPullbacks P F f
  exact (Functor.isEquivalence_iff_of_iso (DescentData.toDescentDataCompPrecompIso P F f)).mp
    (Functor.isEquivalence_trans (F.toDescentData _) (DescentData.precomp P F f))

end CategoryTheory.Pseudofunctor
