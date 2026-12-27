/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Limits.Creates

/-!
# Coequalizers of internal bimodules

The carrier of bimodules over two independent monoid objects creates coequalizers when
tensoring on the left and right by those objects preserves coequalizers. The two actions
descend separately and retain their commuting law.

The action conventions follow Etingof–Gelaki–Nikshych–Ostrik, Tensor Categories (2015),
Definition 7.8.25 and equation (7.18), printed pages 145–146.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory Limits MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}

/-- A bimodule morphism is determined by its carrier map. -/
instance forgetFaithful : (forget A (B := B)).Faithful where
  map_injective h := hom_ext _ _ h

/-- A carrier isomorphism of bimodule morphisms is an isomorphism of bimodules. -/
instance forgetReflectsIsomorphisms : (forget A (B := B)).ReflectsIsomorphisms where
  reflects f hf := by
    let i := asIso ((forget A).map f)
    let j := isoOfIso i f.left_act_hom f.right_act_hom
    change IsIso j.hom
    infer_instance

/-- A bimodule cocone is colimiting when its carrier cocone is colimiting and both
fixed action functors preserve this carrier colimit. -/
noncomputable def isColimitOfForget (F : WalkingParallelPair ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]
    [PreservesColimit (F ⋙ forget A) (tensorRight B.X)]
    (c : Cocone F) (hc : IsColimit ((forget A).mapCocone c)) : IsColimit c :=
  IsColimit.ofFaithful (forget A) hc
    (fun s ↦
      { hom := hc.desc ((forget A).mapCocone s)
        left_act_hom := by
          refine (isColimitOfPreserves (tensorLeft A.X) hc).hom_ext fun j ↦ ?_
          let p : (F.obj j).X ⟶ c.pt.X := (c.ι.app j).hom
          let q : (F.obj j).X ⟶ s.pt.X := (s.ι.app j).hom
          let l : c.pt.X ⟶ s.pt.X := hc.desc ((forget A).mapCocone s)
          have hl : p ≫ l = q := hc.fac ((forget A).mapCocone s) j
          change A.X ◁ p ≫ c.pt.actLeft ≫ l = A.X ◁ p ≫ A.X ◁ l ≫ s.pt.actLeft
          have hp : (F.obj j).actLeft ≫ p = A.X ◁ p ≫ c.pt.actLeft :=
            (c.ι.app j).left_act_hom
          have hq : (F.obj j).actLeft ≫ q = A.X ◁ q ≫ s.pt.actLeft :=
            (s.ι.app j).left_act_hom
          calc
            A.X ◁ p ≫ c.pt.actLeft ≫ l = ((F.obj j).actLeft ≫ p) ≫ l := by
              rw [← Category.assoc, ← hp]
            _ = (F.obj j).actLeft ≫ q := by rw [Category.assoc, hl]
            _ = A.X ◁ q ≫ s.pt.actLeft := hq
            _ = A.X ◁ p ≫ A.X ◁ l ≫ s.pt.actLeft := by
              rw [← whiskerLeft_comp_assoc, hl]
        right_act_hom := by
          refine (isColimitOfPreserves (tensorRight B.X) hc).hom_ext fun j ↦ ?_
          let p : (F.obj j).X ⟶ c.pt.X := (c.ι.app j).hom
          let q : (F.obj j).X ⟶ s.pt.X := (s.ι.app j).hom
          let l : c.pt.X ⟶ s.pt.X := hc.desc ((forget A).mapCocone s)
          have hl : p ≫ l = q := hc.fac ((forget A).mapCocone s) j
          change p ▷ B.X ≫ c.pt.actRight ≫ l = p ▷ B.X ≫ l ▷ B.X ≫ s.pt.actRight
          have hp : (F.obj j).actRight ≫ p = p ▷ B.X ≫ c.pt.actRight :=
            (c.ι.app j).right_act_hom
          have hq : (F.obj j).actRight ≫ q = q ▷ B.X ≫ s.pt.actRight :=
            (s.ι.app j).right_act_hom
          calc
            p ▷ B.X ≫ c.pt.actRight ≫ l = ((F.obj j).actRight ≫ p) ≫ l := by
              rw [← Category.assoc, ← hp]
            _ = (F.obj j).actRight ≫ q := by rw [Category.assoc, hl]
            _ = q ▷ B.X ≫ s.pt.actRight := hq
            _ = p ▷ B.X ≫ l ▷ B.X ≫ s.pt.actRight := by
              rw [← comp_whiskerRight_assoc, hl] })
    (fun _ ↦ rfl)

/-- The universal bimodule map has exactly the universal carrier map. -/
@[simp]
theorem isColimitOfForget_desc_hom (F : WalkingParallelPair ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]
    [PreservesColimit (F ⋙ forget A) (tensorRight B.X)]
    (c : Cocone F) (hc : IsColimit ((forget A).mapCocone c)) (s : Cocone F) :
    ((isColimitOfForget F c hc).desc s).hom = hc.desc ((forget A).mapCocone s) := rfl

namespace CoequalizerConstruction

variable (F : WalkingParallelPair ⥤ Bimod A B) (c : Cocone (F ⋙ forget A))
  (hc : IsColimit c)

/-- The cocone of left actions whose descent defines the left action on the carrier. -/
def leftCocone : Cocone ((F ⋙ forget A) ⋙ tensorLeft A.X) where
  pt := c.pt
  ι :=
    { app := fun j ↦ (F.obj j).actLeft ≫ c.ι.app j
      naturality := fun i j f ↦ by
        let p (k : WalkingParallelPair) : (F.obj k).X ⟶ c.pt := c.ι.app k
        change A.X ◁ (F.map f).hom ≫ (F.obj j).actLeft ≫ p j =
          ((F.obj i).actLeft ≫ p i) ≫ 𝟙 c.pt
        rw [← (F.map f).left_act_hom_assoc]
        have hw : (F.map f).hom ≫ p j = p i := c.w f
        simpa only [Category.assoc, Category.comp_id] using
          congrArg ((F.obj i).actLeft ≫ ·) hw }

variable [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]

/-- The left action induced by the colimiting carrier cocone. -/
noncomputable def actLeft : A.X ⊗ c.pt ⟶ c.pt :=
  (isColimitOfPreserves (tensorLeft A.X) hc).desc (leftCocone F c)

/-- Each carrier injection intertwines the left action. -/
@[reassoc]
theorem whiskerLeft_ι_actLeft (j : WalkingParallelPair) :
    A.X ◁ c.ι.app j ≫ actLeft F c hc = (F.obj j).actLeft ≫ c.ι.app j :=
  (isColimitOfPreserves (tensorLeft A.X) hc).fac (leftCocone F c) j

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
/-- The cocone of right actions whose descent defines the right action on the carrier. -/
def rightCocone : Cocone ((F ⋙ forget A) ⋙ tensorRight B.X) where
  pt := c.pt
  ι :=
    { app := fun j ↦ (F.obj j).actRight ≫ c.ι.app j
      naturality := fun i j f ↦ by
        let p (k : WalkingParallelPair) : (F.obj k).X ⟶ c.pt := c.ι.app k
        change (F.map f).hom ▷ B.X ≫ (F.obj j).actRight ≫ p j =
          ((F.obj i).actRight ≫ p i) ≫ 𝟙 c.pt
        rw [← (F.map f).right_act_hom_assoc]
        have hw : (F.map f).hom ≫ p j = p i := c.w f
        simpa only [Category.assoc, Category.comp_id] using
          congrArg ((F.obj i).actRight ≫ ·) hw }

variable [PreservesColimit (F ⋙ forget A) (tensorRight B.X)]

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
/-- The right action induced by the colimiting carrier cocone. -/
noncomputable def actRight : c.pt ⊗ B.X ⟶ c.pt :=
  (isColimitOfPreserves (tensorRight B.X) hc).desc (rightCocone F c)

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
/-- Each carrier injection intertwines the right action. -/
@[reassoc]
theorem ι_whiskerRight_actRight (j : WalkingParallelPair) :
    c.ι.app j ▷ B.X ≫ actRight F c hc = (F.obj j).actRight ≫ c.ι.app j :=
  (isColimitOfPreserves (tensorRight B.X) hc).fac (rightCocone F c) j

variable [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorRight B.X)] in
/-- The separately descended left and right actions commute. -/
theorem middle_assoc :
    actLeft F c hc ▷ B.X ≫ actRight F c hc =
      (α_ A.X c.pt B.X).hom ≫ A.X ◁ actRight F c hc ≫ actLeft F c hc := by
  refine (isColimitOfPreserves (tensorRight B.X)
    (isColimitOfPreserves (tensorLeft A.X) hc)).hom_ext fun j ↦ ?_
  let p : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hl : A.X ◁ p ≫ actLeft F c hc = (F.obj j).actLeft ≫ p :=
    whiskerLeft_ι_actLeft F c hc j
  have hr : p ▷ B.X ≫ actRight F c hc = (F.obj j).actRight ≫ p :=
    ι_whiskerRight_actRight F c hc j
  change (A.X ◁ p) ▷ B.X ≫ _ = (A.X ◁ p) ▷ B.X ≫ _
  calc
    (A.X ◁ p) ▷ B.X ≫ actLeft F c hc ▷ B.X ≫ actRight F c hc =
        (F.obj j).actLeft ▷ B.X ≫ (F.obj j).actRight ≫ p := by
      rw [← comp_whiskerRight_assoc, hl,
        comp_whiskerRight_assoc, hr]
    _ = (α_ A.X (F.obj j).X B.X).hom ≫ A.X ◁ (F.obj j).actRight ≫
        (F.obj j).actLeft ≫ p := (F.obj j).middle_assoc_assoc _
    _ = (A.X ◁ p) ▷ B.X ≫ (α_ A.X c.pt B.X).hom ≫
        A.X ◁ actRight F c hc ≫ actLeft F c hc := by
      rw [associator_naturality_middle_assoc]
      congr 1
      rw [← whiskerLeft_comp_assoc, hr,
        whiskerLeft_comp_assoc, hl]

omit [PreservesColimit (F ⋙ forget A) (tensorRight B.X)] in
/-- The descended left action is unital. -/
theorem one_actLeft :
    η ▷ c.pt ≫ actLeft F c hc = (λ_ c.pt).hom := by
  apply (cancel_epi (λ_ c.pt).inv).1
  refine hc.hom_ext fun j ↦ ?_
  let p : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hl : A.X ◁ p ≫ actLeft F c hc = (F.obj j).actLeft ≫ p :=
    whiskerLeft_ι_actLeft F c hc j
  change p ≫ (λ_ c.pt).inv ≫ η ▷ c.pt ≫ actLeft F c hc =
    p ≫ (λ_ c.pt).inv ≫ (λ_ c.pt).hom
  calc
    p ≫ (λ_ c.pt).inv ≫ η ▷ c.pt ≫ actLeft F c hc =
        (λ_ (F.obj j).X).inv ≫ (𝟙_ C) ◁ p ≫ η ▷ c.pt ≫ actLeft F c hc :=
      leftUnitor_inv_naturality_assoc p _
    _ = (λ_ (F.obj j).X).inv ≫ η ▷ (F.obj j).X ≫ A.X ◁ p ≫ actLeft F c hc := by
      rw [whisker_exchange_assoc]
    _ = (λ_ (F.obj j).X).inv ≫ η ▷ (F.obj j).X ≫ (F.obj j).actLeft ≫ p := by
      rw [hl]
    _ = p ≫ (λ_ c.pt).inv ≫ (λ_ c.pt).hom := by simp

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
/-- The descended right action is unital. -/
theorem actRight_one :
    c.pt ◁ η ≫ actRight F c hc = (ρ_ c.pt).hom := by
  apply (cancel_epi (ρ_ c.pt).inv).1
  refine hc.hom_ext fun j ↦ ?_
  let p : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hr : p ▷ B.X ≫ actRight F c hc = (F.obj j).actRight ≫ p :=
    ι_whiskerRight_actRight F c hc j
  change p ≫ (ρ_ c.pt).inv ≫ c.pt ◁ η ≫ actRight F c hc =
    p ≫ (ρ_ c.pt).inv ≫ (ρ_ c.pt).hom
  calc
    p ≫ (ρ_ c.pt).inv ≫ c.pt ◁ η ≫ actRight F c hc =
        (ρ_ (F.obj j).X).inv ≫ p ▷ (𝟙_ C) ≫ c.pt ◁ η ≫ actRight F c hc :=
      rightUnitor_inv_naturality_assoc p _
    _ = (ρ_ (F.obj j).X).inv ≫ (F.obj j).X ◁ η ≫ p ▷ B.X ≫ actRight F c hc := by
      rw [← whisker_exchange_assoc]
    _ = (ρ_ (F.obj j).X).inv ≫ (F.obj j).X ◁ η ≫ (F.obj j).actRight ≫ p := by
      rw [hr]
    _ = p ≫ (ρ_ c.pt).inv ≫ (ρ_ c.pt).hom := by simp

omit [PreservesColimit (F ⋙ forget A) (tensorRight B.X)] in
variable [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorLeft A.X)] in
/-- The descended left action respects multiplication. -/
theorem left_assoc :
    μ ▷ c.pt ≫ actLeft F c hc =
      (α_ A.X A.X c.pt).hom ≫ A.X ◁ actLeft F c hc ≫ actLeft F c hc := by
  rw [← Iso.inv_comp_eq]
  refine (isColimitOfPreserves (tensorLeft A.X)
    (isColimitOfPreserves (tensorLeft A.X) hc)).hom_ext fun j ↦ ?_
  let p : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hl : A.X ◁ p ≫ actLeft F c hc = (F.obj j).actLeft ≫ p :=
    whiskerLeft_ι_actLeft F c hc j
  change A.X ◁ A.X ◁ p ≫ (α_ A.X A.X c.pt).inv ≫ μ ▷ c.pt ≫ actLeft F c hc =
    A.X ◁ A.X ◁ p ≫ A.X ◁ actLeft F c hc ≫ actLeft F c hc
  calc
    A.X ◁ A.X ◁ p ≫ (α_ A.X A.X c.pt).inv ≫ μ ▷ c.pt ≫ actLeft F c hc =
        (α_ A.X A.X (F.obj j).X).inv ≫ (A.X ⊗ A.X) ◁ p ≫
          μ ▷ c.pt ≫ actLeft F c hc := by rw [associator_inv_naturality_right_assoc]
    _ = (α_ A.X A.X (F.obj j).X).inv ≫ μ ▷ (F.obj j).X ≫
        (F.obj j).actLeft ≫ p := by rw [whisker_exchange_assoc, hl]
    _ = A.X ◁ A.X ◁ p ≫ A.X ◁ actLeft F c hc ≫ actLeft F c hc := by
      rw [(F.obj j).left_assoc_assoc, Iso.inv_hom_id_assoc]
      rw [← whiskerLeft_comp_assoc, hl, whiskerLeft_comp_assoc, hl]

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
variable [PreservesColimit ((F ⋙ forget A) ⋙ tensorRight B.X) (tensorRight B.X)] in
/-- The descended right action respects multiplication. -/
theorem right_assoc :
    c.pt ◁ μ ≫ actRight F c hc =
      (α_ c.pt B.X B.X).inv ≫ actRight F c hc ▷ B.X ≫ actRight F c hc := by
  apply (cancel_epi (α_ c.pt B.X B.X).hom).1
  simp only [Iso.hom_inv_id_assoc]
  refine (isColimitOfPreserves (tensorRight B.X)
    (isColimitOfPreserves (tensorRight B.X) hc)).hom_ext fun j ↦ ?_
  let p : (F.obj j).X ⟶ c.pt := c.ι.app j
  have hr : p ▷ B.X ≫ actRight F c hc = (F.obj j).actRight ≫ p :=
    ι_whiskerRight_actRight F c hc j
  change (p ▷ B.X) ▷ B.X ≫ (α_ c.pt B.X B.X).hom ≫ c.pt ◁ μ ≫ actRight F c hc =
    (p ▷ B.X) ▷ B.X ≫ actRight F c hc ▷ B.X ≫ actRight F c hc
  calc
    (p ▷ B.X) ▷ B.X ≫ (α_ c.pt B.X B.X).hom ≫ c.pt ◁ μ ≫ actRight F c hc =
        (α_ (F.obj j).X B.X B.X).hom ≫ p ▷ (B.X ⊗ B.X) ≫
          c.pt ◁ μ ≫ actRight F c hc := by rw [associator_naturality_left_assoc]
    _ = (α_ (F.obj j).X B.X B.X).hom ≫ (F.obj j).X ◁ μ ≫
        (F.obj j).actRight ≫ p := by rw [← whisker_exchange_assoc, hr]
    _ = (p ▷ B.X) ▷ B.X ≫ actRight F c hc ▷ B.X ≫ actRight F c hc := by
      rw [(F.obj j).right_assoc_assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, hr]

variable
  [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorLeft A.X)]
  [PreservesColimit ((F ⋙ forget A) ⋙ tensorRight B.X) (tensorRight B.X)]
  [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorRight B.X)]

/-- The specified carrier colimit with its two induced actions. -/
noncomputable def bimod : Bimod A B where
  X := c.pt
  actLeft := actLeft F c hc
  one_actLeft := one_actLeft F c hc
  left_assoc := left_assoc F c hc
  actRight := actRight F c hc
  actRight_one := actRight_one F c hc
  right_assoc := right_assoc F c hc
  middle_assoc := middle_assoc F c hc

/-- The lifted bimodule cocone retains each specified carrier injection. -/
noncomputable def cocone : Cocone F where
  pt := bimod F c hc
  ι :=
    { app := fun j ↦
        { hom := c.ι.app j
          left_act_hom := (whiskerLeft_ι_actLeft F c hc j).symm
          right_act_hom := (ι_whiskerRight_actRight F c hc j).symm }
      naturality := fun i j f ↦ hom_ext _ _ (by
        change (F.map f).hom ≫ c.ι.app j = c.ι.app i ≫ 𝟙 c.pt
        have h : (F.map f).hom ≫ c.ι.app j = c.ι.app i := c.w f
        exact h.trans (Category.comp_id _).symm) }

/-- The comparison of the lifted carrier cocone with the original cocone is identity. -/
noncomputable def forgetCoconeIso : (forget A).mapCocone (cocone F c hc) ≅ c :=
  Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _

/-- The lifted cocone satisfies the bimodule universal property. -/
noncomputable def isColimit : IsColimit (cocone F c hc) :=
  isColimitOfForget F _ (hc.ofIsoColimit (forgetCoconeIso F c hc).symm)

/-- The lifted universal map retains the carrier universal map without any transport. -/
@[simp]
theorem isColimit_desc_hom (s : Cocone F) :
    ((isColimit F c hc).desc s).hom = hc.desc ((forget A).mapCocone s) := by
  refine hc.hom_ext fun j ↦ ?_
  have h₁ : c.ι.app j ≫ ((isColimit F c hc).desc s).hom = (s.ι.app j).hom :=
    congrArg (fun f ↦ f.hom) ((isColimit F c hc).fac s j)
  have h₂ : c.ι.app j ≫ hc.desc ((forget A).mapCocone s) = (s.ι.app j).hom :=
    hc.fac ((forget A).mapCocone s) j
  exact h₁.trans h₂.symm

end CoequalizerConstruction

/-- The carrier creates any coequalizer diagram under the two fixed preservation hypotheses. -/
noncomputable instance forgetCreatesColimit (F : WalkingParallelPair ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]
    [PreservesColimit (F ⋙ forget A) (tensorRight B.X)]
    [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorLeft A.X)]
    [PreservesColimit ((F ⋙ forget A) ⋙ tensorRight B.X) (tensorRight B.X)]
    [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorRight B.X)] :
    CreatesColimit F (forget A) :=
  createsColimitOfReflectsIso fun c hc ↦
    { liftedCocone := CoequalizerConstruction.cocone F c hc
      validLift := CoequalizerConstruction.forgetCoconeIso F c hc
      makesColimit := CoequalizerConstruction.isColimit F c hc }

/-- The carrier creates coequalizers of bimodules over arbitrary independent monoids. -/
noncomputable instance forgetCreatesCoequalizers
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft A.X)]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight B.X)] :
    CreatesColimitsOfShape WalkingParallelPair (forget A (B := B)) where
  CreatesColimit := inferInstance

/-- Bimodules inherit ambient coequalizers under the two fixed preservation hypotheses. -/
instance hasCoequalizers [HasCoequalizers C]
    [PreservesColimitsOfShape WalkingParallelPair (tensorLeft A.X)]
    [PreservesColimitsOfShape WalkingParallelPair (tensorRight B.X)] :
    HasCoequalizers (Bimod A B) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget A)

end Bimod
