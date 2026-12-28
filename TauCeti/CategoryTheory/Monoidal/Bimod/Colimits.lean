/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Bimod
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import TauCeti.CategoryTheory.Monoidal.Mod.OneSided
public import Mathlib.CategoryTheory.Limits.Creates

/-!
# Colimits of internal bimodules

The carrier of bimodules over independent monoid objects creates colimits when both fixed
tensor functors preserve the carrier diagram and their iterates. No braiding is required.
The coequalizer result follows by specializing the indexing category.

The action conventions follow Etingof–Gelaki–Nikshych–Ostrik, Tensor Categories (2015),
Definition 7.8.25 and equation (7.18), printed pages 145–146. The construction extends
`CategoryTheory.Mod.isColimitOfForget` and `CategoryTheory.Mod.ColimitConstruction` in
`TauCeti/CategoryTheory/Monoidal/Mod/Colimits.lean` to two commuting actions. That one-sided
formalization follows Mathlib's `Monad.ForgetCreatesColimits` in
`Mathlib/CategoryTheory/Monad/Limits.lean`. We reuse its action maps, module laws and lifts;
only the mixed law and the common bimodule lift are constructed here.
-/

public section

universe v u w w'

open CategoryTheory MonoidalCategory Limits MonObj MonoidalOpposite

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon C}
  {J : Type w} [Category.{w'} J]

-- The natural isomorphism identifies left tensoring in the monoidal opposite with right
-- tensoring in C. The equivalence transports both the carrier colimit and its acted-on diagram.
private instance preservesColimit_tensorLeft_mop (F : J ⥤ C)
    [PreservesColimit F (tensorRight B.X)] :
    PreservesColimit (F ⋙ mopFunctor C) (tensorLeft (mop B.X)) := by
  have : PreservesColimit ((F ⋙ mopFunctor C) ⋙ unmopFunctor C) (tensorRight B.X) :=
    inferInstanceAs (PreservesColimit F (tensorRight B.X))
  exact preservesColimit_of_natIso (F ⋙ mopFunctor C) (tensorLeftMopIso B.X).symm

private instance preservesColimit_toLeftMod (F : J ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] :
    PreservesColimit ((F ⋙ CategoryTheory.Bimod.toLeftMod A B) ⋙ Mod.forget A.X)
      (MonoidalLeftAction.actionLeft C A.X) :=
  inferInstanceAs (PreservesColimit (F ⋙ forget A) (tensorLeft A.X))

private instance preservesColimit_toLeftMod_iterated (F : J ⥤ Bimod A B)
    [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorLeft A.X)] :
    PreservesColimit (((F ⋙ CategoryTheory.Bimod.toLeftMod A B) ⋙ Mod.forget A.X) ⋙
      MonoidalLeftAction.actionLeft C A.X) (MonoidalLeftAction.actionLeft C A.X) :=
  inferInstanceAs (PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorLeft A.X))

private instance preservesColimit_toRightMod (F : J ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorRight B.X)] :
    PreservesColimit ((F ⋙ toRightMod A B) ⋙ Mod.forget (mop B.X))
      (MonoidalLeftAction.actionLeft Cᴹᵒᵖ (mop B.X)) :=
  inferInstanceAs (PreservesColimit ((F ⋙ forget A) ⋙ mopFunctor C) (tensorLeft (mop B.X)))

private instance preservesColimit_toRightMod_iterated (F : J ⥤ Bimod A B)
    [PreservesColimit ((F ⋙ forget A) ⋙ tensorRight B.X) (tensorRight B.X)] :
    PreservesColimit (((F ⋙ toRightMod A B) ⋙ Mod.forget (mop B.X)) ⋙
      MonoidalLeftAction.actionLeft Cᴹᵒᵖ (mop B.X))
      (MonoidalLeftAction.actionLeft Cᴹᵒᵖ (mop B.X)) :=
  inferInstanceAs (PreservesColimit (((F ⋙ forget A) ⋙ tensorRight B.X) ⋙ mopFunctor C)
    (tensorLeft (mop B.X)))

-- Both projected colimit witnesses give the same carrier descent. This combines their
-- existing equivariance proofs; it does not reprove a one-sided descent-intertwining argument.
private def isColimitOfProjected (F : J ⥤ Bimod A B) (c : Cocone F)
    (hc : IsColimit ((forget A).mapCocone c))
    (hl : IsColimit ((CategoryTheory.Bimod.toLeftMod A B).mapCocone c))
    (hr : IsColimit ((toRightMod A B).mapCocone c))
    (hl_desc : ∀ s : Cocone F, (hl.desc ((CategoryTheory.Bimod.toLeftMod A B).mapCocone s)).hom =
      hc.desc ((forget A).mapCocone s))
    (hr_desc : ∀ s : Cocone F, (hr.desc ((toRightMod A B).mapCocone s)).hom =
      (hc.desc ((forget A).mapCocone s)).mop) : IsColimit c :=
  IsColimit.ofFaithful (forget A) hc (fun s ↦
    { hom := hc.desc ((forget A).mapCocone s)
      left_act_hom := by
        have h : c.pt.actLeft ≫ (hl.desc ((CategoryTheory.Bimod.toLeftMod A B).mapCocone s)).hom =
            A.X ◁ (hl.desc ((CategoryTheory.Bimod.toLeftMod A B).mapCocone s)).hom ≫
              s.pt.actLeft :=
          @IsModHom.smul_hom C _ _ C _ _ A.X _ _ _
            ((CategoryTheory.Bimod.toLeftMod A B).obj c.pt).mod
            ((CategoryTheory.Bimod.toLeftMod A B).obj s.pt).mod _
            (Mod.Hom.isModHom (hl.desc ((CategoryTheory.Bimod.toLeftMod A B).mapCocone s)))
        rw [hl_desc] at h
        exact h
      right_act_hom := by
        have h : c.pt.actRight.mop ≫ (hr.desc ((toRightMod A B).mapCocone s)).hom =
            (mop B.X) ◁ (hr.desc ((toRightMod A B).mapCocone s)).hom ≫
              s.pt.actRight.mop :=
          @IsModHom.smul_hom Cᴹᵒᵖ _ _ Cᴹᵒᵖ _ _ (mop B.X) _ _ _
            ((toRightMod A B).obj c.pt).mod ((toRightMod A B).obj s.pt).mod _
            (Mod.Hom.isModHom (hr.desc ((toRightMod A B).mapCocone s)))
        rw [hr_desc] at h
        exact congrArg (fun f ↦ f.unmop) h }) (fun _ ↦ rfl)

/-- A bimodule cocone is colimiting when its carrier is colimiting and both whiskered
injection families are jointly epic. -/
noncomputable def isColimitOfForget (F : J ⥤ Bimod A B) (c : Cocone F)
    (hc : IsColimit ((forget A).mapCocone c))
    (hl : ∀ {Z : C} {f g : A.X ⊗ c.pt.X ⟶ Z},
      (∀ j, A.X ◁ (c.ι.app j).hom ≫ f = A.X ◁ (c.ι.app j).hom ≫ g) → f = g)
    (hr : ∀ {Z : C} {f g : c.pt.X ⊗ B.X ⟶ Z},
      (∀ j, (c.ι.app j).hom ▷ B.X ≫ f = (c.ι.app j).hom ▷ B.X ≫ g) → f = g) :
    IsColimit c := by
  let lc : Cocone (F ⋙ CategoryTheory.Bimod.toLeftMod A B) :=
    (CategoryTheory.Bimod.toLeftMod A B).mapCocone c
  let rc : Cocone (F ⋙ toRightMod A B) := (toRightMod A B).mapCocone c
  let hcl : IsColimit ((Mod.forget A.X).mapCocone lc) := hc
  let hcr : IsColimit ((Mod.forget (mop B.X)).mapCocone rc) :=
    isColimitOfPreserves (mopFunctor C) hc
  let he : ∀ {Z : Cᴹᵒᵖ} {f g : (mop B.X) ⊗ rc.pt.X ⟶ Z},
      (∀ j, (mop B.X) ◁ (rc.ι.app j).hom ≫ f =
        (mop B.X) ◁ (rc.ι.app j).hom ≫ g) → f = g :=
    fun h ↦ Quiver.Hom.unmop_inj (hr fun j ↦ congrArg (fun f ↦ f.unmop) (h j))
  let left := Mod.isColimitOfForget (F ⋙ CategoryTheory.Bimod.toLeftMod A B) lc hcl hl
  let right := Mod.isColimitOfForget (F ⋙ toRightMod A B) rc hcr he
  exact isColimitOfProjected F c hc left right
    (fun s ↦ Mod.isColimitOfForget_desc_hom _ lc hcl hl
      ((CategoryTheory.Bimod.toLeftMod A B).mapCocone s))
    (fun s ↦ (Mod.isColimitOfForget_desc_hom _ rc hcr he
      ((toRightMod A B).mapCocone s)).trans
      (preserves_desc_mapCocone (mopFunctor C) (F ⋙ forget A)
        ((forget A).mapCocone c) ((forget A).mapCocone s) hc))

/-- The jointly-epic reflection witness has exactly the universal carrier map. -/
@[simp]
theorem isColimitOfForget_desc_hom (F : J ⥤ Bimod A B) (c : Cocone F)
    (hc : IsColimit ((forget A).mapCocone c))
    (hl : ∀ {Z : C} {f g : A.X ⊗ c.pt.X ⟶ Z},
      (∀ j, A.X ◁ (c.ι.app j).hom ≫ f = A.X ◁ (c.ι.app j).hom ≫ g) → f = g)
    (hr : ∀ {Z : C} {f g : c.pt.X ⊗ B.X ⟶ Z},
      (∀ j, (c.ι.app j).hom ▷ B.X ≫ f = (c.ι.app j).hom ▷ B.X ≫ g) → f = g)
    (s : Cocone F) :
    ((isColimitOfForget F c hc hl hr).desc s).hom = hc.desc ((forget A).mapCocone s) := (rfl)

/-- A bimodule cocone is colimiting if its carrier is colimiting and both fixed tensor
functors preserve the carrier diagram. No iterated preservation is needed for reflection. -/
noncomputable def isColimitOfForgetOfPreserves (F : J ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]
    [PreservesColimit (F ⋙ forget A) (tensorRight B.X)]
    (c : Cocone F) (hc : IsColimit ((forget A).mapCocone c)) : IsColimit c := by
  let lc : Cocone (F ⋙ CategoryTheory.Bimod.toLeftMod A B) :=
    (CategoryTheory.Bimod.toLeftMod A B).mapCocone c
  let rc : Cocone (F ⋙ toRightMod A B) := (toRightMod A B).mapCocone c
  let hcl : IsColimit ((Mod.forget A.X).mapCocone lc) := hc
  let hcr : IsColimit ((Mod.forget (mop B.X)).mapCocone rc) :=
    isColimitOfPreserves (mopFunctor C) hc
  let left := Mod.isColimitOfForgetOfPreserves
    (F ⋙ CategoryTheory.Bimod.toLeftMod A B) lc hcl
  let right := Mod.isColimitOfForgetOfPreserves (F ⋙ toRightMod A B) rc hcr
  exact isColimitOfProjected F c hc left right
    (fun s ↦ Mod.isColimitOfForgetOfPreserves_desc_hom _ lc hcl
      ((CategoryTheory.Bimod.toLeftMod A B).mapCocone s))
    (fun s ↦ (Mod.isColimitOfForgetOfPreserves_desc_hom _ rc hcr
      ((toRightMod A B).mapCocone s)).trans
      (preserves_desc_mapCocone (mopFunctor C) (F ⋙ forget A)
        ((forget A).mapCocone c) ((forget A).mapCocone s) hc))

/-- The preservation-based reflection witness has exactly the universal carrier map. -/
@[simp]
theorem isColimitOfForgetOfPreserves_desc_hom (F : J ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]
    [PreservesColimit (F ⋙ forget A) (tensorRight B.X)]
    (c : Cocone F) (hc : IsColimit ((forget A).mapCocone c)) (s : Cocone F) :
    ((isColimitOfForgetOfPreserves F c hc).desc s).hom =
      hc.desc ((forget A).mapCocone s) := (rfl)

/-- The carrier reflects a colimit under the two single-diagram preservation hypotheses. -/
instance forgetReflectsColimit (F : J ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]
    [PreservesColimit (F ⋙ forget A) (tensorRight B.X)] : ReflectsColimit F (forget A) where
  reflects hc := ⟨isColimitOfForgetOfPreserves F _ hc⟩

namespace ColimitConstruction

variable (F : J ⥤ Bimod A B) (c : Cocone (F ⋙ forget A)) (hc : IsColimit c)

variable [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]

/-- The left action map obtained from the existing one-sided module colimit construction. -/
noncomputable def actLeft : A.X ⊗ c.pt ⟶ c.pt :=
  Mod.ColimitConstruction.actionMap (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc

/-- Every carrier injection intertwines the induced left action. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_ι_actLeft (j : J) :
    A.X ◁ c.ι.app j ≫ actLeft F c hc = (F.obj j).actLeft ≫ c.ι.app j :=
  Mod.ColimitConstruction.actionMap_ι (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc j

variable [PreservesColimit (F ⋙ forget A) (tensorRight B.X)]

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
/-- The right action map is the opposite-category module action, transported by unmop. -/
noncomputable def actRight : c.pt ⊗ B.X ⟶ c.pt :=
  (Mod.ColimitConstruction.actionMap (F ⋙ toRightMod A B)
    ((mopFunctor C).mapCocone c) (isColimitOfPreserves (mopFunctor C) hc)).unmop

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
/-- Every carrier injection intertwines the induced right action. -/
@[reassoc (attr := simp)]
theorem ι_whiskerRight_actRight (j : J) :
    c.ι.app j ▷ B.X ≫ actRight F c hc = (F.obj j).actRight ≫ c.ι.app j :=
  congrArg (fun f ↦ f.unmop) (Mod.ColimitConstruction.actionMap_ι (F ⋙ toRightMod A B)
    ((mopFunctor C).mapCocone c) (isColimitOfPreserves (mopFunctor C) hc) j)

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
  -- Mapped injections reduce to the twice-whiskered carrier injections.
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
/-- The descended left action is unital, by the one-sided action-map law. -/
theorem one_actLeft : η ▷ c.pt ≫ actLeft F c hc = (λ_ c.pt).hom :=
  Mod.ColimitConstruction.one_actionMap (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
/-- The descended right action is unital, by the opposite-category action-map law. -/
theorem actRight_one : c.pt ◁ η ≫ actRight F c hc = (ρ_ c.pt).hom :=
  congrArg (fun f ↦ f.unmop) (Mod.ColimitConstruction.one_actionMap (F ⋙ toRightMod A B)
    ((mopFunctor C).mapCocone c) (isColimitOfPreserves (mopFunctor C) hc))

omit [PreservesColimit (F ⋙ forget A) (tensorRight B.X)] in
variable [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorLeft A.X)] in
/-- The descended left action respects multiplication, by the existing module structure. -/
theorem left_assoc :
    μ ▷ c.pt ≫ actLeft F c hc =
      (α_ A.X A.X c.pt).hom ≫ A.X ◁ actLeft F c hc ≫ actLeft F c hc :=
  Mod.ColimitConstruction.actionMap_mul_smul
    (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc

omit [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)] in
variable [PreservesColimit ((F ⋙ forget A) ⋙ tensorRight B.X) (tensorRight B.X)] in
/-- The descended right action respects multiplication, by the opposite module structure. -/
theorem right_assoc :
    c.pt ◁ μ ≫ actRight F c hc =
      (α_ c.pt B.X B.X).inv ≫ actRight F c hc ▷ B.X ≫ actRight F c hc :=
  congrArg (fun f ↦ f.unmop) (Mod.ColimitConstruction.actionMap_mul_smul
    (F ⋙ toRightMod A B) ((mopFunctor C).mapCocone c)
      (isColimitOfPreserves (mopFunctor C) hc))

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

/-- The lifted bimodule has the specified carrier. -/
theorem bimod_X : (bimod F c hc).X = c.pt := (rfl)

/-- Its left action, after carrier transport, is the induced left action. -/
@[simp]
theorem bimod_actLeft :
    eqToHom (congrArg (A.X ⊗ ·) (bimod_X F c hc).symm) ≫
      (bimod F c hc).actLeft ≫ eqToHom (bimod_X F c hc) = actLeft F c hc := by
  have h : A.X ◁ eqToHom (bimod_X F c hc).symm ≫ (bimod F c hc).actLeft ≫
      eqToHom (bimod_X F c hc) = actLeft F c hc :=
    (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans
      ((congrArg (· ≫ actLeft F c hc) (whiskerLeft_id A.X c.pt)).trans (Category.id_comp _)))
  simpa only [whiskerLeft_eqToHom] using h

/-- Its right action, after carrier transport, is the induced right action. -/
@[simp]
theorem bimod_actRight :
    eqToHom (congrArg (· ⊗ B.X) (bimod_X F c hc).symm) ≫
      (bimod F c hc).actRight ≫ eqToHom (bimod_X F c hc) = actRight F c hc := by
  have h : eqToHom (bimod_X F c hc).symm ▷ B.X ≫ (bimod F c hc).actRight ≫
      eqToHom (bimod_X F c hc) = actRight F c hc :=
    (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans
      ((congrArg (· ≫ actRight F c hc) (id_whiskerRight c.pt B.X)).trans (Category.id_comp _)))
  simpa only [eqToHom_whiskerRight] using h

/-- The bimodule cocone combines the one-sided lift with the commuting right action. -/
noncomputable def cocone : Cocone F where
  pt := bimod F c hc
  ι :=
    { app := fun j ↦
        { hom :=
            ((Mod.ColimitConstruction.cocone
              (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc).ι.app j).hom ≫
            eqToHom (Mod.ColimitConstruction.cocone_pt_X
              (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc)
          left_act_hom :=
            Eq.mpr (congrArg (fun p : (F.obj j).X ⟶ c.pt ↦
              (F.obj j).actLeft ≫ p = A.X ◁ p ≫ (bimod F c hc).actLeft)
              (Mod.ColimitConstruction.cocone_ι_hom
                (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc j))
              (whiskerLeft_ι_actLeft F c hc j).symm
          right_act_hom :=
            Eq.mpr (congrArg (fun p : (F.obj j).X ⟶ c.pt ↦
              (F.obj j).actRight ≫ p = p ▷ B.X ≫ (bimod F c hc).actRight)
              (Mod.ColimitConstruction.cocone_ι_hom
                (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc j))
              (ι_whiskerRight_actRight F c hc j).symm }
      naturality := fun i j f ↦ hom_ext _ _
        (Eq.mpr (congrArg₂ (fun (p : (F.obj i).X ⟶ c.pt) (q : (F.obj j).X ⟶ c.pt) ↦
          (F.map f).hom ≫ q = p ≫ 𝟙 c.pt)
          (Mod.ColimitConstruction.cocone_ι_hom
            (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc i)
          (Mod.ColimitConstruction.cocone_ι_hom
            (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc j))
          ((c.w f).trans (Category.comp_id _).symm)) }

/-- The point of the lifted cocone is the induced bimodule. -/
theorem cocone_pt : (cocone F c hc).pt = bimod F c hc := (rfl)

/-- The carrier of the cocone point is the specified carrier. -/
theorem cocone_pt_X : (cocone F c hc).pt.X = c.pt := (rfl)

/-- Each lifted injection recovers the specified carrier injection after transport. -/
@[reassoc (attr := simp)]
theorem cocone_ι_hom (j : J) :
    ((cocone F c hc).ι.app j).hom ≫ eqToHom (cocone_pt_X F c hc) = c.ι.app j :=
  (Category.comp_id _).trans (Mod.ColimitConstruction.cocone_ι_hom
    (F ⋙ CategoryTheory.Bimod.toLeftMod A B) c hc j)

/-- Forgetting the lifted cocone recovers the specified carrier cocone. -/
noncomputable def forgetCoconeIso : (forget A).mapCocone (cocone F c hc) ≅ c :=
  Cocone.ext (eqToIso (cocone_pt_X F c hc)) (cocone_ι_hom F c hc)

/-- The forward comparison map is the carrier transport. -/
@[simp]
theorem forgetCoconeIso_hom_hom :
    (forgetCoconeIso F c hc).hom.hom = eqToHom (cocone_pt_X F c hc) := (rfl)

/-- The inverse comparison map is the inverse carrier transport. -/
@[simp]
theorem forgetCoconeIso_inv_hom :
    (forgetCoconeIso F c hc).inv.hom = eqToHom (cocone_pt_X F c hc).symm := (rfl)

/-- The lifted cocone satisfies the bimodule universal property. -/
noncomputable def isColimit : IsColimit (cocone F c hc) :=
  isColimitOfForgetOfPreserves F _ (hc.ofIsoColimit (forgetCoconeIso F c hc).symm)

/-- The universal map is the specified carrier descent after carrier transport. -/
@[simp]
theorem isColimit_desc_hom (s : Cocone F) :
    ((isColimit F c hc).desc s).hom =
      eqToHom (cocone_pt_X F c hc) ≫ hc.desc ((forget A).mapCocone s) := by
  simp only [isColimit, isColimitOfForgetOfPreserves_desc_hom,
    IsColimit.ofIsoColimit_desc]
  rfl

end ColimitConstruction

/-- The carrier creates a diagram's colimit when left and right tensoring preserve the
carrier diagram, left tensoring preserves the left-tensored diagram, and right tensoring
preserves both the right-tensored and left-tensored diagrams. -/
noncomputable instance forgetCreatesColimit (F : J ⥤ Bimod A B)
    [PreservesColimit (F ⋙ forget A) (tensorLeft A.X)]
    [PreservesColimit (F ⋙ forget A) (tensorRight B.X)]
    [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorLeft A.X)]
    [PreservesColimit ((F ⋙ forget A) ⋙ tensorRight B.X) (tensorRight B.X)]
    [PreservesColimit ((F ⋙ forget A) ⋙ tensorLeft A.X) (tensorRight B.X)] :
    CreatesColimit F (forget A) :=
  createsColimitOfReflectsIso fun c hc ↦
    { liftedCocone := ColimitConstruction.cocone F c hc
      validLift := ColimitConstruction.forgetCoconeIso F c hc
      makesColimit := ColimitConstruction.isColimit F c hc }

/-- The carrier creates colimits of a shape preserved by both fixed tensor functors. -/
noncomputable instance forgetCreatesColimitsOfShape
    [PreservesColimitsOfShape J (tensorLeft A.X)]
    [PreservesColimitsOfShape J (tensorRight B.X)] :
    CreatesColimitsOfShape J (forget A (B := B)) where
  CreatesColimit := inferInstance

/-- Bimodules inherit ambient colimits of any shape preserved by both tensor functors. -/
instance hasColimitsOfShape [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (tensorLeft A.X)]
    [PreservesColimitsOfShape J (tensorRight B.X)] :
    HasColimitsOfShape J (Bimod A B) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forget A)

end Bimod
