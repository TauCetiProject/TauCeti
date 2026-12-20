/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Monoidal, braided, symmetric, and rigid structures on categorical pullbacks

For strong monoidal functors `F : A ⥤ B` and `G : C ⥤ B`, the categorical pullback `F ⊡ G`
inherits a monoidal structure computed componentwise, with strict monoidal projections `π₁ F G`
and `π₂ F G`. The same componentwise construction yields braided, symmetric, and right rigid
structures (hence rigid structures in the braided case).
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]

section Monoidal

variable (F : A ⥤ B) (G : C ⥤ B) [F.Monoidal] [G.Monoidal]

private lemma associator_w (x y z : F ⊡ G) :
    F.map (α_ x.fst y.fst z.fst).hom ≫
      ((Functor.Monoidal.μIso F x.fst (y.fst ⊗ z.fst)).symm ≪≫
        tensorIso x.iso ((Functor.Monoidal.μIso F y.fst z.fst).symm ≪≫
          tensorIso y.iso z.iso ≪≫ Functor.Monoidal.μIso G y.snd z.snd) ≪≫
        Functor.Monoidal.μIso G x.snd (y.snd ⊗ z.snd)).hom =
      ((Functor.Monoidal.μIso F (x.fst ⊗ y.fst) z.fst).symm ≪≫
        tensorIso ((Functor.Monoidal.μIso F x.fst y.fst).symm ≪≫
          tensorIso x.iso y.iso ≪≫ Functor.Monoidal.μIso G x.snd y.snd) z.iso ≪≫
        Functor.Monoidal.μIso G (x.snd ⊗ y.snd) z.snd).hom ≫
      G.map (α_ x.snd y.snd z.snd).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
  calc F.map (α_ x.fst y.fst z.fst).hom ≫
          Functor.OplaxMonoidal.δ F x.fst (y.fst ⊗ z.fst) ≫
          (x.iso.hom ⊗ₘ (Functor.OplaxMonoidal.δ F y.fst z.fst ≫
            (y.iso.hom ⊗ₘ z.iso.hom) ≫ Functor.LaxMonoidal.μ G y.snd z.snd)) ≫
          Functor.LaxMonoidal.μ G x.snd (y.snd ⊗ z.snd)
      = (F.map (α_ x.fst y.fst z.fst).hom ≫
          Functor.OplaxMonoidal.δ F x.fst (y.fst ⊗ z.fst) ≫
          (F.obj x.fst ◁ Functor.OplaxMonoidal.δ F y.fst z.fst)) ≫
          (x.iso.hom ⊗ₘ (y.iso.hom ⊗ₘ z.iso.hom)) ≫
          (G.obj x.snd ◁ Functor.LaxMonoidal.μ G y.snd z.snd) ≫
          Functor.LaxMonoidal.μ G x.snd (y.snd ⊗ z.snd) := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id, Category.assoc]
    _ = Functor.OplaxMonoidal.δ F (x.fst ⊗ y.fst) z.fst ≫
          (Functor.OplaxMonoidal.δ F x.fst y.fst ▷ F.obj z.fst) ≫
          ((x.iso.hom ⊗ₘ y.iso.hom) ⊗ₘ z.iso.hom) ≫
          ((α_ (G.obj x.snd) (G.obj y.snd) (G.obj z.snd)).hom ≫
            (G.obj x.snd ◁ Functor.LaxMonoidal.μ G y.snd z.snd) ≫
            Functor.LaxMonoidal.μ G x.snd (y.snd ⊗ z.snd)) := by
        simp [Category.assoc]
    _ = _ := by
        rw [← Functor.LaxMonoidal.associativity G x.snd y.snd z.snd]
        simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          Category.id_comp, Category.comp_id]

private lemma leftUnitor_w (x : F ⊡ G) :
    F.map (λ_ x.fst).hom ≫ x.iso.hom =
      ((Functor.Monoidal.μIso F (𝟙_ A) x.fst).symm ≪≫
        tensorIso ((Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G) x.iso ≪≫
        Functor.Monoidal.μIso G (𝟙_ C) x.snd).hom ≫
      G.map (λ_ x.snd).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    tensorIso_hom, Category.assoc]
  refine (cancel_epi (Functor.LaxMonoidal.μ F (𝟙_ A) x.fst)).mp ?_
  refine (cancel_epi (Functor.LaxMonoidal.ε F ▷ F.obj x.fst)).mp ?_
  rw [← Functor.LaxMonoidal.left_unitality_assoc, ← leftUnitor_naturality,
    Functor.Monoidal.μ_δ_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Functor.Monoidal.ε_η_assoc, tensorHom_def', Category.assoc,
    ← Functor.LaxMonoidal.left_unitality]

private lemma rightUnitor_w (x : F ⊡ G) :
    F.map (ρ_ x.fst).hom ≫ x.iso.hom =
      ((Functor.Monoidal.μIso F x.fst (𝟙_ A)).symm ≪≫
        tensorIso x.iso ((Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G) ≪≫
        Functor.Monoidal.μIso G x.snd (𝟙_ C)).hom ≫
      G.map (ρ_ x.snd).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    tensorIso_hom, Category.assoc]
  refine (cancel_epi (Functor.LaxMonoidal.μ F x.fst (𝟙_ A))).mp ?_
  refine (cancel_epi (F.obj x.fst ◁ Functor.LaxMonoidal.ε F)).mp ?_
  rw [← Functor.LaxMonoidal.right_unitality_assoc, ← rightUnitor_naturality,
    Functor.Monoidal.μ_δ_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Functor.Monoidal.ε_η_assoc, tensorHom_def, Category.assoc,
    ← Functor.LaxMonoidal.right_unitality]

/-- The componentwise monoidal structure on the categorical pullback of strong monoidal
functors. -/
noncomputable instance instMonoidalCategoryStruct : MonoidalCategoryStruct (F ⊡ G) where
  tensorObj x y :=
    { fst := x.fst ⊗ y.fst
      snd := x.snd ⊗ y.snd
      iso := (Functor.Monoidal.μIso F x.fst y.fst).symm ≪≫
        tensorIso x.iso y.iso ≪≫ Functor.Monoidal.μIso G x.snd y.snd }
  tensorUnit :=
    { fst := 𝟙_ A
      snd := 𝟙_ C
      iso := (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G }
  whiskerLeft x _ _ f :=
    { fst := x.fst ◁ f.fst
      snd := x.snd ◁ f.snd
      w := by
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
          Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
        rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, f.w,
          ← Category.comp_id x.iso.hom, ← tensorHom_comp_tensorHom_assoc,
          Category.comp_id, id_tensorHom, Functor.LaxMonoidal.μ_natural_right] }
  whiskerRight f y :=
    { fst := f.fst ▷ y.fst
      snd := f.snd ▷ y.snd
      w := by
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
          Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
        rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, ← tensorHom_id,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, f.w,
          ← Category.comp_id y.iso.hom, ← tensorHom_comp_tensorHom_assoc,
          Category.comp_id, tensorHom_id, Functor.LaxMonoidal.μ_natural_left] }
  tensorHom f g :=
    { fst := f.fst ⊗ₘ g.fst
      snd := f.snd ⊗ₘ g.snd
      w := by
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
          Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
        rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
          f.w, g.w, ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural] }
  associator x y z :=
    mkIso (α_ x.fst y.fst z.fst) (α_ x.snd y.snd z.snd) (by exact associator_w F G x y z)
  leftUnitor x := mkIso (λ_ x.fst) (λ_ x.snd) (by exact leftUnitor_w F G x)
  rightUnitor x := mkIso (ρ_ x.fst) (ρ_ x.snd) (by exact rightUnitor_w F G x)

/-- The categorical pullback of strong monoidal functors is a monoidal category. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (F ⊡ G) where
  tensorHom_def _ _ := hom_ext (tensorHom_def _ _) (tensorHom_def _ _)
  id_tensorHom_id _ _ := hom_ext (id_tensorHom_id _ _) (id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ :=
    hom_ext (tensorHom_comp_tensorHom _ _ _ _) (tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := hom_ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  id_whiskerRight _ _ := hom_ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  associator_naturality _ _ _ :=
    hom_ext (associator_naturality _ _ _) (associator_naturality _ _ _)
  leftUnitor_naturality _ := hom_ext (leftUnitor_naturality _) (leftUnitor_naturality _)
  rightUnitor_naturality _ := hom_ext (rightUnitor_naturality _) (rightUnitor_naturality _)
  pentagon _ _ _ _ := hom_ext (pentagon _ _ _ _) (pentagon _ _ _ _)
  triangle _ _ := hom_ext (triangle _ _) (triangle _ _)

variable {F G}

@[simp] lemma tensorObj_fst (x y : F ⊡ G) : (x ⊗ y).fst = x.fst ⊗ y.fst := rfl
@[simp] lemma tensorObj_snd (x y : F ⊡ G) : (x ⊗ y).snd = x.snd ⊗ y.snd := rfl
@[simp] lemma tensorObj_iso (x y : F ⊡ G) :
    (x ⊗ y).iso = (Functor.Monoidal.μIso F x.fst y.fst).symm ≪≫
      tensorIso x.iso y.iso ≪≫ Functor.Monoidal.μIso G x.snd y.snd := rfl
@[simp] lemma tensorUnit_fst : (𝟙_ (F ⊡ G)).fst = 𝟙_ A := rfl
@[simp] lemma tensorUnit_snd : (𝟙_ (F ⊡ G)).snd = 𝟙_ C := rfl
@[simp] lemma tensorUnit_iso :
    (𝟙_ (F ⊡ G)).iso = (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G := rfl
@[simp] lemma tensorHom_fst {x₁ x₂ y₁ y₂ : F ⊡ G} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    (f ⊗ₘ g).fst = f.fst ⊗ₘ g.fst := rfl
@[simp] lemma tensorHom_snd {x₁ x₂ y₁ y₂ : F ⊡ G} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    (f ⊗ₘ g).snd = f.snd ⊗ₘ g.snd := rfl
@[simp] lemma whiskerLeft_fst (x : F ⊡ G) {y₁ y₂ : F ⊡ G} (f : y₁ ⟶ y₂) :
    (x ◁ f).fst = x.fst ◁ f.fst := rfl
@[simp] lemma whiskerLeft_snd (x : F ⊡ G) {y₁ y₂ : F ⊡ G} (f : y₁ ⟶ y₂) :
    (x ◁ f).snd = x.snd ◁ f.snd := rfl
@[simp] lemma whiskerRight_fst {x₁ x₂ : F ⊡ G} (f : x₁ ⟶ x₂) (y : F ⊡ G) :
    (f ▷ y).fst = f.fst ▷ y.fst := rfl
@[simp] lemma whiskerRight_snd {x₁ x₂ : F ⊡ G} (f : x₁ ⟶ x₂) (y : F ⊡ G) :
    (f ▷ y).snd = f.snd ▷ y.snd := rfl
@[simp] lemma associator_hom_fst (x y z : F ⊡ G) :
    (α_ x y z).hom.fst = (α_ x.fst y.fst z.fst).hom := rfl
@[simp] lemma associator_hom_snd (x y z : F ⊡ G) :
    (α_ x y z).hom.snd = (α_ x.snd y.snd z.snd).hom := rfl
@[simp] lemma leftUnitor_hom_fst (x : F ⊡ G) : (λ_ x).hom.fst = (λ_ x.fst).hom := rfl
@[simp] lemma leftUnitor_hom_snd (x : F ⊡ G) : (λ_ x).hom.snd = (λ_ x.snd).hom := rfl
@[simp] lemma rightUnitor_hom_fst (x : F ⊡ G) : (ρ_ x).hom.fst = (ρ_ x.fst).hom := rfl
@[simp] lemma rightUnitor_hom_snd (x : F ⊡ G) : (ρ_ x).hom.snd = (ρ_ x.snd).hom := rfl

variable (F G)

/-- The first projection from `F ⊡ G` is strict monoidal. -/
noncomputable instance instMonoidalπ₁ : (π₁ F G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X ↦ by dsimp [π₁]; simp
      μIso_hom_natural_right := fun X f ↦ by dsimp [π₁]; simp
      associativity := fun X Y Z ↦ by dsimp [π₁]; simp
      left_unitality := fun X ↦ by dsimp [π₁]; simp
      right_unitality := fun X ↦ by dsimp [π₁]; simp }

/-- The second projection from `F ⊡ G` is strict monoidal. -/
noncomputable instance instMonoidalπ₂ : (π₂ F G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f X ↦ by dsimp [π₂]; simp
      μIso_hom_natural_right := fun X f ↦ by dsimp [π₂]; simp
      associativity := fun X Y Z ↦ by dsimp [π₂]; simp
      left_unitality := fun X ↦ by dsimp [π₂]; simp
      right_unitality := fun X ↦ by dsimp [π₂]; simp }

section RightRigid

variable {F G} [RightRigidCategory A] [RightRigidCategory B] [RightRigidCategory C]

/-- The right dual of an isomorphism `e : X ≅ Y`, going `Xᘁ ≅ Yᘁ`. -/
private def rightDualIsoOfIso {D : Type*} [Category* D] [MonoidalCategory D] [RightRigidCategory D]
    {X Y : D} (e : X ≅ Y) : Xᘁ ≅ Yᘁ where
  hom := e.invᘁ
  inv := e.homᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]

private lemma coevaluation_w (x : F ⊡ G) :
    let d : F ⊡ G :=
      { fst := x.fstᘁ
        snd := x.sndᘁ
        iso := F.mapRightDualIso x.fst ≪≫ rightDualIsoOfIso x.iso ≪≫
          (G.mapRightDualIso x.snd).symm }
    F.map (η_ x.fst x.fstᘁ) ≫ (x ⊗ d).iso.hom =
      (𝟙_ (F ⊡ G)).iso.hom ≫ G.map (η_ x.snd x.sndᘁ) := by
  intro d
  simp only [d, tensorUnit_iso, tensorObj_iso, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    rightDualIsoOfIso, Category.assoc]
  refine (cancel_epi (Functor.LaxMonoidal.ε F)).mp ?_
  refine (cancel_mono (Functor.OplaxMonoidal.δ G x.snd x.sndᘁ)).mp ?_
  simp only [Functor.Monoidal.ε_η_assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hF := (Functor.coevaluation_whiskerLeft_mapRightDualIso_inv (F := F) x.fst).symm
  have hG := (Functor.coevaluation_whiskerLeft_mapRightDualIso_inv (F := G) x.snd).symm
  rw [reassoc_of% hF, hG]
  have h1 : (F.obj x.fst ◁ (F.mapRightDualIso x.fst).inv) ≫
      (x.iso.hom ⊗ₘ ((F.mapRightDualIso x.fst).hom ≫ x.iso.invᘁ ≫
        (G.mapRightDualIso x.snd).inv)) =
      (x.iso.hom ⊗ₘ x.iso.invᘁ) ≫ (G.obj x.snd ◁ (G.mapRightDualIso x.snd).inv) := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, Iso.inv_hom_id_assoc]
  rw [h1, ← Category.assoc]
  refine congrArg (· ≫ (G.obj x.snd ◁ (G.mapRightDualIso x.snd).inv)) ?_
  rw [tensorHom_def, ← coevaluation_comp_rightAdjointMate_assoc x.iso.hom,
    ← whiskerLeft_comp, ← comp_rightAdjointMate, Iso.inv_hom_id,
    rightAdjointMate_id, whiskerLeft_id, Category.comp_id]

private lemma evaluation_w (x : F ⊡ G) :
    let d : F ⊡ G :=
      { fst := x.fstᘁ
        snd := x.sndᘁ
        iso := F.mapRightDualIso x.fst ≪≫ rightDualIsoOfIso x.iso ≪≫
          (G.mapRightDualIso x.snd).symm }
    F.map (ε_ x.fst x.fstᘁ) ≫ (𝟙_ (F ⊡ G)).iso.hom =
      (d ⊗ x).iso.hom ≫ G.map (ε_ x.snd x.sndᘁ) := by
  intro d
  simp only [d, tensorUnit_iso, tensorObj_iso, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    rightDualIsoOfIso, Category.assoc]
  refine (cancel_epi (Functor.LaxMonoidal.μ F x.fstᘁ x.fst)).mp ?_
  refine (cancel_mono (Functor.OplaxMonoidal.η G)).mp ?_
  simp only [Functor.Monoidal.μ_δ_assoc, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]
  have hF := (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := F) x.fst).symm
  have hG := (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := G) x.snd).symm
  rw [hF, hG]
  have h1 : (((F.mapRightDualIso x.fst).hom ≫ x.iso.invᘁ ≫
      (G.mapRightDualIso x.snd).inv) ⊗ₘ x.iso.hom) ≫
      ((G.mapRightDualIso x.snd).hom ▷ G.obj x.snd) =
      ((F.mapRightDualIso x.fst).hom ▷ F.obj x.fst) ≫ (x.iso.invᘁ ⊗ₘ x.iso.hom) := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, Category.assoc, Iso.inv_hom_id]
  rw [reassoc_of% h1, tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- Each object of `F ⊡ G` has a right dual formed componentwise from the right duals of its
projections. -/
noncomputable instance instHasRightDual (x : F ⊡ G) : HasRightDual x where
  rightDual :=
    { fst := x.fstᘁ
      snd := x.sndᘁ
      iso := F.mapRightDualIso x.fst ≪≫
        { hom := x.iso.invᘁ
          inv := x.iso.homᘁ
          hom_inv_id := by rw [← comp_rightAdjointMate, x.iso.hom_inv_id, rightAdjointMate_id]
          inv_hom_id := by rw [← comp_rightAdjointMate, x.iso.inv_hom_id, rightAdjointMate_id] } ≪≫
        (G.mapRightDualIso x.snd).symm }
  exact :=
    { coevaluation' := ⟨η_ x.fst x.fstᘁ, η_ x.snd x.sndᘁ, by exact coevaluation_w x⟩
      evaluation' := ⟨ε_ x.fst x.fstᘁ, ε_ x.snd x.sndᘁ, by exact evaluation_w x⟩
      coevaluation_evaluation' := hom_ext (ExactPairing.coevaluation_evaluation _ _)
        (ExactPairing.coevaluation_evaluation _ _)
      evaluation_coevaluation' := hom_ext (ExactPairing.evaluation_coevaluation _ _)
        (ExactPairing.evaluation_coevaluation _ _) }

@[simp] lemma rightDual_fst (x : F ⊡ G) : xᘁ.fst = x.fstᘁ := rfl
@[simp] lemma rightDual_snd (x : F ⊡ G) : xᘁ.snd = x.sndᘁ := rfl

/-- The categorical pullback of strong monoidal functors between right rigid categories is
right rigid. -/
noncomputable instance instRightRigidCategory : RightRigidCategory (F ⊡ G) where

end RightRigid

end Monoidal

section Braided

variable [BraidedCategory A] [BraidedCategory B] [BraidedCategory C]
  (F : A ⥤ B) (G : C ⥤ B) [F.Braided] [G.Braided]

/-- The componentwise braiding on the categorical pullback of braided monoidal functors. -/
noncomputable instance instBraidedCategory : BraidedCategory (F ⊡ G) where
  braiding x y :=
    mkIso (β_ x.fst y.fst) (β_ x.snd y.snd) <| by
      simp only [tensorObj_iso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
        Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
      refine (cancel_epi (Functor.LaxMonoidal.μ F x.fst y.fst)).mp ?_
      refine (cancel_mono (Functor.OplaxMonoidal.δ G y.snd x.snd)).mp ?_
      simp only [Functor.Monoidal.μ_δ_assoc, Category.assoc, Functor.Monoidal.μ_δ,
        Category.comp_id]
      rw [Functor.LaxBraided.braided_assoc (F := F) x.fst y.fst,
        Functor.Monoidal.μ_δ_assoc, Functor.LaxBraided.braided_assoc (F := G) x.snd y.snd,
        Functor.Monoidal.μ_δ, Category.comp_id, BraidedCategory.braiding_naturality]
  braiding_naturality_right _ _ _ _ :=
    hom_ext (BraidedCategory.braiding_naturality_right _ _)
      (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ :=
    hom_ext (BraidedCategory.braiding_naturality_left _ _)
      (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := hom_ext (BraidedCategory.hexagon_forward _ _ _)
    (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := hom_ext (BraidedCategory.hexagon_reverse _ _ _)
    (BraidedCategory.hexagon_reverse _ _ _)

@[simp] lemma braiding_hom_fst (x y : F ⊡ G) : (β_ x y).hom.fst = (β_ x.fst y.fst).hom := rfl
@[simp] lemma braiding_hom_snd (x y : F ⊡ G) : (β_ x y).hom.snd = (β_ x.snd y.snd).hom := rfl

/-- The first projection from `F ⊡ G` is braided monoidal. -/
noncomputable instance instBraidedπ₁ : (π₁ F G).Braided where
  braided _ _ := by
    change 𝟙 _ ≫ (β_ _ _).hom = (β_ _ _).hom ≫ 𝟙 _
    simp

/-- The second projection from `F ⊡ G` is braided monoidal. -/
noncomputable instance instBraidedπ₂ : (π₂ F G).Braided where
  braided _ _ := by
    change 𝟙 _ ≫ (β_ _ _).hom = (β_ _ _).hom ≫ 𝟙 _
    simp

/-- The categorical pullback of braided monoidal functors between braided right rigid categories
is rigid. -/
noncomputable instance instRigidCategory
    [RightRigidCategory A] [RightRigidCategory B] [RightRigidCategory C] :
    RigidCategory (F ⊡ G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

end Braided

section Symmetric

/-- The categorical pullback of braided functors between symmetric monoidal categories is
symmetric monoidal. -/
noncomputable instance instSymmetricCategory
    [SymmetricCategory A] [SymmetricCategory B] [SymmetricCategory C]
    (F : A ⥤ B) (G : C ⥤ B) [F.Braided] [G.Braided] :
    SymmetricCategory (F ⊡ G) where
  symmetry x y := hom_ext
    (by exact SymmetricCategory.symmetry x.fst y.fst)
    (by exact SymmetricCategory.symmetry x.snd y.snd)

end Symmetric

end CategoryTheory.Limits.CategoricalPullback
