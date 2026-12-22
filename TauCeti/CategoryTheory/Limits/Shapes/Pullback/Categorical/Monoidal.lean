/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Monoidal, braided, symmetric, and rigid structures on categorical pullbacks

For strong monoidal functors `F : A ⥤ B` and `G : C ⥤ B`, the categorical pullback `F ⊡ G`
inherits a monoidal structure computed componentwise, with strict monoidal projections `π₁ F G`
and `π₂ F G`. Braided functors yield a braiding, symmetric when both source categories are
symmetric. Right rigidity of the two sources gives right rigidity of the pullback.
A monoidal natural isomorphism `L ⋙ F ≅ R ⋙ G` lifts strong monoidal functors `L` and `R`
to a strong monoidal functor to the pullback. The lift is braided when both functors are.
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
  rw [← Functor.OplaxMonoidal.left_unitality_hom_assoc, ← leftUnitor_naturality]
  simp only [tensorHom_def', comp_whiskerRight, Category.assoc]
  rw [← Functor.LaxMonoidal.left_unitality]
  rw [whisker_exchange_assoc]

private lemma rightUnitor_w (x : F ⊡ G) :
    F.map (ρ_ x.fst).hom ≫ x.iso.hom =
      ((Functor.Monoidal.μIso F x.fst (𝟙_ A)).symm ≪≫
        tensorIso x.iso ((Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G) ≪≫
        Functor.Monoidal.μIso G x.snd (𝟙_ C)).hom ≫
      G.map (ρ_ x.snd).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
    Functor.Monoidal.μIso_inv, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    tensorIso_hom, Category.assoc]
  rw [← Functor.OplaxMonoidal.right_unitality_hom_assoc, ← rightUnitor_naturality]
  simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.right_unitality]
  rw [whisker_exchange_assoc]

private lemma tensor_w {x₁ x₂ y₁ y₂ : F ⊡ G} (f : x₁ ⟶ x₂) (g : y₁ ⟶ y₂) :
    F.map (f.fst ⊗ₘ g.fst) ≫ Functor.OplaxMonoidal.δ F x₂.fst y₂.fst ≫
      (x₂.iso.hom ⊗ₘ y₂.iso.hom) ≫ Functor.LaxMonoidal.μ G x₂.snd y₂.snd =
    Functor.OplaxMonoidal.δ F x₁.fst y₁.fst ≫ (x₁.iso.hom ⊗ₘ y₁.iso.hom) ≫
      Functor.LaxMonoidal.μ G x₁.snd y₁.snd ≫ G.map (f.snd ⊗ₘ g.snd) := by
  rw [← Functor.OplaxMonoidal.δ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    f.w, g.w, ← tensorHom_comp_tensorHom_assoc, Functor.LaxMonoidal.μ_natural]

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
        simpa only [id_fst, id_snd, id_tensorHom] using tensor_w F G (𝟙 x) f }
  whiskerRight f y :=
    { fst := f.fst ▷ y.fst
      snd := f.snd ▷ y.snd
      w := by
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
          Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
        simpa only [id_fst, id_snd, tensorHom_id] using tensor_w F G f (𝟙 y) }
  tensorHom f g :=
    { fst := f.fst ⊗ₘ g.fst
      snd := f.snd ⊗ₘ g.snd
      w := by
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
          Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
        exact tensor_w F G f g }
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
@[simp] lemma associator_inv_fst (x y z : F ⊡ G) :
    (α_ x y z).inv.fst = (α_ x.fst y.fst z.fst).inv := rfl
@[simp] lemma associator_inv_snd (x y z : F ⊡ G) :
    (α_ x y z).inv.snd = (α_ x.snd y.snd z.snd).inv := rfl
@[simp] lemma leftUnitor_inv_fst (x : F ⊡ G) : (λ_ x).inv.fst = (λ_ x.fst).inv := rfl
@[simp] lemma leftUnitor_inv_snd (x : F ⊡ G) : (λ_ x).inv.snd = (λ_ x.snd).inv := rfl
@[simp] lemma rightUnitor_inv_fst (x : F ⊡ G) : (ρ_ x).inv.fst = (ρ_ x.fst).inv := rfl
@[simp] lemma rightUnitor_inv_snd (x : F ⊡ G) : (ρ_ x).inv.snd = (ρ_ x.snd).inv := rfl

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

@[simp] lemma π₁_ε :
    Functor.LaxMonoidal.ε (π₁ F G) = 𝟙 _ := rfl

@[simp] lemma π₁_η :
    Functor.OplaxMonoidal.η (π₁ F G) = 𝟙 _ := rfl

@[simp] lemma π₁_μ (x y : F ⊡ G) :
    Functor.LaxMonoidal.μ (π₁ F G) x y = 𝟙 _ := rfl

@[simp] lemma π₁_δ (x y : F ⊡ G) :
    Functor.OplaxMonoidal.δ (π₁ F G) x y = 𝟙 _ := rfl

@[simp] lemma π₂_ε :
    Functor.LaxMonoidal.ε (π₂ F G) = 𝟙 _ := rfl

@[simp] lemma π₂_η :
    Functor.OplaxMonoidal.η (π₂ F G) = 𝟙 _ := rfl

@[simp] lemma π₂_μ (x y : F ⊡ G) :
    Functor.LaxMonoidal.μ (π₂ F G) x y = 𝟙 _ := rfl

@[simp] lemma π₂_δ (x y : F ⊡ G) :
    Functor.OplaxMonoidal.δ (π₂ F G) x y = 𝟙 _ := rfl

section Composite

variable {F G} {D : Type*} [Category* D] [MonoidalCategory D]

lemma π₁_comp_ε (K : A ⥤ D) [K.LaxMonoidal] :
    Functor.LaxMonoidal.ε (π₁ F G ⋙ K) = Functor.LaxMonoidal.ε K := by
  rw [Functor.LaxMonoidal.comp_ε, π₁_ε]
  -- The projection preserves unit and tensor objects definitionally.
  erw [K.map_id]
  exact Category.comp_id _

lemma π₂_comp_ε (K : C ⥤ D) [K.LaxMonoidal] :
    Functor.LaxMonoidal.ε (π₂ F G ⋙ K) = Functor.LaxMonoidal.ε K := by
  rw [Functor.LaxMonoidal.comp_ε, π₂_ε]
  -- The projection preserves unit and tensor objects definitionally.
  erw [K.map_id]
  exact Category.comp_id _

lemma π₁_comp_μ (K : A ⥤ D) [K.LaxMonoidal] (x y : F ⊡ G) :
    Functor.LaxMonoidal.μ (π₁ F G ⋙ K) x y = Functor.LaxMonoidal.μ K x.fst y.fst := by
  rw [Functor.LaxMonoidal.comp_μ, π₁_μ]
  -- The projection preserves unit and tensor objects definitionally.
  erw [K.map_id]
  exact Category.comp_id _

lemma π₂_comp_μ (K : C ⥤ D) [K.LaxMonoidal] (x y : F ⊡ G) :
    Functor.LaxMonoidal.μ (π₂ F G ⋙ K) x y = Functor.LaxMonoidal.μ K x.snd y.snd := by
  rw [Functor.LaxMonoidal.comp_μ, π₂_μ]
  -- The projection preserves unit and tensor objects definitionally.
  erw [K.map_id]
  exact Category.comp_id _

lemma π₁_comp_η (K : A ⥤ D) [K.OplaxMonoidal] :
    Functor.OplaxMonoidal.η (π₁ F G ⋙ K) = Functor.OplaxMonoidal.η K := by
  rw [Functor.OplaxMonoidal.comp_η, π₁_η]
  -- The projection preserves unit and tensor objects definitionally.
  erw [K.map_id]
  exact Category.id_comp _

lemma π₂_comp_η (K : C ⥤ D) [K.OplaxMonoidal] :
    Functor.OplaxMonoidal.η (π₂ F G ⋙ K) = Functor.OplaxMonoidal.η K := by
  rw [Functor.OplaxMonoidal.comp_η, π₂_η]
  -- The projection preserves unit and tensor objects definitionally.
  erw [K.map_id]
  exact Category.id_comp _

lemma π₁_comp_δ (K : A ⥤ D) [K.OplaxMonoidal] (x y : F ⊡ G) :
    Functor.OplaxMonoidal.δ (π₁ F G ⋙ K) x y = Functor.OplaxMonoidal.δ K x.fst y.fst := by
  rw [Functor.OplaxMonoidal.comp_δ, π₁_δ]
  -- The projection preserves unit and tensor objects definitionally.
  erw [K.map_id]
  exact Category.id_comp _

lemma π₂_comp_δ (K : C ⥤ D) [K.OplaxMonoidal] (x y : F ⊡ G) :
    Functor.OplaxMonoidal.δ (π₂ F G ⋙ K) x y = Functor.OplaxMonoidal.δ K x.snd y.snd := by
  rw [Functor.OplaxMonoidal.comp_δ, π₂_δ]
  -- The projection preserves unit and tensor objects definitionally.
  erw [K.map_id]
  exact Category.id_comp _

end Composite

/-- The canonical comparison between the monoidal pullback projections is monoidal. -/
instance instIsMonoidalComparison :
    NatTrans.IsMonoidal (CatCommSq.iso (π₁ F G) (π₂ F G) F G).hom where
  unit := by
    rw [π₁_comp_ε, π₂_comp_ε]
    simp only [catCommSq_iso_hom_app, tensorUnit_iso, Iso.trans_hom, Iso.symm_hom,
      Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv]
    exact Functor.Monoidal.ε_η_assoc F _
  tensor x y := by
    rw [π₁_comp_μ, π₂_comp_μ]
    simp only [catCommSq_iso_hom_app, tensorObj_iso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
      Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv]
    exact Functor.Monoidal.μ_δ_assoc F _ _ _

section RightRigid

variable {F G} (x : F ⊡ G) [HasRightDual x.fst] [HasRightDual x.snd]

/-- The comparison of component duals uses the mate for the two mapped pairings. -/
noncomputable def dualIso : F.obj (x.fstᘁ) ≅ G.obj (x.sndᘁ) where
  hom := ExactPairing.rightMate (G.mapExactPairing x.snd x.sndᘁ)
    (F.mapExactPairing x.fst x.fstᘁ) x.iso.inv
  inv := ExactPairing.rightMate (F.mapExactPairing x.fst x.fstᘁ)
    (G.mapExactPairing x.snd x.sndᘁ) x.iso.hom
  hom_inv_id := by rw [← ExactPairing.comp_rightMate, Iso.hom_inv_id, ExactPairing.rightMate_id]
  inv_hom_id := by rw [← ExactPairing.comp_rightMate, Iso.inv_hom_id, ExactPairing.rightMate_id]

@[simp] lemma dualIso_hom :
    (dualIso x).hom = ExactPairing.rightMate (G.mapExactPairing x.snd x.sndᘁ)
      (F.mapExactPairing x.fst x.fstᘁ) x.iso.inv := (rfl)

@[simp] lemma dualIso_inv :
    (dualIso x).inv = ExactPairing.rightMate (F.mapExactPairing x.fst x.fstᘁ)
      (G.mapExactPairing x.snd x.sndᘁ) x.iso.hom := (rfl)

/-- The mapped pairings compare through the ambient right duals. -/
lemma dualIso_eq_mapRightDualIso [HasRightDual (F.obj x.fst)] [HasRightDual (G.obj x.snd)] :
    dualIso x = F.mapRightDualIso x.fst ≪≫ x.iso.rightAdjointMate.symm ≪≫
      (G.mapRightDualIso x.snd).symm := by
  apply Iso.ext
  simp only [dualIso_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.rightAdjointMate_inv, Functor.mapRightDualIso_hom_eq_rightMate,
    Functor.mapRightDualIso_inv_eq_rightMate, TauCeti.rightAdjointMate_eq_rightMate]
  simp only [← ExactPairing.comp_rightMate, Category.id_comp, Category.comp_id]

private lemma coevaluation_w :
    let d : F ⊡ G :=
      { fst := x.fstᘁ
        snd := x.sndᘁ
        iso := dualIso x }
    F.map (η_ x.fst x.fstᘁ) ≫ (x ⊗ d).iso.hom =
      (𝟙_ (F ⊡ G)).iso.hom ≫ G.map (η_ x.snd x.sndᘁ) := by
  let : HasRightDual (F.obj x.fst) :=
    { rightDual := F.obj (x.fstᘁ), exact := F.mapExactPairing x.fst x.fstᘁ }
  let : HasRightDual (G.obj x.snd) :=
    { rightDual := G.obj (x.sndᘁ), exact := G.mapExactPairing x.snd x.sndᘁ }
  intro d
  simp only [d, dualIso_hom, tensorUnit_iso, tensorObj_iso, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    Category.assoc]
  refine (cancel_epi (Functor.LaxMonoidal.ε F)).mp ?_
  refine (cancel_mono (Functor.OplaxMonoidal.δ G x.snd x.sndᘁ)).mp ?_
  simp only [Functor.Monoidal.ε_η_assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have h := x.iso.coevaluation_comp_hom_tensorHom_rightAdjointMate_inv
  rw [← reassoc_of% (F.mapExactPairing_coevaluation x.fst x.fstᘁ),
    ← G.mapExactPairing_coevaluation x.snd x.sndᘁ]
  rw [TauCeti.rightAdjointMate_eq_rightMate] at h
  exact h

private lemma evaluation_w :
    let d : F ⊡ G :=
      { fst := x.fstᘁ
        snd := x.sndᘁ
        iso := dualIso x }
    F.map (ε_ x.fst x.fstᘁ) ≫ (𝟙_ (F ⊡ G)).iso.hom =
      (d ⊗ x).iso.hom ≫ G.map (ε_ x.snd x.sndᘁ) := by
  let : HasRightDual (F.obj x.fst) :=
    { rightDual := F.obj (x.fstᘁ), exact := F.mapExactPairing x.fst x.fstᘁ }
  let : HasRightDual (G.obj x.snd) :=
    { rightDual := G.obj (x.sndᘁ), exact := G.mapExactPairing x.snd x.sndᘁ }
  intro d
  simp only [d, dualIso_hom, tensorUnit_iso, tensorObj_iso, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    Category.assoc]
  refine (cancel_epi (Functor.LaxMonoidal.μ F x.fstᘁ x.fst)).mp ?_
  refine (cancel_mono (Functor.OplaxMonoidal.η G)).mp ?_
  simp only [Functor.Monoidal.μ_δ_assoc, Category.assoc, Functor.Monoidal.ε_η, Category.comp_id]
  have h := x.iso.rightAdjointMate_inv_tensorHom_hom_comp_evaluation
  rw [← F.mapExactPairing_evaluation x.fst x.fstᘁ, ← G.mapExactPairing_evaluation x.snd x.sndᘁ]
  rw [TauCeti.rightAdjointMate_eq_rightMate] at h
  exact h.symm

/-- Each object of `F ⊡ G` has a right dual formed componentwise from the right duals of its
projections. -/
noncomputable instance instHasRightDual : HasRightDual x where
  rightDual :=
    { fst := x.fstᘁ
      snd := x.sndᘁ
      iso := dualIso x }
  exact :=
    { coevaluation' := ⟨η_ x.fst x.fstᘁ, η_ x.snd x.sndᘁ, by exact coevaluation_w x⟩
      evaluation' := ⟨ε_ x.fst x.fstᘁ, ε_ x.snd x.sndᘁ, by exact evaluation_w x⟩
      coevaluation_evaluation' := hom_ext (ExactPairing.coevaluation_evaluation _ _)
        (ExactPairing.coevaluation_evaluation _ _)
      evaluation_coevaluation' := hom_ext (ExactPairing.evaluation_coevaluation _ _)
        (ExactPairing.evaluation_coevaluation _ _) }

@[simp] lemma rightDual_fst : xᘁ.fst = x.fstᘁ := rfl
@[simp] lemma rightDual_snd : xᘁ.snd = x.sndᘁ := rfl

@[simp] lemma rightDual_iso :
    xᘁ.iso = dualIso x := (rfl)

@[simp] lemma coevaluation_fst :
    (η_ x xᘁ).fst = η_ x.fst x.fstᘁ := rfl

@[simp] lemma coevaluation_snd :
    (η_ x xᘁ).snd = η_ x.snd x.sndᘁ := rfl

@[simp] lemma evaluation_fst :
    (ε_ x xᘁ).fst = ε_ x.fst x.fstᘁ := rfl

@[simp] lemma evaluation_snd :
    (ε_ x xᘁ).snd = ε_ x.snd x.sndᘁ := rfl

@[simp] lemma rightAdjointMate_fst {y : F ⊡ G} [HasRightDual y.fst] [HasRightDual y.snd]
    (f : x ⟶ y) : (fᘁ).fst = f.fstᘁ := by
  simp [rightAdjointMate]

@[simp] lemma rightAdjointMate_snd {y : F ⊡ G} [HasRightDual y.fst] [HasRightDual y.snd]
    (f : x ⟶ y) : (fᘁ).snd = f.sndᘁ := by
  simp [rightAdjointMate]

/-- The categorical pullback of strong monoidal functors between right rigid categories is
right rigid. -/
noncomputable instance instRightRigidCategory [RightRigidCategory A] [RightRigidCategory C] :
    RightRigidCategory (F ⊡ G) where

@[simp] theorem π₁_mapRightDualIso :
    (π₁ F G).mapRightDualIso x (_hFX := inferInstanceAs (HasRightDual x.fst)) =
      Iso.refl x.fstᘁ := by
  apply Iso.ext
  refine ExactPairing.rightHom_ext (X := x.fst) (Y := x.fstᘁ) ?_
  refine ((π₁ F G).mapRightDualIso_hom_whiskerRight_evaluation x
    (_hFX := inferInstanceAs (HasRightDual x.fst))).trans ?_
  -- The projected tensor and unit reduce to the corresponding objects by definition.
  erw [π₁_μ, π₁_η, Category.id_comp, Category.comp_id, Iso.refl_hom, id_whiskerRight,
    Category.id_comp]
  exact evaluation_fst x

@[simp] theorem π₂_mapRightDualIso :
    (π₂ F G).mapRightDualIso x (_hFX := inferInstanceAs (HasRightDual x.snd)) =
      Iso.refl x.sndᘁ := by
  apply Iso.ext
  refine ExactPairing.rightHom_ext (X := x.snd) (Y := x.sndᘁ) ?_
  refine ((π₂ F G).mapRightDualIso_hom_whiskerRight_evaluation x
    (_hFX := inferInstanceAs (HasRightDual x.snd))).trans ?_
  -- The projected tensor and unit reduce to the corresponding objects by definition.
  erw [π₂_μ, π₂_η, Category.id_comp, Category.comp_id, Iso.refl_hom, id_whiskerRight,
    Category.id_comp]
  exact evaluation_snd x


section

variable {X : Type*} [Category* X] [MonoidalCategory X] (K : X ⥤ F ⊡ G)
  [K.Monoidal] (z : X) [HasRightDual z] [HasRightDual (K.obj z).fst] [HasRightDual (K.obj z).snd]

theorem mapIso_mapRightDualIso_fst :
    (π₁ F G).mapIso (K.mapRightDualIso z) =
      (K ⋙ π₁ F G).mapRightDualIso z
        (_hFX := inferInstanceAs (HasRightDual (K.obj z).fst)) := by
  refine Eq.trans ?_ (K.mapRightDualIso_comp (π₁ F G) z
    (hGFX := inferInstanceAs (HasRightDual (K.obj z).fst))).symm
  -- The dual of the projected object reduces to the projection of the componentwise dual.
  erw [π₁_mapRightDualIso (K.obj z), Iso.trans_refl]

theorem mapIso_mapRightDualIso_snd :
    (π₂ F G).mapIso (K.mapRightDualIso z) =
      (K ⋙ π₂ F G).mapRightDualIso z
        (_hFX := inferInstanceAs (HasRightDual (K.obj z).snd)) := by
  refine Eq.trans ?_ (K.mapRightDualIso_comp (π₂ F G) z
    (hGFX := inferInstanceAs (HasRightDual (K.obj z).snd))).symm
  -- The dual of the projected object reduces to the projection of the componentwise dual.
  erw [π₂_mapRightDualIso (K.obj z), Iso.trans_refl]

end

end RightRigid

end Monoidal

section Lift

variable {X : Type*} [Category* X] [MonoidalCategory X]
  {F : A ⥤ B} {G : C ⥤ B} [F.Monoidal] [G.Monoidal]
  (L : X ⥤ A) (R : X ⥤ C) [L.Monoidal] [R.Monoidal]
  (e : L ⋙ F ≅ R ⋙ G) [NatTrans.IsMonoidal e.hom]

/-- The unit compatibility square defining the lifted unit isomorphism. -/
private lemma lift_ε_w :
    F.map (Functor.Monoidal.εIso L).hom ≫ (e.app (𝟙_ X)).hom =
      (𝟙_ (F ⊡ G)).iso.hom ≫ G.map (Functor.Monoidal.εIso R).hom := by
  apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
  have h := NatTrans.IsMonoidal.unit (τ := e.hom)
  simpa only [Functor.LaxMonoidal.comp_ε, Category.assoc, tensorUnit_iso, Iso.trans_hom,
    Iso.symm_hom, Iso.app_hom, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    Functor.Monoidal.ε_η_assoc] using h

/-- The tensor compatibility square defining the lifted tensor isomorphism. -/
private lemma lift_μ_w (x y : X) :
    F.map (Functor.Monoidal.μIso L x y).hom ≫ (e.app (x ⊗ y)).hom =
      ((Functor.Monoidal.μIso F (L.obj x) (L.obj y)).symm ≪≫
        tensorIso (e.app x) (e.app y) ≪≫ Functor.Monoidal.μIso G (R.obj x) (R.obj y)).hom ≫
        G.map (Functor.Monoidal.μIso R x y).hom := by
  apply (cancel_epi (Functor.LaxMonoidal.μ F (L.obj x) (L.obj y))).mp
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) x y
  simpa only [Functor.LaxMonoidal.comp_μ, Category.assoc, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, tensorIso_hom, Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.μ_δ_assoc] using h

/-- A monoidal comparison lifts two strong monoidal functors to the categorical pullback. -/
-- The comparison arrows of the lifted structure compute componentwise.
@[instance_reducible] noncomputable def liftMonoidal :
    ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mkIso (Functor.Monoidal.εIso L) (Functor.Monoidal.εIso R) (lift_ε_w L R e)
      μIso := fun x y ↦ mkIso (Functor.Monoidal.μIso L x y)
        (Functor.Monoidal.μIso R x y) (lift_μ_w L R e x y)
      μIso_hom_natural_left := fun a _ ↦
        hom_ext (Functor.LaxMonoidal.μ_natural_left L a _)
          (Functor.LaxMonoidal.μ_natural_left R a _)
      μIso_hom_natural_right := fun _ a ↦
        hom_ext (Functor.LaxMonoidal.μ_natural_right L _ a)
          (Functor.LaxMonoidal.μ_natural_right R _ a)
      associativity := fun x y z ↦
        hom_ext (Functor.LaxMonoidal.associativity L x y z)
          (Functor.LaxMonoidal.associativity R x y z)
      left_unitality := fun x ↦
        hom_ext (Functor.LaxMonoidal.left_unitality L x) (Functor.LaxMonoidal.left_unitality R x)
      right_unitality := fun x ↦
        hom_ext (Functor.LaxMonoidal.right_unitality L x)
          (Functor.LaxMonoidal.right_unitality R x) }

@[simp] lemma liftMonoidal_ε_fst :
    let := liftMonoidal L R e
    (Functor.LaxMonoidal.ε
      ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩)).fst =
        Functor.LaxMonoidal.ε L := (rfl)

@[simp] lemma liftMonoidal_ε_snd :
    let := liftMonoidal L R e
    (Functor.LaxMonoidal.ε
      ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩)).snd =
        Functor.LaxMonoidal.ε R := (rfl)

@[simp] lemma liftMonoidal_μ_fst (x y : X) :
    let := liftMonoidal L R e
    (Functor.LaxMonoidal.μ
      ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩) x y).fst =
        Functor.LaxMonoidal.μ L x y := (rfl)

@[simp] lemma liftMonoidal_μ_snd (x y : X) :
    let := liftMonoidal L R e
    (Functor.LaxMonoidal.μ
      ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩) x y).snd =
        Functor.LaxMonoidal.μ R x y := (rfl)

@[simp] lemma liftMonoidal_η_fst :
    let := liftMonoidal L R e
    (Functor.OplaxMonoidal.η
      ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩)).fst =
        Functor.OplaxMonoidal.η L := (rfl)

@[simp] lemma liftMonoidal_η_snd :
    let := liftMonoidal L R e
    (Functor.OplaxMonoidal.η
      ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩)).snd =
        Functor.OplaxMonoidal.η R := (rfl)

@[simp] lemma liftMonoidal_δ_fst (x y : X) :
    let := liftMonoidal L R e
    (Functor.OplaxMonoidal.δ
      ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩) x y).fst =
        Functor.OplaxMonoidal.δ L x y := (rfl)

@[simp] lemma liftMonoidal_δ_snd (x y : X) :
    let := liftMonoidal L R e
    (Functor.OplaxMonoidal.δ
      ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩) x y).snd =
        Functor.OplaxMonoidal.δ R x y := (rfl)

theorem liftMonoidal_mapRightDualIso_fst (x : X) [HasRightDual x]
    [hL : HasRightDual (L.obj x)] [hR : HasRightDual (R.obj x)] :
    let := liftMonoidal L R e
    (π₁ F G).mapIso
      (((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩).mapRightDualIso x
        (_hFX := @instHasRightDual _ _ _ _ _ _ _ _ _ F G _ _ _ hL hR)) = L.mapRightDualIso x := by
  let := liftMonoidal L R e
  let K := (CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩
  let : HasRightDual (K.obj x).fst := hL
  let : HasRightDual (K.obj x).snd := hR
  apply Iso.ext
  refine ExactPairing.rightHom_ext (X := L.obj x) (Y := (L.obj x)ᘁ) ?_
  refine Eq.trans ?_ (L.mapRightDualIso_hom_whiskerRight_evaluation x).symm
  have h := congrArg (fun u ↦ u.fst)
    (K.mapRightDualIso_hom_whiskerRight_evaluation x (_hFX := instHasRightDual _))
  simp only [comp_fst, whiskerRight_fst, evaluation_fst] at h
  exact h

theorem liftMonoidal_mapRightDualIso_snd (x : X) [HasRightDual x]
    [hL : HasRightDual (L.obj x)] [hR : HasRightDual (R.obj x)] :
    let := liftMonoidal L R e
    (π₂ F G).mapIso
      (((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩).mapRightDualIso x
        (_hFX := @instHasRightDual _ _ _ _ _ _ _ _ _ F G _ _ _ hL hR)) = R.mapRightDualIso x := by
  let := liftMonoidal L R e
  let K := (CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩
  let : HasRightDual (K.obj x).fst := hL
  let : HasRightDual (K.obj x).snd := hR
  apply Iso.ext
  refine ExactPairing.rightHom_ext (X := R.obj x) (Y := (R.obj x)ᘁ) ?_
  refine Eq.trans ?_ (R.mapRightDualIso_hom_whiskerRight_evaluation x).symm
  have h := congrArg (fun u ↦ u.snd)
    (K.mapRightDualIso_hom_whiskerRight_evaluation x (_hFX := instHasRightDual _))
  simp only [comp_snd, whiskerRight_snd, evaluation_snd] at h
  exact h

end Lift

section Braided

variable [BraidedCategory A] [BraidedCategory B] [BraidedCategory C]
  (F : A ⥤ B) (G : C ⥤ B) [F.Braided] [G.Braided]

/-- The componentwise braiding on the categorical pullback of braided monoidal functors. -/
noncomputable instance instBraidedCategory : BraidedCategory (F ⊡ G) where
  braiding x y :=
    mkIso (β_ x.fst y.fst) (β_ x.snd y.snd) <| by
      simp only [tensorObj_iso, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
        Functor.Monoidal.μIso_inv, tensorIso_hom, Category.assoc]
      rw [← Functor.δ_braiding_assoc, Functor.LaxBraided.braided,
        BraidedCategory.braiding_naturality_assoc]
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
@[simp] lemma braiding_inv_fst (x y : F ⊡ G) : (β_ x y).inv.fst = (β_ x.fst y.fst).inv := rfl
@[simp] lemma braiding_inv_snd (x y : F ⊡ G) : (β_ x y).inv.snd = (β_ x.snd y.snd).inv := rfl

/-- The first projection from `F ⊡ G` is braided monoidal. -/
noncomputable instance instBraidedπ₁ : (π₁ F G).Braided where
  braided _ _ := by
    simp only [π₁_μ, π₁_map, braiding_hom_fst]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The second projection from `F ⊡ G` is braided monoidal. -/
noncomputable instance instBraidedπ₂ : (π₂ F G).Braided where
  braided _ _ := by
    simp only [π₂_μ, π₂_map, braiding_hom_snd]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The lift of a pair of braided functors is braided for its componentwise monoidal structure. -/
@[instance_reducible, expose]
noncomputable def liftBraided {X : Type*} [Category* X] [MonoidalCategory X]
    [BraidedCategory X] (L : X ⥤ A) (R : X ⥤ C) [L.Braided] [R.Braided]
    (e : L ⋙ F ≅ R ⋙ G) [NatTrans.IsMonoidal e.hom] :
    ((CatCommSqOver.toFunctorToCategoricalPullback F G X).obj ⟨L, R, e⟩).Braided :=
  let := liftMonoidal L R e
  { braided := fun x y ↦ by
      apply hom_ext
      · rw [comp_fst, comp_fst, liftMonoidal_μ_fst, liftMonoidal_μ_fst, braiding_hom_fst]
        exact Functor.LaxBraided.braided (F := L) x y
      · rw [comp_snd, comp_snd, liftMonoidal_μ_snd, liftMonoidal_μ_snd, braiding_hom_snd]
        exact Functor.LaxBraided.braided (F := R) x y }

/-- The categorical pullback of braided monoidal functors between braided right rigid categories
is rigid. -/
noncomputable instance instRigidCategory
    [RightRigidCategory A] [RightRigidCategory C] :
    RigidCategory (F ⊡ G) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

end Braided

section Symmetric

/-- The categorical pullback of braided functors between symmetric monoidal categories is
symmetric monoidal. -/
noncomputable instance instSymmetricCategory
    [SymmetricCategory A] [BraidedCategory B] [SymmetricCategory C]
    (F : A ⥤ B) (G : C ⥤ B) [F.Braided] [G.Braided] :
    SymmetricCategory (F ⊡ G) where
  symmetry x y := hom_ext
    (by exact SymmetricCategory.symmetry x.fst y.fst)
    (by exact SymmetricCategory.symmetry x.snd y.snd)

end Symmetric

end CategoryTheory.Limits.CategoricalPullback
