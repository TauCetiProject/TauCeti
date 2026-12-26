/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Cartesian

/-!
# The nerve of commuting grids

A marked grid is a diagram on a product of preorders whose two directions lie
in prescribed classes of morphisms. Restriction to the diagonal of a cartesian
grid factors through the inclusion into the simplicial set of all marked grids.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Section 5.
-/

@[expose] public section

open CategoryTheory

universe u v w w'

namespace TauCeti

section

variable {C : Type u} [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- A commuting grid marked by `E₁` in the first direction and `E₂` in the second. -/
structure IsMarkedGrid {ι : Type w} {κ : Type w'} [Preorder ι] [Preorder κ] (F : ι × κ ⥤ C) :
    Prop where
  /-- First-coordinate morphisms are marked by `E₁`. -/
  fst_mem : ∀ ⦃i i' : ι⦄ (hi : i ≤ i') (j : κ),
    E₁ (F.map ((homOfLE hi, 𝟙 j) : ((i, j) : ι × κ) ⟶ (i', j)))
  /-- Second-coordinate morphisms are marked by `E₂`. -/
  snd_mem : ∀ (i : ι) ⦃j j' : κ⦄ (hj : j ≤ j'),
    E₂ (F.map ((𝟙 i, homOfLE hj) : ((i, j) : ι × κ) ⟶ (i, j')))

variable {E₁ E₂} {ι : Type w} {κ : Type w'} [Preorder ι] [Preorder κ] {F : ι × κ ⥤ C}

/-- Reindexing either coordinate of a marked grid preserves its markings. -/
lemma IsMarkedGrid.prod_comp {ι' : Type*} {κ' : Type*} [Preorder ι'] [Preorder κ']
    (hF : IsMarkedGrid E₁ E₂ F) {f : ι' → ι} {g : κ' → κ} (hf : Monotone f) (hg : Monotone g) :
    IsMarkedGrid E₁ E₂ (hf.functor.prod hg.functor ⋙ F) where
  fst_mem _ _ hi j := hF.fst_mem (hf hi) (g j)
  snd_mem i _ _ hj := hF.snd_mem (f i) (hg hj)

/-- Forget the pullback condition on a cartesian grid. -/
lemma IsCartesianGrid.isMarkedGrid (hF : IsCartesianGrid E₁ E₂ F) : IsMarkedGrid E₁ E₂ F :=
  ⟨hF.fst_mem, hF.snd_mem⟩

end

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- The simplicial set of marked commuting grids, reindexed in both coordinates at once. -/
def commutingGridNerve : SSet.{max u v} where
  obj n := {F : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) ⥤ C // IsMarkedGrid E₁ E₂ F}
  map θ := TypeCat.ofHom fun F ↦
    ⟨θ.unop.toOrderHom.monotone.functor.prod θ.unop.toOrderHom.monotone.functor ⋙ F.val,
      F.property.prod_comp θ.unop.toOrderHom.monotone θ.unop.toOrderHom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Include the cartesian grids among the marked commuting grids. -/
def cartesianNerveToCommutingGridNerve :
    cartesianNerve C E₁ E₂ ⟶ commutingGridNerve C E₁ E₂ where
  app _ := TypeCat.ofHom fun F ↦ ⟨F.val, F.property.isMarkedGrid⟩
  naturality _ _ _ := rfl

instance : Mono (cartesianNerveToCommutingGridNerve C E₁ E₂) :=
  (NatTrans.mono_iff_mono_app _).mpr fun n ↦ (mono_iff_injective _).mpr fun _ _ h ↦
    Subtype.ext (congrArg (fun F : (commutingGridNerve C E₁ E₂).obj n ↦ F.val) h)

/-- Restrict a marked commuting grid to its diagonal. -/
def commutingGridNerveToNerve : commutingGridNerve C E₁ E₂ ⟶ nerve C where
  app _ := TypeCat.ofHom fun F ↦ Functor.diag _ ⋙ F.val
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma cartesianNerveToCommutingGridNerve_comp_commutingGridNerveToNerve :
    cartesianNerveToCommutingGridNerve C E₁ E₂ ≫ commutingGridNerveToNerve C E₁ E₂ =
      cartesianNerveToNerve C E₁ E₂ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun F ↦
    (cartesianNerveToNerve_app_apply F).symm)

variable {C E₁ E₂}

@[simp]
lemma commutingGridNerve_map_apply_coe {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (F : (commutingGridNerve C E₁ E₂).obj m) :
    ((commutingGridNerve C E₁ E₂).map θ F).val =
      θ.unop.toOrderHom.monotone.functor.prod θ.unop.toOrderHom.monotone.functor ⋙ F.val := rfl

@[simp]
lemma cartesianNerveToCommutingGridNerve_app_apply_coe {n : SimplexCategoryᵒᵖ}
    (F : (cartesianNerve C E₁ E₂).obj n) :
    ((cartesianNerveToCommutingGridNerve C E₁ E₂).app n F).val = F.val := rfl

@[simp]
lemma commutingGridNerveToNerve_app_apply {n : SimplexCategoryᵒᵖ}
    (F : (commutingGridNerve C E₁ E₂).obj n) :
    (commutingGridNerveToNerve C E₁ E₂).app n F = Functor.diag _ ⋙ F.val := rfl

end TauCeti
