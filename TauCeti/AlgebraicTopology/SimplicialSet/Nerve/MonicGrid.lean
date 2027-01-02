/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CommutingGrid
public import TauCeti.CategoryTheory.Cartesianization.Comparison
public import TauCeti.CategoryTheory.Cartesianization.GridKart

/-!
# Grids with monic pullback comparisons

In a monic grid the two maps out of the initial corner of each rectangle are
jointly monic. Thus the comparison to the pullback, when it exists, is monic.
The nerve of such grids lies between the cartesian and commuting grid nerves.
In a cartesianization of a monic grid, the interior generators are monic, so
meet squares with complementary coordinates fixed are pullbacks.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.27.
-/

@[expose] public section

open CategoryTheory

universe u v w w'

namespace TauCeti

section

variable {C : Type u} [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- A marked grid whose horizontal and vertical maps out of each corner are jointly monic. -/
structure IsMonicGrid {ι : Type w} {κ : Type w'} [Preorder ι] [Preorder κ] (F : ι × κ ⥤ C) :
    Prop extends IsMarkedGrid E₁ E₂ F where
  /-- The two sides starting at the same vertex determine a map to that vertex. -/
  hom_ext : ∀ ⦃i i' : ι⦄ ⦃j j' : κ⦄ (hi : i ≤ i') (hj : j ≤ j') ⦃T : C⦄
    (a b : T ⟶ F.obj (i, j)),
    a ≫ F.map ((𝟙 i, homOfLE hj) : ((i, j) : ι × κ) ⟶ (i, j')) =
      b ≫ F.map (𝟙 i, homOfLE hj) →
    a ≫ F.map ((homOfLE hi, 𝟙 j) : ((i, j) : ι × κ) ⟶ (i', j)) =
      b ≫ F.map (homOfLE hi, 𝟙 j) → a = b

variable {E₁ E₂} {ι : Type w} {κ : Type w'} [Preorder ι] [Preorder κ] {F : ι × κ ⥤ C}

/-- Joint monicity is preserved by reindexing in both coordinates. -/
lemma IsMonicGrid.prod_comp {ι' : Type*} {κ' : Type*} [Preorder ι'] [Preorder κ']
    (hF : IsMonicGrid E₁ E₂ F) {f : ι' → ι} {g : κ' → κ} (hf : Monotone f) (hg : Monotone g) :
    IsMonicGrid E₁ E₂ (hf.functor.prod hg.functor ⋙ F) where
  toIsMarkedGrid := hF.toIsMarkedGrid.prod_comp hf hg
  hom_ext _ _ _ _ hi hj _ a b := hF.hom_ext (hf hi) (hg hj) a b

/-- The projections of each pullback square are jointly monic. -/
lemma IsCartesianGrid.isMonicGrid (hF : IsCartesianGrid E₁ E₂ F) : IsMonicGrid E₁ E₂ F where
  toIsMarkedGrid := hF.isMarkedGrid
  hom_ext _ _ _ _ hi hj _ _ _ := (hF.isPullback hi hj).hom_ext

end

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- The simplicial set of marked grids with jointly monic outgoing sides. -/
def monicGridNerve : SSet.{max u v} where
  obj n := {F : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) ⥤ C // IsMonicGrid E₁ E₂ F}
  map θ := TypeCat.ofHom fun F ↦
    ⟨θ.unop.toOrderHom.monotone.functor.prod θ.unop.toOrderHom.monotone.functor ⋙ F.val,
      F.property.prod_comp θ.unop.toOrderHom.monotone θ.unop.toOrderHom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Include cartesian grids among monic grids. -/
def cartesianNerveToMonicGridNerve : cartesianNerve C E₁ E₂ ⟶ monicGridNerve C E₁ E₂ where
  app _ := TypeCat.ofHom fun F ↦ ⟨F.val, F.property.isMonicGrid⟩
  naturality _ _ _ := rfl

/-- Forget the joint monicity condition. -/
def monicGridNerveToCommutingGridNerve :
    monicGridNerve C E₁ E₂ ⟶ commutingGridNerve C E₁ E₂ where
  app _ := TypeCat.ofHom fun F ↦ ⟨F.val, F.property.toIsMarkedGrid⟩
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
lemma cartesianNerveToMonicGridNerve_comp_monicGridNerveToCommutingGridNerve :
    cartesianNerveToMonicGridNerve C E₁ E₂ ≫ monicGridNerveToCommutingGridNerve C E₁ E₂ =
      cartesianNerveToCommutingGridNerve C E₁ E₂ := rfl

instance : Mono (cartesianNerveToMonicGridNerve C E₁ E₂) :=
  mono_of_mono_fac
    (cartesianNerveToMonicGridNerve_comp_monicGridNerveToCommutingGridNerve C E₁ E₂)

instance : Mono (monicGridNerveToCommutingGridNerve C E₁ E₂) :=
  (NatTrans.mono_iff_mono_app _).mpr fun n ↦ (mono_iff_injective _).mpr fun _ _ h ↦
    Subtype.ext (congrArg (fun F : (commutingGridNerve C E₁ E₂).obj n ↦ F.val) h)

variable {C E₁ E₂}

@[simp]
lemma monicGridNerve_map_apply_coe {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (F : (monicGridNerve C E₁ E₂).obj m) :
    ((monicGridNerve C E₁ E₂).map θ F).val =
      θ.unop.toOrderHom.monotone.functor.prod θ.unop.toOrderHom.monotone.functor ⋙ F.val := rfl

@[simp]
lemma cartesianNerveToMonicGridNerve_app_apply_coe {n : SimplexCategoryᵒᵖ}
    (F : (cartesianNerve C E₁ E₂).obj n) :
    ((cartesianNerveToMonicGridNerve C E₁ E₂).app n F).val = F.val := rfl

@[simp]
lemma monicGridNerveToCommutingGridNerve_app_apply_coe {n : SimplexCategoryᵒᵖ}
    (F : (monicGridNerve C E₁ E₂).obj n) :
    ((monicGridNerveToCommutingGridNerve C E₁ E₂).app n F).val = F.val := rfl

open Cartesianization Shape

namespace IsMonicGrid

variable {P R : Type w} [LinearOrder P] [OrderTop P] [LinearOrder R] [OrderTop R] {F : P × R ⥤ C}

private def JointAt {S : Type w} [PartialOrder S] (D : S ⥤ C) {x y z : S}
    (hy : x ≤ y) (hz : x ≤ z) : Prop :=
  ∀ ⦃T : C⦄ (a b : T ⟶ D.obj x), a ≫ D.map (homOfLE hy) = b ≫ D.map (homOfLE hy) →
    a ≫ D.map (homOfLE hz) = b ≫ D.map (homOfLE hz) → a = b

/-- At an interior point both outgoing maps to the terminal edges factor
through the strict upper set, so its generator is monic. -/
lemma mono_generator (hF : IsMonicGrid E₁ E₂ F) (A : GridKart F)
    (x : P × R) (hi : x.1 ≠ ⊤) (hj : x.2 ≠ ⊤) (hx : x ≠ ⊤) :
    Mono (A.diagram.map (homOfLE (principal_le_strict x hx))) := by
  have hy : x < (x.1, ⊤) := Prod.lt_iff.mpr (Or.inr ⟨le_rfl, lt_top_iff_ne_top.mpr hj⟩)
  have hz : x < (⊤, x.2) := Prod.lt_iff.mpr (Or.inl ⟨lt_top_iff_ne_top.mpr hi, le_rfl⟩)
  have hm : JointAt (gridDiagram F) hy.le hz.le := fun _ a b ↦ hF.hom_ext le_top le_top a b
  rw [← Kart.restrict A] at hm
  constructor
  intro T a b e
  have leg (y : P × R) (hxy : x < y) :
      a ≫ A.diagram.map (homOfLE ((principal _).monotone hxy.le)) =
        b ≫ A.diagram.map (homOfLE ((principal _).monotone hxy.le)) := by
    have he : strict x hx ≤ principal _ y := le_principal_iff.mpr hxy
    rw [← homOfLE_comp (principal_le_strict x hx) he, A.diagram.map_comp,
      ← Category.assoc, e, Category.assoc]
  exact hm a b (leg _ hy) (leg _ hz)

variable [Finite P] [Finite R]

/-- A map in a cartesianization of a monic grid is monic if its projection is an identity. -/
lemma mono_of_π_eq (hF : IsMonicGrid E₁ E₂ F) (A : GridKart F) {U V : Shape (P × R)}
    (hUV : U ≤ V) (he : π _ U = π _ V) : Mono (A.diagram.map (homOfLE hUV)) :=
  A.isCartesianization.isExact.mono_of_π_eq hUV he (hF.mono_generator A)

/-- In a cartesianization of a monic grid, meet squares over a common bound
are pullbacks when the two maps to the bound fix complementary coordinates. -/
theorem isPullback_of_inf (hF : IsMonicGrid E₁ E₂ F) (A : GridKart F)
    {U V T : Shape (P × R)} (hu : U ≤ T) (hv : V ≤ T)
    (hu' : (π _ U).2 = (π _ T).2) (hv' : (π _ V).1 = (π _ T).1) :
    IsPullback (A.diagram.map (homOfLE (inf_le_left (a := U) (b := V))))
      (A.diagram.map (homOfLE inf_le_right))
      (A.diagram.map (homOfLE hu)) (A.diagram.map (homOfLE hv)) :=
  A.isCartesianization.isExact.isPullback_of_inf hu hv hu' hv' (hF.mono_generator A)

end IsMonicGrid

end TauCeti
