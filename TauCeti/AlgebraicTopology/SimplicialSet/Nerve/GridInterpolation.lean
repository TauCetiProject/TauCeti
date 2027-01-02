/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FamilyGrid
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridEvaluation
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridIso
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.GridParameters

/-!
# Interpolating families of cartesianizations

Interpolation of an arbitrary marked grid produces marked grids. On the box
subcomplex their pullback comparisons are monomorphisms. Starting instead
with a monic grid yields monic grids everywhere and cartesian grids on the box.
All maps allow the cartesianization to vary over its entire nerve.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Lemma 5.27, Construction 5.28 and Lemma 5.32.
-/

@[expose] public section

open CategoryTheory Cartesianization Cartesianization.Shape MonoidalCategory

universe u v

namespace TauCeti

noncomputable section

variable {C : Type u} [Category.{v} C] {E₁ E₂ : MorphismProperty C}
    {P : Type} [LinearOrder P] [OrderTop P] [OrderBot P] [Finite P] {F : P × P ⥤ C}
    [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange]
    (h₁ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₁ p → (E₁ (q ≫ p) ↔ E₁ q))
    (h₂ : ∀ ⦃X Y Z⦄ (q : X ⟶ Y) (p : Y ⟶ Z), E₂ p → (E₂ (q ≫ p) ↔ E₂ q))

open GridParameters

/-- Evaluate the interpolated grid on the whole parameter space. -/
def IsMarkedGrid.interpolate (hF : IsMarkedGrid E₁ E₂ F) :
    nerve (GridKart F) ⊗ space P ⟶ commutingGridNerve C E₁ E₂ where
  app n := TypeCat.ofHom fun a ↦ by
    let k : Fin (n.unop.len + 1) ⥤ GridKart F := a.1
    let z : GridParameters P n.unop.len := a.2.down
    refine ⟨familyGrid k z.grid, ?_⟩
    exact (hF.eval h₁ h₂ (k.obj 0) z.grid (by intros; simp) (by intros; simp)).of_iso
      (familyGridIso _ k z.grid)
  naturality _ _ _ := rfl

/-- On the box, every comparison to a pullback is monic. -/
def IsMarkedGrid.interpolateBox (hF : IsMarkedGrid E₁ E₂ F) :
    nerve (GridKart F) ⊗ (box P : SSet) ⟶ monicGridNerve C E₁ E₂ where
  app n := TypeCat.ofHom fun a ↦ by
    let k : Fin (n.unop.len + 1) ⥤ GridKart F := a.1
    let z : GridParameters P n.unop.len := a.2.val.down
    have hz : InBox z.p z.q z.x := a.2.property
    refine ⟨familyGrid k z.grid, ?_⟩
    exact (hF.eval_monic h₁ h₂ (k.obj 0) z.grid (by intros; simp) (by intros; simp)
      (fun _ _ _ _ hi hj ↦ hz.interpolate_inf hi hj)).of_iso (familyGridIso _ k z.grid)
  naturality _ _ _ := rfl

omit [OrderBot P] [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    [E₁.IsStableUnderBaseChange] [E₂.IsStableUnderBaseChange] in
/-- A jointly monic pair is obtained by fixing complementary projected coordinates. -/
lemma IsMonicGrid.hom_ext_of_projection (hF : IsMonicGrid E₁ E₂ F) (A : GridKart F)
    {S U V : Shape (P × P)} {f : S ⟶ U} {g : S ⟶ V}
    (hu : (π _ S).1 = (π _ U).1) (hv : (π _ S).2 = (π _ V).2)
    {T : C} (a b : T ⟶ A.diagram.obj S)
    (e : a ≫ A.diagram.map f = b ≫ A.diagram.map f)
    (e' : a ≫ A.diagram.map g = b ≫ A.diagram.map g) : a = b := by
  have h : S ≤ U ⊓ V := le_inf (leOfHom f) (leOfHom g)
  have he : π _ S = π _ (U ⊓ V) := by
    refine le_antisymm ((π _).monotone h) ?_
    rw [π_inf]
    exact ⟨hu ▸ inf_le_left, hv ▸ inf_le_right⟩
  have := hF.mono_of_π_eq A h he
  rw [← cancel_mono (A.diagram.map (homOfLE h))]
  apply (A.isCartesianization.isExact U V).hom_ext
  · rw [Category.assoc, Category.assoc, ← A.diagram.map_comp]
    exact e
  · rw [Category.assoc, Category.assoc, ← A.diagram.map_comp]
    exact e'

/-- A monic grid evaluates to monic grids throughout the parameter space. -/
def IsMonicGrid.interpolate (hF : IsMonicGrid E₁ E₂ F) :
    nerve (GridKart F) ⊗ space P ⟶ monicGridNerve C E₁ E₂ where
  app n := TypeCat.ofHom fun a ↦ by
    let k : Fin (n.unop.len + 1) ⥤ GridKart F := a.1
    let z : GridParameters P n.unop.len := a.2.down
    refine ⟨familyGrid k z.grid, IsMonicGrid.of_iso ?_ (familyGridIso (k.obj 0) k z.grid)⟩
    refine ⟨hF.toIsMarkedGrid.eval h₁ h₂ (k.obj 0) z.grid (by intros; simp)
      (by intros; simp), ?_⟩
    intro i i' j j' hi hj T a b e e'
    exact hF.hom_ext_of_projection (k.obj 0)
      (S := z.grid.obj (i,j)) (U := z.grid.obj (i,j')) (V := z.grid.obj (i',j))
      (f := z.grid.map (𝟙 i, homOfLE hj)) (g := z.grid.map (homOfLE hi, 𝟙 j))
      (by simp) (by simp) a b e e'
  naturality _ _ _ := rfl

/-- A monic grid yields cartesian grids on the box. -/
def IsMonicGrid.interpolateBox (hF : IsMonicGrid E₁ E₂ F) :
    nerve (GridKart F) ⊗ (box P : SSet) ⟶ cartesianNerve C E₁ E₂ where
  app n := TypeCat.ofHom fun a ↦ by
    let k : Fin (n.unop.len + 1) ⥤ GridKart F := a.1
    let z : GridParameters P n.unop.len := a.2.val.down
    have hz : InBox z.p z.q z.x := a.2.property
    refine ⟨familyGrid k z.grid, ?_⟩
    exact (hF.eval_cartesian h₁ h₂ (k.obj 0) z.grid (by intros; simp) (by intros; simp)
      (fun _ _ _ _ hi hj ↦ hz.interpolate_inf hi hj)).of_iso (familyGridIso _ k z.grid)
  naturality _ _ _ := rfl

@[reassoc]
lemma IsMarkedGrid.interpolateBox_comp (hF : IsMarkedGrid E₁ E₂ F) :
    hF.interpolateBox h₁ h₂ ≫ monicGridNerveToCommutingGridNerve C E₁ E₂ =
      nerve (GridKart F) ◁ (box P).ι ≫ hF.interpolate h₁ h₂ := rfl

@[reassoc]
lemma IsMonicGrid.interpolateBox_comp (hF : IsMonicGrid E₁ E₂ F) :
    hF.interpolateBox h₁ h₂ ≫ cartesianNerveToMonicGridNerve C E₁ E₂ =
      nerve (GridKart F) ◁ (box P).ι ≫ hF.interpolate h₁ h₂ := rfl

@[reassoc]
lemma IsMonicGrid.interpolate_comp (hF : IsMonicGrid E₁ E₂ F) :
    hF.interpolate h₁ h₂ ≫ monicGridNerveToCommutingGridNerve C E₁ E₂ =
      hF.toIsMarkedGrid.interpolate h₁ h₂ := rfl

end

end TauCeti
