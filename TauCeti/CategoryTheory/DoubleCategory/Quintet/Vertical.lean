/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Quintet.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Bicategory
public import TauCeti.CategoryTheory.Bicategory.Co
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# The vertical bicategory of quintets

The vertical globular bicategory of the quintet double category of a strict
bicategory `B` is isomorphic to the 2-cell dual of `B`. A globular square from
`f` to `g` evaluates to a 2-cell from `g` to `f`, after removing its horizontal
identity boundaries. Evaluation and insertion are strictly inverse strict
2-functors, so this identification includes whiskering and coherence.

This is the vertical evaluation used when a double category is presented by
quintet squares. In particular, applying it after the left-adjoint projection
identifies vertical globular cells with reversed maps of left adjoints.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), 75–103: the 2-cell dual of a 2-category.
-/

public section

universe w v u

namespace TauCeti.StrictDoubleCategory.quintet

open CategoryTheory
open scoped Bicategory

variable (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Removing horizontal identity boundaries takes left whiskering to left whiskering. -/
theorem verticalCellEquiv_whiskerLeft_cell {a b c : (quintet B).VerticalBicategory}
    (f : a ⟶ b) {g h : b ⟶ c} (α : g ⟶ h) :
    verticalCellEquiv _ _ (f ◁ α).cell = f.edge ◁ verticalCellEquiv _ _ α.cell := by
  rw [VerticalBicategory.whiskerLeft_cell]
  -- Apply the pasting law with explicit boundaries: the cell carrier comes from the transpose.
  calc
    _ = verticalCellEquiv f.edge f.edge ((quintet B).hId f.edge) ▷ h.edge ≫
        f.edge ◁ verticalCellEquiv g.edge h.edge α.cell :=
      by simpa only [HorizontalBicategory.comp_edge, edgeComp,
        VerticalGlobular.homEquiv_apply] using
          (verticalCellEquiv_vComp ((quintet B).hId f.edge) (VerticalGlobular.homEquiv g h α))
    _ = _ := by
      simp only [verticalCellEquiv_apply, cellEquiv_hId]
      bicategory

/-- Removing horizontal identity boundaries takes right whiskering to right whiskering. -/
theorem verticalCellEquiv_whiskerRight_cell {a b c : (quintet B).VerticalBicategory}
    {f g : a ⟶ b} (α : f ⟶ g) (h : b ⟶ c) :
    verticalCellEquiv _ _ (α ▷ h).cell = verticalCellEquiv _ _ α.cell ▷ h.edge := by
  rw [VerticalBicategory.whiskerRight_cell]
  -- Apply the pasting law with explicit boundaries: the cell carrier comes from the transpose.
  calc
    _ = verticalCellEquiv f.edge g.edge α.cell ▷ h.edge ≫
        f.edge ◁ verticalCellEquiv h.edge h.edge ((quintet B).hId h.edge) :=
      by simpa only [HorizontalBicategory.comp_edge, edgeComp,
        VerticalGlobular.homEquiv_apply] using
          (verticalCellEquiv_vComp (VerticalGlobular.homEquiv f g α) ((quintet B).hId h.edge))
    _ = _ := by
      simp only [verticalCellEquiv_apply, cellEquiv_hId]
      bicategory

/-- Evaluate vertical globular quintet cells in the 2-cell dual. Both 1-cell composition
and whiskering are preserved strictly. -/
@[expose]
def verticalBicategoryEvaluation :
    StrictPseudofunctor (quintet B).VerticalBicategory (TauCeti.Bicategory.Co B) :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.obj⟩
    map f := Opposite.op f.edge
    map₂ {a b} {_ _} α := (verticalGlobularEvaluation a.obj b.obj).map α
    map₂_id f := (verticalGlobularEvaluation _ _).map_id f
    map₂_comp α β := (verticalGlobularEvaluation _ _).map_comp α β
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left f _ _ α := by
      apply Quiver.Hom.unop_inj
      erw [Category.id_comp, Category.comp_id]
      -- The constructor's object maps must compute before the Co whiskering API applies.
      change verticalCellEquiv _ _ ((f ◁ α).cell) =
        f.edge ◁ verticalCellEquiv _ _ α.cell
      exact verticalCellEquiv_whiskerLeft_cell B f α
    map₂_whisker_right α g := by
      apply Quiver.Hom.unop_inj
      erw [Category.id_comp, Category.comp_id]
      -- Compute the constructor's mapped edges before rewriting Co whiskering.
      change verticalCellEquiv _ _ ((α ▷ g).cell) =
        verticalCellEquiv _ _ α.cell ▷ g.edge
      exact verticalCellEquiv_whiskerRight_cell B α g }

@[simp]
theorem verticalBicategoryEvaluation_obj (a : (quintet B).VerticalBicategory) :
    ((verticalBicategoryEvaluation B).obj a).unco = a.obj := (rfl)

@[simp]
theorem verticalBicategoryEvaluation_map {a b : (quintet B).VerticalBicategory} (f : a ⟶ b) :
    Opposite.unop ((verticalBicategoryEvaluation B).map f) = f.edge := (rfl)

/-- Evaluation removes the two horizontal identity boundaries with their unitors. -/
@[simp]
theorem verticalBicategoryEvaluation_map₂_unop {a b : (quintet B).VerticalBicategory}
    {f g : a ⟶ b} (α : f ⟶ g) :
    ((verticalBicategoryEvaluation B).map₂ α).unop = verticalCellEquiv f.edge g.edge α.cell := (rfl)

/-- On each hom-category, vertical bicategory evaluation is the original globular
evaluation functor. -/
theorem verticalBicategoryEvaluation_mapFunctor (a b : (quintet B).VerticalBicategory) :
    (verticalBicategoryEvaluation B).mapFunctor a b =
      verticalGlobularEvaluation a.obj b.obj := (rfl)

/-- Insert reversed 2-cells into vertical globular quintet squares. The object and arrow
maps are exposed because they index the characteristic arrow and cell formulas. -/
@[expose]
def verticalBicategoryInclusion :
    StrictPseudofunctor (TauCeti.Bicategory.Co B) (quintet B).VerticalBicategory :=
  StrictPseudofunctor.mk'' {
    obj a := ⟨a.unco⟩
    map f := ⟨Opposite.unop f⟩
    map₂ {a b} {_ _} α := (fullyFaithfulVerticalGlobularEvaluation a.unco b.unco).preimage α
    map₂_id _ := (fullyFaithfulVerticalGlobularEvaluation _ _).preimage_id
    map₂_comp {a b} {f g h} α β :=
      (fullyFaithfulVerticalGlobularEvaluation a.unco b.unco).preimage_comp
        (X := ⟨Opposite.unop f⟩) (Y := ⟨Opposite.unop g⟩) (Z := ⟨Opposite.unop h⟩) α β
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left {a b c} f g g' α := by
      -- The constructor's reflexive boundary transports compute to identity 2-cells.
      erw [Category.id_comp, Category.comp_id]
      apply (fullyFaithfulVerticalGlobularEvaluation _ _).map_injective
      refine (Functor.FullyFaithful.map_preimage _ _).trans ?_
      apply Quiver.Hom.unop_inj
      refine (TauCeti.Bicategory.Co.unop_whiskerLeft f α).trans ?_
      refine Eq.trans ?_
        (verticalCellEquiv_whiskerLeft_cell B (a := ⟨a.unco⟩) (b := ⟨b.unco⟩)
          (c := ⟨c.unco⟩) ⟨Opposite.unop f⟩
          ((fullyFaithfulVerticalGlobularEvaluation b.unco c.unco).preimage
            (X := ⟨Opposite.unop g⟩) (Y := ⟨Opposite.unop g'⟩) α)).symm
      exact congrArg (fun η ↦ Opposite.unop f ◁ η.unop)
        ((fullyFaithfulVerticalGlobularEvaluation b.unco c.unco).map_preimage
          (X := ⟨Opposite.unop g⟩) (Y := ⟨Opposite.unop g'⟩) α).symm
    map₂_whisker_right {a b c} {f f'} α g := by
      -- The constructor's reflexive boundary transports compute to identity 2-cells.
      erw [Category.id_comp, Category.comp_id]
      apply (fullyFaithfulVerticalGlobularEvaluation _ _).map_injective
      refine (Functor.FullyFaithful.map_preimage _ _).trans ?_
      apply Quiver.Hom.unop_inj
      refine (TauCeti.Bicategory.Co.unop_whiskerRight α g).trans ?_
      refine Eq.trans ?_
        (verticalCellEquiv_whiskerRight_cell B (a := ⟨a.unco⟩) (b := ⟨b.unco⟩)
          (c := ⟨c.unco⟩)
          ((fullyFaithfulVerticalGlobularEvaluation a.unco b.unco).preimage
            (X := ⟨Opposite.unop f⟩) (Y := ⟨Opposite.unop f'⟩) α)
          ⟨Opposite.unop g⟩).symm
      exact congrArg (fun η ↦ η.unop ▷ Opposite.unop g)
        ((fullyFaithfulVerticalGlobularEvaluation a.unco b.unco).map_preimage
          (X := ⟨Opposite.unop f⟩) (Y := ⟨Opposite.unop f'⟩) α).symm }

@[simp]
theorem verticalBicategoryInclusion_obj (a : TauCeti.Bicategory.Co B) :
    ((verticalBicategoryInclusion B).obj a).obj = a.unco := (rfl)

@[simp]
theorem verticalBicategoryInclusion_map {a b : TauCeti.Bicategory.Co B} (f : a ⟶ b) :
    ((verticalBicategoryInclusion B).map f).edge = Opposite.unop f := (rfl)

/-- Insertion fills the horizontal identity boundaries using the inverse cell equivalence. -/
@[simp]
theorem verticalBicategoryInclusion_map₂ {a b : TauCeti.Bicategory.Co B}
    {f g : a ⟶ b} (α : f ⟶ g) :
    ((verticalBicategoryInclusion B).map₂ α).cell =
      (verticalCellEquiv (B := B) (Opposite.unop f) (Opposite.unop g)).symm α.unop := by
  apply (verticalCellEquiv (Opposite.unop f) (Opposite.unop g)).injective
  rw [Equiv.apply_symm_apply]
  exact congrArg Quiver.Hom.unop
    ((fullyFaithfulVerticalGlobularEvaluation a.unco b.unco).map_preimage
      (X := ⟨Opposite.unop f⟩) (Y := ⟨Opposite.unop g⟩) α)

/-- Insertion followed by evaluation is the identity strict 2-functor. -/
@[simp]
theorem verticalBicategoryInclusion_comp_verticalBicategoryEvaluation :
    (verticalBicategoryInclusion B).comp (verticalBicategoryEvaluation B) =
      StrictPseudofunctor.id (TauCeti.Bicategory.Co B) := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    apply heq_of_eq
    apply Quiver.Hom.unop_inj
    exact congrArg Quiver.Hom.unop
      ((fullyFaithfulVerticalGlobularEvaluation a.unco b.unco).map_preimage
        (X := ⟨Opposite.unop f⟩) (Y := ⟨Opposite.unop g⟩) α)

/-- Evaluation followed by insertion recovers every vertical globular square. -/
@[simp]
theorem verticalBicategoryEvaluation_comp_verticalBicategoryInclusion :
    (verticalBicategoryEvaluation B).comp (verticalBicategoryInclusion B) =
      StrictPseudofunctor.id (quintet B).VerticalBicategory := by
  apply StrictPseudofunctor.hext
  · intro a; rfl
  · intro a b f; rfl
  · intro a b f g α
    apply heq_of_eq
    exact (fullyFaithfulVerticalGlobularEvaluation _ _).preimage_map α

end TauCeti.StrictDoubleCategory.quintet
