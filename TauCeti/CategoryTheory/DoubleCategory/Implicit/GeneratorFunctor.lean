/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.Functor
public import TauCeti.CategoryTheory.DoubleCategory.Representation.Basic

/-!
# Implicit double functors on generator hom-categories

A generator-preserving double functor acts on the hom-categories of horizontal generators.
Its action on 2-cells is the original cell map, with singleton and empty boundaries
transported. Singleton inclusion intertwines this action with the functor on path
hom-categories through a natural isomorphism. Identity and composition of double functors
are preserved as equalities of functors.

Transposition supplies the action on vertical generators. These local functors retain all
globular cells between singleton paths and provide the hom-category action of functors on
represented generator bicategories. They require no representation choices.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

namespace TauCeti.ImplicitDoubleFunctor

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct
variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  (F : ImplicitDoubleFunctor D₁ D₂)

/-- The action on singleton globular hom-categories, retaining the given generator map.
The body is exposed so mapped generators compute in the types of mapped 2-cells. -/
@[expose]
def horizontalGeneratorFunctor (a b : O₁) :
    D₁.HorizontalGenerator a b ⥤ D₂.HorizontalGenerator (F.obj a) (F.obj b) where
  obj f := F.hGenerator f
  map {f g} α := InducedCategory.homMk ⟨(F.map α.hom.cell).cast
    (F.hMap_toPath f) (F.hMap_toPath g) (F.vMap_id a) (F.vMap_id b)⟩
  map_id f := by
    apply InducedCategory.hom_ext
    apply HorizontalGlobular.hom_ext
    simp [HorizontalGlobular.id_cell]
  map_comp α β := by
    apply InducedCategory.hom_ext
    apply HorizontalGlobular.hom_ext
    erw [HorizontalGlobular.comp_cell, StrictDoubleFunctor.map_cast, StrictDoubleFunctor.map_vComp]
    simp only [InducedCategory.homMk_hom, InducedCategory.comp_hom,
      HorizontalGlobular.comp_cell]
    simp only [vComp_cast_cast, Cell.cast_cast]

@[simp]
theorem horizontalGeneratorFunctor_obj (a b : O₁) (f : D₁.HorizontalGenerator a b) :
    (F.horizontalGeneratorFunctor a b).obj f = F.hGenerator f := (rfl)

/-- The underlying square is mapped and its four boundaries are identified. -/
@[simp]
theorem horizontalGeneratorFunctor_map_hom_cell {a b : O₁}
    {f g : D₁.HorizontalGenerator a b} (α : f ⟶ g) :
    ((F.horizontalGeneratorFunctor a b).map α).hom.cell =
      (F.map α.hom.cell).cast (F.hMap_toPath f) (F.hMap_toPath g)
        (F.vMap_id a) (F.vMap_id b) := (rfl)

/-- If `F.horizontalGeneratorFunctor` sends a morphism `α` to a conjugate of `β` by equality
morphisms, then `F.map` sends the underlying cell of `α` to the transported cell of `β`. -/
theorem map_cell_of_horizontalGeneratorFunctor_map_eq {a b : O₁}
    {f g : D₁.HorizontalGenerator a b} {f' g' : D₂.HorizontalGenerator (F.obj a) (F.obj b)}
    {α : f ⟶ g} {β : f' ⟶ g'}
    {hf : F.hGenerator f = f'} {hg : g' = F.hGenerator g}
    (h : (F.horizontalGeneratorFunctor a b).map α =
      @eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _ hf ≫
        β ≫ @eqToHom (D₂.HorizontalGenerator (F.obj a) (F.obj b)) inferInstance _ _ hg) :
    F.map α.hom.cell =
      β.hom.cell.cast
        ((F.hMap_toPath f).trans (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hf)).symm
        ((F.hMap_toPath g).trans (congrArg (@Quiver.Hom.toPath O₂ H₂ _ _) hg.symm)).symm
        (F.vMap_id a).symm (F.vMap_id b).symm := by
  have hc := congrArg (fun γ ↦ γ.hom.cell) h
  simp only [InducedCategory.comp_hom, horizontalGeneratorFunctor_map_hom_cell,
    StrictDoubleCategory.horizontalGenerator_eqToHom_hom,
    HorizontalGlobular.eqToHom_comp_eqToHom_cell] at hc
  exact eq_of_heq ((Cell.cast_heq ..).symm.trans
    ((heq_of_eq hc).trans ((Cell.cast_heq ..).trans (Cell.cast_heq ..).symm)))

/-- Singleton inclusion intertwines the generator and path actions. The components are
exactly the equalities expressing preservation of singleton paths. -/
def horizontalGeneratorComparison (a b : O₁) :
    F.horizontalGeneratorFunctor a b ⋙ D₂.singletonFunctor (F.obj a) (F.obj b) ≅
      D₁.singletonFunctor a b ⋙ F.toStrictDoubleFunctor.horizontalGlobularFunctor a b :=
  NatIso.ofComponents (fun f ↦ eqToIso (HorizontalGlobular.ext (F.hMap_toPath f)).symm) (by
    intro f g α
    apply (eqToIso (HorizontalGlobular.ext (F.hMap_toPath f))).eq_inv_comp.mpr
    apply HorizontalGlobular.hom_ext
    dsimp only [Functor.comp_map, singletonFunctor, inducedFunctor_map,
      horizontalGeneratorFunctor, Functor.toPrefunctor, eqToIso]
    erw [HorizontalGlobular.eqToHom_comp_eqToHom_cell,
      StrictDoubleFunctor.horizontalGlobularFunctor_map_cell]
    erw [InducedCategory.homMk_hom, Cell.cast_cast]
    rfl)

@[simp]
theorem horizontalGeneratorComparison_hom_app (a b : O₁) (f : D₁.HorizontalGenerator a b) :
    (F.horizontalGeneratorComparison a b).hom.app f =
      eqToHom (HorizontalGlobular.ext (F.hMap_toPath f)).symm := (rfl)

@[simp]
theorem horizontalGeneratorComparison_inv_app (a b : O₁) (f : D₁.HorizontalGenerator a b) :
    (F.horizontalGeneratorComparison a b).inv.app f =
      eqToHom (HorizontalGlobular.ext (F.hMap_toPath f)) := (rfl)

/-- The identity double functor acts identically on generator hom-categories. -/
@[simp]
theorem id_horizontalGeneratorFunctor (a b : O₁) :
    (id D₁).horizontalGeneratorFunctor a b = 𝟭 (D₁.HorizontalGenerator a b) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro f g α
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  apply HorizontalGlobular.hom_ext
  rfl

/-- The action on generator hom-categories respects composition of double functors. -/
@[simp]
theorem comp_horizontalGeneratorFunctor
    {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
    {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃}
    (G : ImplicitDoubleFunctor D₂ D₃) (a b : O₁) :
    (F.comp G).horizontalGeneratorFunctor a b =
      F.horizontalGeneratorFunctor a b ⋙ G.horizontalGeneratorFunctor (F.obj a) (F.obj b) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro f g α
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply InducedCategory.hom_ext
  apply HorizontalGlobular.hom_ext
  dsimp only [Functor.comp_map, horizontalGeneratorFunctor, Functor.toPrefunctor,
    ImplicitDoubleFunctor.comp, StrictDoubleFunctor.comp]
  erw [StrictDoubleFunctor.map_cast]
  simp only [Cell.cast_cast]

/-- The action on vertical generator hom-categories, read from left to right. The body is
exposed so mapped generators compute in the types of mapped cells. -/
@[expose]
def verticalGeneratorFunctor (a b : O₁) :
    D₁.transpose.HorizontalGenerator a b ⥤
      D₂.transpose.HorizontalGenerator (F.obj a) (F.obj b) :=
  F.transpose.horizontalGeneratorFunctor a b

@[simp]
theorem verticalGeneratorFunctor_obj (a b : O₁) (f : D₁.transpose.HorizontalGenerator a b) :
    (F.verticalGeneratorFunctor a b).obj f = F.vGenerator f := (rfl)

/-- The vertical action maps the original square and identifies its empty horizontal
boundaries and singleton vertical boundaries. -/
@[simp]
theorem verticalGeneratorFunctor_map_hom_cell {a b : O₁}
    {f g : D₁.transpose.HorizontalGenerator a b} (α : f ⟶ g) :
    ((F.verticalGeneratorFunctor a b).map α).hom.cell =
      (F.map α.hom.cell).cast (F.hMap_id a) (F.hMap_id b)
        (F.vMap_toPath f) (F.vMap_toPath g) := by
  have h := F.transpose.horizontalGeneratorFunctor_map_hom_cell α
  dsimp only [verticalGeneratorFunctor, ImplicitDoubleFunctor.transpose,
    StrictDoubleFunctor.transpose] at h ⊢
  erw [DoubleCategoryStruct.transpose_cast] at h
  exact h

/-- Singleton inclusion intertwines the vertical generator and vertical path actions. -/
def verticalGeneratorComparison (a b : O₁) :
    F.verticalGeneratorFunctor a b ⋙ D₂.transpose.singletonFunctor (F.obj a) (F.obj b) ≅
      D₁.transpose.singletonFunctor a b ⋙
        F.toStrictDoubleFunctor.transpose.horizontalGlobularFunctor a b :=
  F.transpose.horizontalGeneratorComparison a b

@[simp]
theorem verticalGeneratorComparison_hom_app (a b : O₁)
    (f : D₁.transpose.HorizontalGenerator a b) :
    (F.verticalGeneratorComparison a b).hom.app f =
      eqToHom (HorizontalGlobular.ext (F.vMap_toPath f)).symm := (rfl)

@[simp]
theorem verticalGeneratorComparison_inv_app (a b : O₁)
    (f : D₁.transpose.HorizontalGenerator a b) :
    (F.verticalGeneratorComparison a b).inv.app f =
      eqToHom (HorizontalGlobular.ext (F.vMap_toPath f)) := (rfl)

/-- The identity double functor acts identically on vertical generator hom-categories. -/
@[simp]
theorem id_verticalGeneratorFunctor (a b : O₁) :
    (id D₁).verticalGeneratorFunctor a b = 𝟭 (D₁.transpose.HorizontalGenerator a b) :=
  id_horizontalGeneratorFunctor a b

/-- The vertical generator action respects composition of double functors. -/
@[simp]
theorem comp_verticalGeneratorFunctor
    {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
    {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃}
    (G : ImplicitDoubleFunctor D₂ D₃) (a b : O₁) :
    (F.comp G).verticalGeneratorFunctor a b =
      F.verticalGeneratorFunctor a b ⋙ G.verticalGeneratorFunctor (F.obj a) (F.obj b) := by
  have h := comp_horizontalGeneratorFunctor F.transpose G.transpose a b
  -- Transposition and composition agree on all data; their preservation proofs are irrelevant.
  convert h using 1
  rfl

end TauCeti.ImplicitDoubleFunctor
