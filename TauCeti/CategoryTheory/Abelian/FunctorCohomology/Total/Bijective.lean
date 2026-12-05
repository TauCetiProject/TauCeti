/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Comparison

/-!
# Bijectivity criteria and invariance for total Ext comparison maps

Establishes degreewise bijectivity criteria and source/coefficient invariance for
`CategoryTheory.Functor.totalExtComparison`:
* `injective_totalExtComparison_iff`, `surjective_totalExtComparison_iff`,
  `bijective_totalExtComparison_iff`: degreewise injectivity, surjectivity, and bijectivity.
* `bijective_totalExtComparison_iff_of_comm`, `bijective_totalExtComparison_iff_of_isIso`:
  invariance under bijective `TotalExt` source precompositions and source isomorphisms.
* `bijective_totalExtComparison_iff_of_comm_coeff`,
  `bijective_totalExtComparison_iff_of_isIso_coeff`: invariance under compatible coefficient maps
  inducing bijections on `TotalExt` and, in particular, coefficient isomorphisms.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), file `src/Lib/Cohomology/Hodge/CupProduct.lean`
  (`New.Variety.IsCohomEquiv.bijective_pullbackAlong`).
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]

section Degreewise

variable {F N : C ⥤ AddCommGrpCat.{w}} {F' N' : C' ⥤ AddCommGrpCat.{w}}

/-- `totalExtComparison` is injective iff `extComparison` is injective in every degree. -/
lemma injective_totalExtComparison_iff (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    Function.Injective (totalExtComparison.{t, t'} φ β α) ↔
      ∀ n : ℕ, Function.Injective (extComparison.{t, t'} φ β α n) := by
  rw [totalExtComparison_eq_directSum_map, DirectSum.map_injective]

/-- `totalExtComparison` is surjective iff `extComparison` is surjective in every degree. -/
lemma surjective_totalExtComparison_iff (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    Function.Surjective (totalExtComparison.{t, t'} φ β α) ↔
      ∀ n : ℕ, Function.Surjective (extComparison.{t, t'} φ β α n) := by
  rw [totalExtComparison_eq_directSum_map, DirectSum.map_surjective]

/-- `totalExtComparison` is bijective iff `extComparison` is bijective in every degree
(i.e. `IsExtComparisonBijective`). -/
theorem bijective_totalExtComparison_iff (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    Function.Bijective (totalExtComparison.{t, t'} φ β α) ↔
      IsExtComparisonBijective.{t, t'} φ β α := by
  rw [Function.Bijective, injective_totalExtComparison_iff, surjective_totalExtComparison_iff,
    ← forall_and]
  rfl

end Degreewise

section Invariance

/-- Invariance of bijectivity of `totalExtComparison` across a commuting square
`a' ≫ a = b ≫ φ.whiskerLeft γ` whose horizontal maps induce bijections on `TotalExt`. -/
theorem bijective_totalExtComparison_iff_of_comm {F N M : C ⥤ AddCommGrpCat.{w}}
    {F' N' M' : C' ⥤ AddCommGrpCat.{w}} (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M}
    (h : a' ≫ a = b ≫ φ.whiskerLeft γ)
    (ha' : Function.Bijective (TotalExt.comp (Z := F') (TotalExt.mk₀ a')))
    (hγ : Function.Bijective (TotalExt.comp (Z := F) (TotalExt.mk₀ γ))) :
    Function.Bijective (totalExtComparison.{t, t'} φ β a) ↔
      Function.Bijective (totalExtComparison.{t, t'} φ β b) := by
  have hcomp : TotalExt.comp (Z := F') (TotalExt.mk₀ a') ∘ totalExtComparison.{t, t'} φ β a =
      totalExtComparison.{t, t'} φ β b ∘ TotalExt.comp (Z := F) (TotalExt.mk₀ γ) :=
    funext fun x ↦ mk₀_comp_totalExtComparison φ β h x
  rw [← ha'.of_comp_iff' (totalExtComparison.{t, t'} φ β a), hcomp,
    Function.Bijective.of_comp_iff _ hγ]

/-- Invariance of bijectivity of `totalExtComparison` across a commuting square
`a' ≫ a = b ≫ φ.whiskerLeft γ` whose horizontal maps are isomorphisms. -/
lemma bijective_totalExtComparison_iff_of_isIso {F N M : C ⥤ AddCommGrpCat.{w}}
    {F' N' M' : C' ⥤ AddCommGrpCat.{w}} (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {a' : M' ⟶ N'} {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M}
    [IsIso a'] [IsIso γ] (h : a' ≫ a = b ≫ φ.whiskerLeft γ) :
    Function.Bijective (totalExtComparison.{t, t'} φ β a) ↔
      Function.Bijective (totalExtComparison.{t, t'} φ β b) :=
  bijective_totalExtComparison_iff_of_comm φ β h
    (TotalExt.bijective_comp_mk₀ a') (TotalExt.bijective_comp_mk₀ γ)

/-- Invariance of bijectivity of `totalExtComparison` under compatible coefficient maps
`φ.whiskerLeft γ ≫ β' = β ≫ γ'` inducing bijections on `TotalExt`. -/
theorem bijective_totalExtComparison_iff_of_comm_coeff {F G N : C ⥤ AddCommGrpCat.{w}}
    {F' G' N' : C' ⥤ AddCommGrpCat.{w}} (φ : C' ⥤ C) {β : φ ⋙ F ⟶ F'} {β' : φ ⋙ G ⟶ G'}
    {γ : F ⟶ G} {γ' : F' ⟶ G'} (h : φ.whiskerLeft γ ≫ β' = β ≫ γ') (α : N' ⟶ φ ⋙ N)
    (hγ : Function.Bijective ((TotalExt.comp (X := N)).flip (TotalExt.mk₀ γ)))
    (hγ' : Function.Bijective ((TotalExt.comp (X := N')).flip (TotalExt.mk₀ γ'))) :
    Function.Bijective (totalExtComparison.{t, t'} φ β α) ↔
      Function.Bijective (totalExtComparison.{t, t'} φ β' α) := by
  have hcomp : totalExtComparison.{t, t'} φ β' α ∘ (TotalExt.comp.flip (TotalExt.mk₀ γ)) =
      (TotalExt.comp.flip (TotalExt.mk₀ γ')) ∘ totalExtComparison.{t, t'} φ β α :=
    funext fun x ↦ totalExtComparison_comp_mk₀ φ h α x
  rw [← hγ'.of_comp_iff' (totalExtComparison.{t, t'} φ β α), ← hcomp,
    Function.Bijective.of_comp_iff _ hγ]

/-- Invariance of bijectivity of `totalExtComparison` under compatible coefficient isomorphisms
`φ.whiskerLeft γ ≫ β' = β ≫ γ'`. -/
lemma bijective_totalExtComparison_iff_of_isIso_coeff {F G N : C ⥤ AddCommGrpCat.{w}}
    {F' G' N' : C' ⥤ AddCommGrpCat.{w}} (φ : C' ⥤ C) {β : φ ⋙ F ⟶ F'} {β' : φ ⋙ G ⟶ G'}
    {γ : F ⟶ G} {γ' : F' ⟶ G'} [IsIso γ] [IsIso γ']
    (h : φ.whiskerLeft γ ≫ β' = β ≫ γ') (α : N' ⟶ φ ⋙ N) :
    Function.Bijective (totalExtComparison.{t, t'} φ β α) ↔
      Function.Bijective (totalExtComparison.{t, t'} φ β' α) :=
  bijective_totalExtComparison_iff_of_comm_coeff φ h α
    (TotalExt.bijective_comp_flip_mk₀ γ) (TotalExt.bijective_comp_flip_mk₀ γ')

end Invariance

end CategoryTheory.Functor
