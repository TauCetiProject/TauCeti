/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Comparison

/-!
# Bijectivity criteria and invariance for total Ext comparison maps

Relates `CategoryTheory.Functor.totalExtComparison` to its degreewise components
`CategoryTheory.Functor.extComparison` and establishes bijectivity, invariance, and
restriction-composition laws:
* `totalExtComparison_eq_directSum_map`, `totalExtComparison_apply_deg`: graded direct-sum form.
* `injective_totalExtComparison_iff`, `surjective_totalExtComparison_iff`,
  `bijective_totalExtComparison_iff`: degreewise injectivity, surjectivity, and bijectivity.
* `totalExtComparison_id_apply`: reduction to push-forward and pull-back for `𝟭 C`.
* `bijective_totalExtComparison_iff_of_comm`, `bijective_totalExtComparison_iff_of_isIso_coeff`:
  invariance under bijective `TotalExt` source precompositions and coefficient isomorphisms.
* `comp_totalExtComparison_id_mk₀_comp`, `comp_of_extComparison_id_precomp`: compatibility of
  restriction comparisons (`β = 𝟙 (φ ⋙ F)`) with source precomposition and `TotalExt`
  postcomposition.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), files `src/Lib/Cohomology/ProjectiveLine/ConstantLineFormula.lean`
  (`New.Variety.comp_restrict_pull_map`) and `src/Lib/Cohomology/Hodge/CupProduct.lean`
  (`New.Variety.TotalH.pullbackAlong_eq_map`, `New.Variety.IsCohomEquiv.bijective_pullbackAlong`).
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Functor

section Degreewise

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F N : C ⥤ AddCommGrpCat.{w}} {F' N' : C' ⥤ AddCommGrpCat.{w}}

/-- `totalExtComparison` is the graded direct-sum map of degreewise `extComparison`. -/
lemma totalExtComparison_eq_directSum_map (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    totalExtComparison.{t, t'} φ β α = DirectSum.map (extComparison.{t, t'} φ β α) := by
  ext n x; simp

/-- In each degree `n`, `totalExtComparison` acts by `extComparison φ β α n`. -/
@[simp]
lemma totalExtComparison_apply_deg (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (x : TotalExt.{t} N F) (n : ℕ) :
    totalExtComparison.{t, t'} φ β α x n = extComparison.{t, t'} φ β α n (x n) := by
  rw [totalExtComparison_eq_directSum_map, DirectSum.map_apply]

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

/-- `totalExtComparison` is bijective iff `extComparison` is bijective in every degree. -/
theorem bijective_totalExtComparison_iff (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    Function.Bijective (totalExtComparison.{t, t'} φ β α) ↔
      ∀ n : ℕ, Function.Bijective (extComparison.{t, t'} φ β α n) := by
  rw [Function.Bijective, injective_totalExtComparison_iff, surjective_totalExtComparison_iff,
    ← forall_and]; rfl

end Degreewise

section Invariance

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- For the identity functor, `totalExtComparison` is push-forward along `β` followed by
pull-back along `α`. -/
lemma totalExtComparison_id_apply {F G N M : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ G) (α : M ⟶ N)
    (x : TotalExt.{t} N F) :
    totalExtComparison.{t, t} (𝟭 C) β α x =
      TotalExt.comp (TotalExt.mk₀ α) (TotalExt.comp x (TotalExt.mk₀ β)) := by
  rw [totalExtComparison_apply]
  exact congrArg (fun y ↦ TotalExt.comp (TotalExt.mk₀ α) (TotalExt.comp y (TotalExt.mk₀ β)))
    (TotalExt.map_id x)

variable {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]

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

/-- Invariance of bijectivity of `totalExtComparison` under compatible coefficient isomorphisms
`φ.whiskerLeft γ ≫ β' = β ≫ γ'`. -/
lemma bijective_totalExtComparison_iff_of_isIso_coeff {F G N : C ⥤ AddCommGrpCat.{w}}
    {F' G' N' : C' ⥤ AddCommGrpCat.{w}} (φ : C' ⥤ C) {β : φ ⋙ F ⟶ F'} {β' : φ ⋙ G ⟶ G'}
    {γ : F ⟶ G} {γ' : F' ⟶ G'} [IsIso γ] [IsIso γ']
    (h : φ.whiskerLeft γ ≫ β' = β ≫ γ') (α : N' ⟶ φ ⋙ N) :
    Function.Bijective (totalExtComparison.{t, t'} φ β α) ↔
      Function.Bijective (totalExtComparison.{t, t'} φ β' α) := by
  have hcomp : totalExtComparison.{t, t'} φ β' α ∘ (TotalExt.comp.flip (TotalExt.mk₀ γ)) =
      (TotalExt.comp.flip (TotalExt.mk₀ γ')) ∘ totalExtComparison.{t, t'} φ β α :=
    funext fun x ↦ totalExtComparison_comp_mk₀ φ h α x
  have hγ : Function.Bijective ((TotalExt.comp (X := N)).flip (TotalExt.mk₀ γ)) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨(TotalExt.comp (X := N)).flip (TotalExt.mk₀ (CategoryTheory.inv γ)),
        fun _ ↦ by simp [TotalExt.comp_assoc], fun _ ↦ by simp [TotalExt.comp_assoc]⟩
  have hγ' : Function.Bijective ((TotalExt.comp (X := N')).flip (TotalExt.mk₀ γ')) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨(TotalExt.comp (X := N')).flip (TotalExt.mk₀ (CategoryTheory.inv γ')),
        fun _ ↦ by simp [TotalExt.comp_assoc], fun _ ↦ by simp [TotalExt.comp_assoc]⟩
  rw [← hγ'.of_comp_iff' (totalExtComparison.{t, t'} φ β α), ← hcomp,
    Function.Bijective.of_comp_iff _ hγ]

end Invariance

section RestrictionComp

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F N N₁ : C ⥤ AddCommGrpCat.{w}} {N' K : C' ⥤ AddCommGrpCat.{w}}

/-- Restricting a pulled-back `TotalExt` class along `φ` and postcomposing with `T` equals
restricting the class, postcomposing with `T`, and pulling back along `α ≫ φ.whiskerLeft f`. -/
lemma comp_totalExtComparison_id_mk₀_comp (φ : C' ⥤ C) (α : N' ⟶ φ ⋙ N) (f : N ⟶ N₁)
    (x : TotalExt.{t} N₁ F) (T : TotalExt.{t'} (φ ⋙ F) K) :
    TotalExt.comp
        (totalExtComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α (TotalExt.comp (TotalExt.mk₀ f) x)) T =
      TotalExt.comp (TotalExt.mk₀ (α ≫ φ.whiskerLeft f))
        (TotalExt.comp (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x) T) := by
  rw [totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_mk₀]
  simp only [whiskeringLeft_obj_map, whiskeringLeft_obj_obj, TotalExt.comp_mk₀_id,
    TotalExt.comp_assoc, ← TotalExt.mk₀_comp_mk₀]

/-- Homogeneous version of `comp_totalExtComparison_id_mk₀_comp`. -/
lemma comp_of_extComparison_id_precomp (φ : C' ⥤ C) (α : N' ⟶ φ ⋙ N) (f : N ⟶ N₁)
    {n : ℕ} (x : Ext.{t} N₁ F n) (T : TotalExt.{t'} (φ ⋙ F) K) :
    TotalExt.comp
        (DirectSum.of _ n (extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α n
          ((Ext.mk₀ f).comp x (zero_add n)))) T =
      TotalExt.comp (TotalExt.mk₀ (α ≫ φ.whiskerLeft f))
        (TotalExt.comp
          (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
            (DirectSum.of _ n x)) T) := by
  rw [← totalExtComparison_of, ← TotalExt.comp_of_of (Ext.mk₀ f) x (zero_add n),
    comp_totalExtComparison_id_mk₀_comp]

end RestrictionComp

end CategoryTheory.Functor
