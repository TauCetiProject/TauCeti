/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct

/-!
# Comparison maps on total Ext groups of functors

A comparison `(φ, β)` with `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'`, together with `α : N' ⟶ φ ⋙ N`,
induces `CategoryTheory.Functor.totalExtComparison φ β α : TotalExt N F →+ TotalExt N' F'`
extending `CategoryTheory.Functor.extComparison` across all degrees at once.

We establish degreewise agreement (`totalExtComparison_of`, `totalExtComparison_eq_directSum_map`,
`totalExtComparison_apply_deg`), the identity-functor reduction (`totalExtComparison_id_apply`),
source and coefficient naturality (`mk₀_comp_totalExtComparison`, `totalExtComparison_comp_mk₀`),
composition and whiskering (`totalExtComparison_totalExtComparison`,
`totalExtComparison_whiskerRight_comp`), and compatibility with endofunctor twists
(`totalExtComparison_twist`), precomposition by restricted `TotalExt` classes
(`comp_totalExtComparison_whiskerRight`), restriction-comparison postcomposition
(`comp_totalExtComparison_id_mk₀_comp`, `comp_of_extComparison_id_precomp`), and total external
products (`totalExtComparison_externalProduct`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026
  Anthropic, PBC), files `src/Lib/Cohomology/Hodge/CupProduct.lean`
  (`New.Variety.TotalH.pullbackAlong_eq_map`, `New.Variety.TotalH.pull_twist`,
  `New.Variety.Comparison.pull_comp_restrictAlong`, `New.Variety.Comparison.pull_cup`) and
  `src/Lib/Cohomology/ProjectiveLine/ConstantLineFormula.lean`
  (`New.Variety.comp_restrict_pull_map`).
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u'' v₃ u₃

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F N : C ⥤ AddCommGrpCat.{w}}

/-- Left whiskering by the identity functor acts as the identity on `TotalExt`. -/
lemma map_whiskeringLeft_id (x : TotalExt.{t} N F) :
    map ((Functor.whiskeringLeft C C AddCommGrpCat.{w}).obj (𝟭 C)) x = x :=
  -- `(Functor.whiskeringLeft C C _).obj (𝟭 C)` is definitionally `𝟭 (C ⥤ AddCommGrpCat.{w})`,
  -- and `𝟭 C ⋙ N`, `𝟭 C ⋙ F` are definitionally `N`, `F`.
  map_id x

/-- Naturality of `TotalExt.map` along left whiskering of a natural transformation `η : φ ⟶ ψ`. -/
lemma comp_map_whiskeringLeft_mk₀_whiskerRight {φ ψ : C' ⥤ C} (η : φ ⟶ ψ)
    (x : TotalExt.{t} N F) :
    comp (map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x)
        (mk₀ (Functor.whiskerRight η F)) =
      comp (mk₀ (Functor.whiskerRight η N))
        (map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj ψ) x) :=
  comp_map_mk₀ ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
    ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).map η) x

end CategoryTheory.Abelian.TotalExt

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {C' : Type u'} [Category.{v'} C'] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F G N M : C ⥤ AddCommGrpCat.{w}} {F' G' N' M' : C' ⥤ AddCommGrpCat.{w}}

/-- The *total comparison map* `TotalExt N F →+ TotalExt N' F'` of `(φ, β)` along `α`:
restrict along `φ`, push forward by `β`, and pull back by `α`. -/
noncomputable def totalExtComparison (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    TotalExt.{t} N F →+ TotalExt.{t'} N' F' :=
  (TotalExt.comp (TotalExt.mk₀ α)).comp
    ((TotalExt.comp.flip (TotalExt.mk₀ β)).comp
      (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)))

/-- Unfolding lemma for `totalExtComparison`. -/
lemma totalExtComparison_apply (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (x : TotalExt.{t} N F) :
    totalExtComparison φ β α x = TotalExt.comp (TotalExt.mk₀ α)
      (TotalExt.comp (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x)
        (TotalExt.mk₀ β)) := by rfl

/-- On homogeneous classes, `totalExtComparison` agrees with `extComparison`. -/
@[simp]
lemma totalExtComparison_of (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) {n : ℕ}
    (x : Ext.{t} N F n) :
    totalExtComparison φ β α (DirectSum.of _ n x) =
      DirectSum.of _ n (extComparison φ β α n x) := by
  rw [totalExtComparison_apply, TotalExt.map_of]
  simp only [TotalExt.mk₀, whiskeringLeft_obj_obj]
  rw [TotalExt.comp_of_of _ _ (add_zero n), TotalExt.comp_of_of _ _ (zero_add n),
    extComparison_apply]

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

/-- For the identity functor, `totalExtComparison` is push-forward along `β` followed by
pull-back along `α`. -/
lemma totalExtComparison_id_apply (β : F ⟶ G) (α : M ⟶ N) (x : TotalExt.{t} N F) :
    totalExtComparison.{t, t} (𝟭 C) β α x =
      TotalExt.comp (TotalExt.mk₀ α) (TotalExt.comp x (TotalExt.mk₀ β)) := by
  rw [totalExtComparison_apply, TotalExt.map_whiskeringLeft_id]
  -- `((whiskeringLeft C C _).obj (𝟭 C)).obj N` and `((whiskeringLeft C C _).obj (𝟭 C)).obj F`
  -- are definitionally `N` and `F`.
  rfl

/-- Total comparison maps are natural in the source. -/
lemma mk₀_comp_totalExtComparison (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {a' : M' ⟶ N'}
    {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M} (h : a' ≫ a = b ≫ φ.whiskerLeft γ)
    (x : TotalExt.{t} N F) :
    TotalExt.comp (TotalExt.mk₀ a') (totalExtComparison φ β a x) =
      totalExtComparison φ β b (TotalExt.comp (TotalExt.mk₀ γ) x) := by
  simp only [totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_mk₀, ← TotalExt.comp_assoc,
    TotalExt.mk₀_comp_mk₀, whiskeringLeft_obj_map, h]
  simp only [whiskeringLeft_obj_obj]

/-- Total comparison maps are natural in the coefficients. -/
lemma totalExtComparison_comp_mk₀ (φ : C' ⥤ C) {β : φ ⋙ F ⟶ F'} {β' : φ ⋙ G ⟶ G'} {γ : F ⟶ G}
    {γ' : F' ⟶ G'} (h : φ.whiskerLeft γ ≫ β' = β ≫ γ') (α : N' ⟶ φ ⋙ N)
    (x : TotalExt.{t} N F) :
    totalExtComparison φ β' α (TotalExt.comp x (TotalExt.mk₀ γ)) =
      TotalExt.comp (totalExtComparison φ β α x) (TotalExt.mk₀ γ') := by
  simp only [totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_mk₀, TotalExt.comp_assoc,
    TotalExt.mk₀_comp_mk₀, whiskeringLeft_obj_map, h]

/-- Total comparison maps compose. -/
lemma totalExtComparison_totalExtComparison {C'' : Type u''} [Category.{v''} C'']
    [HasExt.{t''} (C'' ⥤ AddCommGrpCat.{w})] {F'' N'' : C'' ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (ψ : C'' ⥤ C') (β : φ ⋙ F ⟶ F') (β' : ψ ⋙ F' ⟶ F'')
    (α : N' ⟶ φ ⋙ N) (α' : N'' ⟶ ψ ⋙ N') (x : TotalExt.{t} N F) :
    totalExtComparison ψ β' α' (totalExtComparison φ β α x) =
      totalExtComparison (ψ ⋙ φ) (ψ.whiskerLeft β ≫ β') (α' ≫ ψ.whiskerLeft α) x := by
  simp only [totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_mk₀,
    ← TotalExt.mk₀_comp_mk₀, TotalExt.comp_assoc, whiskeringLeft_obj_map]
  rw [TotalExt.map_map ((whiskeringLeft C' C _).obj φ) ((whiskeringLeft C'' C' _).obj ψ) x]
  simp only [← whiskeringLeft_obj_comp, whiskeringLeft_obj_obj, Functor.assoc]

/-- Moving a natural transformation `η : φ ⟶ ψ` from the coefficients to the source. -/
lemma totalExtComparison_whiskerRight_comp {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : ψ ⋙ F ⟶ F')
    (α : N' ⟶ φ ⋙ N) (x : TotalExt.{t} N F) :
    totalExtComparison φ (whiskerRight η F ≫ β) α x =
      totalExtComparison ψ β (α ≫ whiskerRight η N) x := by
  simp only [totalExtComparison_apply, ← TotalExt.mk₀_comp_mk₀, TotalExt.comp_assoc]
  rw [← TotalExt.comp_assoc (TotalExt.map _ x), TotalExt.comp_map_whiskeringLeft_mk₀_whiskerRight,
    TotalExt.comp_assoc]
  simp only [whiskeringLeft_obj_obj]

/-- Compatibility of a comparison image with an endofunctor twist `ψ : C' ⥤ C'` intertwined
via `σ : φ ⟶ ψ ⋙ φ`. -/
theorem totalExtComparison_twist (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ C') (σ : φ ⟶ ψ ⋙ φ) (α' : N' ⟶ ψ ⋙ N') (s : F' ⟶ ψ ⋙ F')
    (hβ : whiskerRight σ F ≫ ψ.whiskerLeft β = β ≫ s)
    (hα : α' ≫ ψ.whiskerLeft α = α ≫ whiskerRight σ N) (x : TotalExt.{t} N F) :
    TotalExt.comp (TotalExt.mk₀ α') (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj ψ)
        (totalExtComparison φ β α x)) =
      TotalExt.comp (totalExtComparison φ β α x) (TotalExt.mk₀ s) := by
  calc TotalExt.comp (TotalExt.mk₀ α')
        (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj ψ)
          (totalExtComparison φ β α x))
      = totalExtComparison ψ (𝟙 (ψ ⋙ F')) α' (totalExtComparison φ β α x) := by
          simp only [totalExtComparison_apply, TotalExt.comp_mk₀_id, whiskeringLeft_obj_obj]
    _ = totalExtComparison (ψ ⋙ φ) (ψ.whiskerLeft β) (α ≫ whiskerRight σ N) x := by
          rw [totalExtComparison_totalExtComparison, Category.comp_id, hα]
    _ = totalExtComparison φ (β ≫ s) α x := by
          rw [← totalExtComparison_whiskerRight_comp, hβ]
    _ = TotalExt.comp (totalExtComparison φ β α x) (TotalExt.mk₀ s) := by
          simpa only [TotalExt.comp_mk₀_id] using
            totalExtComparison_comp_mk₀ φ (β := β) (β' := β ≫ s) (γ := 𝟙 F) (γ' := s) (by simp) α x

/-- Pulling back along `(φ, β)` and `η : Θ' ⟶ φ ⋙ Θ` commutes in `TotalExt` with precomposition
by a class `ξ : TotalExt N₂ N₁` on `A`, restricted along `Θ` before and `Θ'` after. -/
theorem comp_totalExtComparison_whiskerRight {A : Type u₃} [Category.{v₃} A]
    [HasExt.{t''} (A ⥤ AddCommGrpCat.{w})] {N₁ N₂ : A ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {Θ : C ⥤ A} {Θ' : C' ⥤ A} (η : Θ' ⟶ φ ⋙ Θ)
    (ξ : TotalExt.{t''} N₂ N₁) (x : TotalExt.{t} (Θ ⋙ N₁) F) :
    TotalExt.comp (TotalExt.map ((whiskeringLeft C' A AddCommGrpCat.{w}).obj Θ') ξ)
        (totalExtComparison φ β (whiskerRight η N₁) x) =
      totalExtComparison φ β (whiskerRight η N₂)
        (TotalExt.comp (TotalExt.map ((whiskeringLeft C A AddCommGrpCat.{w}).obj Θ) ξ) x) := by
  simp only [totalExtComparison_apply, TotalExt.map_comp, ← TotalExt.comp_assoc]
  rw [TotalExt.map_map]
  simp only [← whiskeringLeft_obj_comp, whiskeringLeft_obj_obj]
  exact congrArg (fun z ↦ TotalExt.comp (TotalExt.comp z _) (TotalExt.mk₀ β))
    (TotalExt.comp_map_whiskeringLeft_mk₀_whiskerRight η ξ)

/-- **Total comparison maps respect total external products.** -/
theorem totalExtComparison_externalProduct {M' : C ⥤ AddCommGrpCat.{w}}
    {N₁ N₂ : C' ⥤ AddCommGrpCat.{w}} [G.HasFlatValues] [G'.HasFlatValues]
    [M.HasFlatValues] [N₁.HasFlatValues] (φ : C' ⥤ C)
    (βF : φ ⋙ F ⟶ F') (βG : φ ⋙ G ⟶ G') (α₁ : N₁ ⟶ φ ⋙ M) (α₂ : N₂ ⟶ φ ⋙ M')
    (x : TotalExt.{t} M F) (y : TotalExt.{t} M' G) :
    totalExtComparison φ
        (((objectwiseTensor C').map βF).app (φ ⋙ G) ≫ ((objectwiseTensor C').obj F').map βG :
          φ ⋙ ((objectwiseTensor C).obj F).obj G ⟶ _)
        (((objectwiseTensor C').map α₁).app N₂ ≫ ((objectwiseTensor C').obj (φ ⋙ M)).map α₂ :
          _ ⟶ φ ⋙ ((objectwiseTensor C).obj M).obj M')
        (TotalExt.externalProduct x y) =
      TotalExt.externalProduct (totalExtComparison φ βF α₁ x) (totalExtComparison φ βG α₂ y) := by
  rw [totalExtComparison_apply, TotalExt.map_whiskeringLeft_externalProduct]
  simp only [totalExtComparison_apply, TotalExt.mk₀_comp_externalProduct,
    TotalExt.externalProduct_comp_mk₀_left_right, whiskeringLeft_obj_obj]
  -- `((objectwiseTensor C').obj (φ ⋙ A)).obj (φ ⋙ B)` is definitionally
  -- `φ ⋙ ((objectwiseTensor C).obj A).obj B`.
  rfl

/-- Restricting a pulled-back `TotalExt` class along `φ` and postcomposing with `T` equals
restricting the class, postcomposing with `T`, and pulling back along `α ≫ φ.whiskerLeft f`. -/
lemma comp_totalExtComparison_id_mk₀_comp {N₁ : C ⥤ AddCommGrpCat.{w}} {K : C' ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (α : N' ⟶ φ ⋙ N) (f : N ⟶ N₁) (x : TotalExt.{t} N₁ F)
    (T : TotalExt.{t'} (φ ⋙ F) K) :
    TotalExt.comp
        (totalExtComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α (TotalExt.comp (TotalExt.mk₀ f) x)) T =
      TotalExt.comp (TotalExt.mk₀ (α ≫ φ.whiskerLeft f))
        (TotalExt.comp (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x) T) := by
  rw [totalExtComparison_apply, TotalExt.map_comp, TotalExt.map_mk₀]
  simp only [whiskeringLeft_obj_map, whiskeringLeft_obj_obj, TotalExt.comp_mk₀_id,
    TotalExt.comp_assoc, ← TotalExt.mk₀_comp_mk₀]

/-- Homogeneous version of `comp_totalExtComparison_id_mk₀_comp`. -/
lemma comp_of_extComparison_id_precomp {N₁ : C ⥤ AddCommGrpCat.{w}} {K : C' ⥤ AddCommGrpCat.{w}}
    (φ : C' ⥤ C) (α : N' ⟶ φ ⋙ N) (f : N ⟶ N₁) {n : ℕ} (x : Ext.{t} N₁ F n)
    (T : TotalExt.{t'} (φ ⋙ F) K) :
    TotalExt.comp
        (DirectSum.of _ n (extComparison.{t, t'} φ (𝟙 (φ ⋙ F)) α n
          ((Ext.mk₀ f).comp x (zero_add n)))) T =
      TotalExt.comp (TotalExt.mk₀ (α ≫ φ.whiskerLeft f))
        (TotalExt.comp
          (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
            (DirectSum.of _ n x)) T) := by
  rw [← totalExtComparison_of, ← TotalExt.comp_of_of (Ext.mk₀ f) x (zero_add n),
    comp_totalExtComparison_id_mk₀_comp]

end CategoryTheory.Functor
