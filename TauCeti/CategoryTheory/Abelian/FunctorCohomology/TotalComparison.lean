/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TotalExternalProduct

/-!
# Comparison maps on total Ext groups of functors

A comparison `(φ, β)` with `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'`, together with `α : N' ⟶ φ ⋙ N`,
induces `CategoryTheory.Functor.totalExtComparison φ β α : TotalExt N F →+ TotalExt N' F'`
extending `CategoryTheory.Functor.extComparison` across all degrees at once.

We establish degreewise agreement (`totalExtComparison_of`), source and coefficient naturality
(`mk₀_comp_totalExtComparison`, `totalExtComparison_comp_mk₀`), composition and whiskering
(`totalExtComparison_totalExtComparison`, `totalExtComparison_whiskerRight_comp`), and
compatibility with endofunctor twists (`totalExtComparison_twist`), precomposition by restricted
`TotalExt` classes (`comp_totalExtComparison_whiskerRight`), and total external products
(`totalExtComparison_externalProduct`).

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Hodge/CupProduct.lean` (`New.Variety.TotalH.pull_twist`,
  `New.Variety.Comparison.pull_comp_restrictAlong`, `New.Variety.Comparison.pull_cup`);
  Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open CategoryTheory Abelian

universe t t' t'' w v u v' u' v'' u'' v₃ u₃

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
  rw [totalExtComparison_apply, TotalExt.map_of, TotalExt.comp_of_of _ _ (add_zero n)]
  exact (TotalExt.comp_of_of (Y := φ ⋙ N) (Ext.mk₀ α) _ (zero_add n)).trans
    (congrArg (DirectSum.of _ n) (extComparison_apply φ β α x).symm)

/-- Total comparison maps are natural in the source. -/
lemma mk₀_comp_totalExtComparison (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') {a' : M' ⟶ N'}
    {a : N' ⟶ φ ⋙ N} {γ : M ⟶ N} {b : M' ⟶ φ ⋙ M} (h : a' ≫ a = b ≫ φ.whiskerLeft γ)
    (x : TotalExt.{t} N F) :
    TotalExt.comp (TotalExt.mk₀ a') (totalExtComparison φ β a x) =
      totalExtComparison φ β b (TotalExt.comp (TotalExt.mk₀ γ) x) := by
  rw [totalExtComparison_apply, totalExtComparison_apply, ← TotalExt.comp_assoc,
    TotalExt.mk₀_comp_mk₀, h, ← TotalExt.mk₀_comp_mk₀, TotalExt.map_comp, TotalExt.map_mk₀,
    TotalExt.comp_assoc, TotalExt.comp_assoc, whiskeringLeft_obj_map]
  rfl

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
  have h : TotalExt.map ((whiskeringLeft C'' C AddCommGrpCat.{w}).obj (ψ ⋙ φ)) x =
      TotalExt.map ((whiskeringLeft C'' C' AddCommGrpCat.{w}).obj ψ)
        (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x) :=
    (TotalExt.map_map ((whiskeringLeft C' C _).obj φ) ((whiskeringLeft C'' C' _).obj ψ) x).symm
  simp only [totalExtComparison_apply, h, TotalExt.map_comp, TotalExt.map_mk₀,
    ← TotalExt.mk₀_comp_mk₀, TotalExt.comp_assoc, whiskeringLeft_obj_map]
  rfl

/-- Moving a natural transformation `η : φ ⟶ ψ` from the coefficients to the source. -/
lemma totalExtComparison_whiskerRight_comp {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : ψ ⋙ F ⟶ F')
    (α : N' ⟶ φ ⋙ N) (x : TotalExt.{t} N F) :
    totalExtComparison φ (whiskerRight η F ≫ β) α x =
      totalExtComparison ψ β (α ≫ whiskerRight η N) x := by
  have h : TotalExt.comp (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x)
      (TotalExt.mk₀ (whiskerRight η F)) = TotalExt.comp (TotalExt.mk₀ (whiskerRight η N))
      (TotalExt.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj ψ) x) :=
    TotalExt.comp_map_mk₀ ((whiskeringLeft C' C _).obj φ) ((whiskeringLeft C' C _).map η) x
  rw [totalExtComparison_apply, totalExtComparison_apply, ← TotalExt.mk₀_comp_mk₀,
    ← TotalExt.comp_assoc (TotalExt.map _ x), h, TotalExt.comp_assoc,
    ← TotalExt.comp_assoc (TotalExt.mk₀ α), TotalExt.mk₀_comp_mk₀]
  rfl

/-- Compatibility of a comparison image with an endofunctor twist `ψ : C' ⥤ C'` intertwined
via `σ : φ ⟶ ψ ⋙ φ`. -/
theorem totalExtComparison_twist (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N)
    (ψ : C' ⥤ C') (σ : φ ⟶ ψ ⋙ φ) (α' : N' ⟶ ψ ⋙ N') (s : F' ⟶ ψ ⋙ F')
    (hβ : whiskerRight σ F ≫ ψ.whiskerLeft β = β ≫ s)
    (hα : α' ≫ ψ.whiskerLeft α = α ≫ whiskerRight σ N) (x : TotalExt.{t} N F) :
    TotalExt.comp (TotalExt.mk₀ α') (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj ψ)
        (totalExtComparison φ β α x)) =
      TotalExt.comp (totalExtComparison φ β α x) (TotalExt.mk₀ s) := by
  have h1 : TotalExt.comp (TotalExt.mk₀ α')
      (TotalExt.map ((whiskeringLeft C' C' AddCommGrpCat.{w}).obj ψ) (totalExtComparison φ β α x)) =
      totalExtComparison ψ (𝟙 (ψ ⋙ F')) α' (totalExtComparison φ β α x) :=
    congrArg (TotalExt.comp (TotalExt.mk₀ α')) (TotalExt.comp_mk₀_id _).symm
  rw [h1, totalExtComparison_totalExtComparison, Category.comp_id, hα,
    ← totalExtComparison_whiskerRight_comp, hβ,
    ← totalExtComparison_comp_mk₀ φ (β := β) (β' := β ≫ s) (γ := 𝟙 F) (γ' := s) (by simp),
    TotalExt.comp_mk₀_id]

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
  have hnat : TotalExt.comp (TotalExt.map ((whiskeringLeft C' A AddCommGrpCat.{w}).obj Θ') ξ)
      (TotalExt.mk₀ (whiskerRight η N₁)) = TotalExt.comp (TotalExt.mk₀ (whiskerRight η N₂))
      (TotalExt.map ((whiskeringLeft C' A AddCommGrpCat.{w}).obj (φ ⋙ Θ)) ξ) :=
    TotalExt.comp_map_mk₀ ((whiskeringLeft C' A _).obj Θ') ((whiskeringLeft C' A _).map η) ξ
  have hcomp := TotalExt.map_map ((whiskeringLeft C A AddCommGrpCat.{w}).obj Θ)
    ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) ξ
  rw [totalExtComparison_apply, totalExtComparison_apply, TotalExt.map_comp, hcomp,
    ← TotalExt.comp_assoc, ← TotalExt.comp_assoc]
  exact (congrArg (fun z ↦ TotalExt.comp (TotalExt.comp z _) (TotalExt.mk₀ β)) hnat).trans
    (by simp only [TotalExt.comp_assoc]; rfl)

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
  rw [totalExtComparison_apply, TotalExt.map_whiskeringLeft_externalProduct,
    totalExtComparison_apply, totalExtComparison_apply]
  exact (congrArg (TotalExt.comp (TotalExt.mk₀ _))
      (TotalExt.externalProduct_comp_mk₀_left_right βF βG _ _).symm).trans
    (TotalExt.mk₀_comp_externalProduct α₁ α₂ _ _).symm

end CategoryTheory.Functor
