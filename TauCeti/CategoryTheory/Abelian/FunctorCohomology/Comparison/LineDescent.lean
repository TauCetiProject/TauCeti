/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Line

/-!
# Line descent and Wang-sequence descent for functor cohomology comparisons

Let `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'` be a comparison between coefficient functors
`F : C ⥤ AddCommGrpCat.{w}` and `F' : C' ⥤ AddCommGrpCat.{w}`. This file establishes the
cohomological descent mechanisms used to pass bijectivity of a comparison down along lines on
`TimesBNat C = C × Bℕ`:

* `CategoryTheory.TimesBNat.isExtComparisonBijective_prodId_of_incl`: lifting bijectivity of
  `(φ, β)` along `incl C' ⋙ M' ⟶ φ ⋙ (incl C ⋙ M)` (with the `ℕ`-action forgotten) to bijectivity
  of the induced comparison `(φ.prod (𝟭 _), proj C' ◫ β)` on `C × Bℕ` along
  `M' ⟶ φ.prod (𝟭 _) ⋙ M`.
* `CategoryTheory.TimesBNat.isExtComparisonBijective_of_isLineFor`: **line descent for
  comparisons**. Given compatible lines `a : Y ⟶ proj C ⋙ U` for `F` and
  `a' : Y' ⟶ proj C' ⋙ U'` for `F'`, bijectivity of `(φ, β)` on `incl ⋙ Y` implies bijectivity
  of `(φ, β)` on `U`.
* `CategoryTheory.TimesBNat.isExtComparisonBijective_of_lineTower`: iterated `n`-step line descent
  from `U (Fin.last n)` to `U 0` along a tower of `n` compatible lines, given a per-step transfer
  from bijectivity along `u i.succ` to bijectivity along `incl C' ◫ y i`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` (`New.Variety.IsClosedClass.of_prod_nat`,
`New.Variety.Comparison.IsBijective.isBijectiveOn_of_compatibleRoots`).
-/

public section

open CategoryTheory Abelian Limits

universe t t' s s' w v u v' u'

namespace CategoryTheory.TimesBNat

section LineDescent

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  [HasExt.{s} (TimesBNat C ⥤ AddCommGrpCat.{w})] [HasExt.{s'} (TimesBNat C' ⥤ AddCommGrpCat.{w})]

/-- **Wang descent for comparisons on `C × Bℕ`.** If `(φ, β)` is bijective along
`incl C' ◫ α : (incl C' ⋙ M') ⟶ φ ⋙ (incl C ⋙ M)` (with the `ℕ`-action forgotten), then the
induced comparison `(φ.prod (𝟭 _), proj C' ◫ β)` on `C × Bℕ` is bijective along `α`. -/
theorem isExtComparisonBijective_prodId_of_incl (φ : C' ⥤ C)
    {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}} (β : φ ⋙ F ⟶ F')
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M)
    (h : Functor.IsExtComparisonBijective.{t, t'} (N := incl C ⋙ M) φ β
      ((incl C').whiskerLeft α)) :
    Functor.IsExtComparisonBijective.{s, s'} (F := proj C ⋙ F) (F' := proj C' ⋙ F')
      (φ.prod (𝟭 _)) ((proj C').whiskerLeft β) α := by
  have hind : Functor.IsExtComparisonBijective.{s, s'} (F := proj C ⋙ F) (F' := proj C' ⋙ F')
      (φ.prod (𝟭 _)) ((proj C').whiskerLeft β) (indCompMap φ α) := by
    have hL := isExtComparisonBijective_indProj.{t, s} (incl C ⋙ M) F
    have hR := isExtComparisonBijective_indProj.{t', s'} (incl C' ⋙ M') F'
    have hcomp := h.comp hR
    -- `proj C' ⋙ φ` and `φ.prod (𝟭 _) ⋙ proj C` are definitionally equal, as are the
    -- corresponding whiskerings of `β` with `𝟙`.
    have hcomp' : Functor.IsExtComparisonBijective.{t, s'} (N := incl C ⋙ M)
        (φ.prod (𝟭 _) ⋙ proj C)
        ((φ.prod (𝟭 _)).whiskerLeft (𝟙 (proj C ⋙ F)) ≫ (proj C').whiskerLeft β)
        (indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (indProj (incl C ⋙ M))) := by
      have hβ : (φ.prod (𝟭 _)).whiskerLeft (𝟙 (proj C ⋙ F)) ≫ (proj C').whiskerLeft β =
          (proj C').whiskerLeft β := by
        rw [Functor.whiskerLeft_id']
        exact Category.id_comp _
      rw [indCompMap_comp_indProj φ α, hβ]
      rw [Category.comp_id] at hcomp
      exact hcomp
    exact hcomp'.of_comp_right hL
  have hwang := Functor.isExtComparisonBijective_X₃_of_shortExact (F := proj C ⋙ F)
    (F' := proj C' ⋙ F') (φ.prod (𝟭 _)) ((proj C').whiskerLeft β)
    (shortExact_wangComplex M) (shortExact_wangComplex M') (wangComplexMap φ α)
  rw [wangComplexMap_τ₁, wangComplexMap_τ₂, wangComplexMap_τ₃] at hwang
  exact hwang hind hind

/-- **Line descent for functor cohomology comparisons.** Given a comparison `(φ, β)` from `F` on
`C` to `F'` on `C'`, compatible maps `u : U' ⟶ φ ⋙ U` and `y : Y' ⟶ φ.prod (𝟭 _) ⋙ Y`, and lines
`a : Y ⟶ proj C ⋙ U` for `F` and `a' : Y' ⟶ proj C' ⋙ U'` for `F'` satisfying
`a' ≫ proj C' ◫ u = y ≫ φ.prod (𝟭 _) ◫ a`, bijectivity of `(φ, β)` on `incl ⋙ Y` implies
bijectivity of `(φ, β)` on `U`. -/
theorem isExtComparisonBijective_of_isLineFor (φ : C' ⥤ C)
    {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}} (β : φ ⋙ F ⟶ F')
    {U : C ⥤ Type w} {U' : C' ⥤ Type w} (u : U' ⟶ φ ⋙ U)
    {Y : TimesBNat C ⥤ Type w} {Y' : TimesBNat C' ⥤ Type w} (y : Y' ⟶ φ.prod (𝟭 _) ⋙ Y)
    {a : Y ⟶ proj C ⋙ U} {a' : Y' ⟶ proj C' ⋙ U'}
    (hsq : a' ≫ (proj C').whiskerLeft u = y ≫ (φ.prod (𝟭 _)).whiskerLeft a)
    (ha : IsLineFor.{t, s} F a) (ha' : IsLineFor.{t', s'} F' a')
    (hY : Functor.IsExtComparisonBijective.{t, t'} (N := (incl C ⋙ Y) ⋙ AddCommGrpCat.free)
      φ β (Functor.whiskerRight ((incl C').whiskerLeft y) AddCommGrpCat.free)) :
    Functor.IsExtComparisonBijective.{t, t'} (N := U ⋙ AddCommGrpCat.free) φ β
      (Functor.whiskerRight u AddCommGrpCat.free) := by
  have hy : Functor.IsExtComparisonBijective.{s, s'} (F := proj C ⋙ F) (F' := proj C' ⋙ F')
      (N := Y ⋙ AddCommGrpCat.free) (φ.prod (𝟭 _)) ((proj C').whiskerLeft β)
      (Functor.whiskerRight y AddCommGrpCat.free) :=
    isExtComparisonBijective_prodId_of_incl.{t, t', s, s'} φ β
      (M := Y ⋙ AddCommGrpCat.free) (M' := Y' ⋙ AddCommGrpCat.free)
      (Functor.whiskerRight y AddCommGrpCat.free) hY
  have hcomp := ((isLineFor_iff F a).mp ha).comp hy
  have hα : Functor.whiskerRight a' AddCommGrpCat.free ≫
        (proj C').whiskerLeft (Functor.whiskerRight u AddCommGrpCat.free) =
      Functor.whiskerRight y AddCommGrpCat.free ≫
        (φ.prod (𝟭 _)).whiskerLeft (Functor.whiskerRight a AddCommGrpCat.free) := by
    ext p : 2
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      ← Functor.map_comp] using congrArg AddCommGrpCat.free.map (NatTrans.congr_app hsq p)
  -- `proj C' ⋙ φ` and `φ.prod (𝟭 _) ⋙ proj C` are definitionally equal, as are the
  -- corresponding whiskerings of `β` with `𝟙`.
  have hcomp' : Functor.IsExtComparisonBijective.{t, s'} (N := U ⋙ AddCommGrpCat.free)
      (proj C' ⋙ φ) ((proj C').whiskerLeft β ≫ 𝟙 (proj C' ⋙ F'))
      (Functor.whiskerRight a' AddCommGrpCat.free ≫
        (proj C').whiskerLeft (Functor.whiskerRight u AddCommGrpCat.free)) := by
    have hβ : (φ.prod (𝟭 _)).whiskerLeft (𝟙 (proj C ⋙ F)) ≫ (proj C').whiskerLeft β =
        (proj C').whiskerLeft β := by
      rw [Functor.whiskerLeft_id']
      exact Category.id_comp _
    rw [hβ] at hcomp
    rw [hα, Category.comp_id]
    exact hcomp
  exact hcomp'.of_comp_left ((isLineFor_iff F' a').mp ha')

/-- **Iterated line descent for comparisons.** Given a tower of `n` compatible lines `a i`, `a' i`
between `U 0, …, U (Fin.last n)` and `U' 0, …, U' (Fin.last n)`, together with a per-step transfer
`htrans` from bijectivity along `u i.succ` to bijectivity along `incl C' ◫ y i`, bijectivity of
`(φ, β)` along `u (Fin.last n)` descends step by step to bijectivity along `u 0`. -/
theorem isExtComparisonBijective_of_lineTower (φ : C' ⥤ C)
    {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}} (β : φ ⋙ F ⟶ F') :
    ∀ {n : ℕ}
      (U : Fin (n + 1) → (C ⥤ Type w)) (U' : Fin (n + 1) → (C' ⥤ Type w))
      (u : ∀ i, U' i ⟶ φ ⋙ U i)
      (Y : Fin n → (TimesBNat C ⥤ Type w)) (Y' : Fin n → (TimesBNat C' ⥤ Type w))
      (y : ∀ i, Y' i ⟶ φ.prod (𝟭 _) ⋙ Y i)
      (a : ∀ i, Y i ⟶ proj C ⋙ U i.castSucc) (a' : ∀ i, Y' i ⟶ proj C' ⋙ U' i.castSucc)
      (_ : ∀ i, a' i ≫ (proj C').whiskerLeft (u i.castSucc) =
        y i ≫ (φ.prod (𝟭 _)).whiskerLeft (a i))
      (_ : ∀ i, IsLineFor.{t, s} F (a i)) (_ : ∀ i, IsLineFor.{t', s'} F' (a' i))
      (_ : ∀ i, Functor.IsExtComparisonBijective.{t, t'} (N := U i.succ ⋙ AddCommGrpCat.free) φ β
          (Functor.whiskerRight (u i.succ) AddCommGrpCat.free) →
        Functor.IsExtComparisonBijective.{t, t'} (N := (incl C ⋙ Y i) ⋙ AddCommGrpCat.free) φ β
          (Functor.whiskerRight ((incl C').whiskerLeft (y i)) AddCommGrpCat.free)),
      Functor.IsExtComparisonBijective.{t, t'} (N := U (Fin.last n) ⋙ AddCommGrpCat.free) φ β
        (Functor.whiskerRight (u (Fin.last n)) AddCommGrpCat.free) →
      Functor.IsExtComparisonBijective.{t, t'} (N := U 0 ⋙ AddCommGrpCat.free) φ β
        (Functor.whiskerRight (u 0) AddCommGrpCat.free)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, htop => htop
  | n + 1, U, U', u, Y, Y', y, a, a', hsq, ha, ha', htrans, htop => by
    have hstep : Functor.IsExtComparisonBijective.{t, t'} (N := U 1 ⋙ AddCommGrpCat.free) φ β
        (Functor.whiskerRight (u (1 : Fin (n + 2))) AddCommGrpCat.free) :=
      isExtComparisonBijective_of_lineTower φ β
        (fun i ↦ U i.succ) (fun i ↦ U' i.succ) (fun i ↦ u i.succ)
        (fun i ↦ Y i.succ) (fun i ↦ Y' i.succ) (fun i ↦ y i.succ)
        (fun i ↦ a i.succ) (fun i ↦ a' i.succ)
        (fun i ↦ hsq i.succ) (fun i ↦ ha i.succ) (fun i ↦ ha' i.succ)
        (fun i ↦ htrans i.succ) htop
    exact isExtComparisonBijective_of_isLineFor.{t, t', s, s'} φ β (u 0) (y 0) (hsq 0)
      (ha 0) (ha' 0) (htrans 0 hstep)

end LineDescent

end CategoryTheory.TimesBNat
