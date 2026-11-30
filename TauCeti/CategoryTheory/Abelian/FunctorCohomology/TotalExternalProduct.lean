/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.Algebra.Homology.Ext.Total

/-!
# Total external products of Ext groups of functors

For functors `M, N, F, G : C ⥤ AddCommGrpCat`, with `M` and `G` of flat values
(`CategoryTheory.Functor.HasFlatValues`), the *total external product*
`CategoryTheory.Abelian.TotalExt.externalProduct` is the biadditive map
`TotalExt M F →+ TotalExt N G →+ TotalExt (M ⊗ N) (F ⊗ G)` sending `(x, y)` to the Yoneda
composite of `M ⊗ y` and `x ⊗ G`, where `⊗` is `CategoryTheory.objectwiseTensor`.

## Main definitions and results

* `CategoryTheory.Abelian.TotalExt.externalProduct`: the biadditive total external product.
* `CategoryTheory.Abelian.TotalExt.externalProduct_of_of`: value on homogeneous classes.
* `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_left`,
  `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_right`,
  `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_left_right`: coefficient naturality.
* `CategoryTheory.Abelian.TotalExt.mk₀_comp_externalProduct_left`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_externalProduct_right`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_externalProduct`: source naturality.
* `CategoryTheory.Abelian.TotalExt.map_whiskeringLeft_externalProduct`: restriction compatibility.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/Hodge/CupProduct.lean` (`New.Variety.TotalH.cup`,
  `New.Variety.TotalH.cup_comp_homClass_left`, `New.Variety.TotalH.cup_comp_homClass_right`,
  `New.Variety.TotalH.cup_of`); Apache 2.0, Copyright 2026 Anthropic, PBC.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §3.4.
-/

public section

open CategoryTheory Limits Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {M N F G : C ⥤ AddCommGrpCat.{w}}

local notation "T" => objectwiseTensor C

/-- The *total external product* of `x ∈ TotalExt M F` and `y ∈ TotalExt N G`, for `M` and `G`
of flat values: the Yoneda composite of `M ⊗ y` and `x ⊗ G` in `TotalExt (M ⊗ N) (F ⊗ G)`. -/
noncomputable def externalProduct [M.HasFlatValues] [G.HasFlatValues] :
    TotalExt.{t} M F →+ TotalExt.{t} N G →+
      TotalExt.{t} (((T).obj M).obj N) (((T).obj F).obj G) :=
  AddMonoidHom.mk' (fun x ↦ (comp.flip (map ((T).flip.obj G) x)).comp (map ((T).obj M)))
    (fun _ _ ↦ by ext; simp)

lemma externalProduct_apply [M.HasFlatValues] [G.HasFlatValues]
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct x y = comp (map ((T).obj M) y) (map ((T).flip.obj G) x) := by
  rfl

/-- On homogeneous classes, `externalProduct` is the Yoneda composite of `M ⊗ y` and `x ⊗ G`. -/
lemma externalProduct_of_of [M.HasFlatValues] [G.HasFlatValues] {a b n : ℕ}
    (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : b + a = n) :
    externalProduct (DirectSum.of _ a x) (DirectSum.of _ b y) =
      DirectSum.of _ n
        ((y.mapExactFunctor ((T).obj M)).comp (x.mapExactFunctor ((T).flip.obj G)) h) := by
  rw [externalProduct_apply, map_of, map_of]
  exact comp_of_of (Y := ((T).obj M).obj G) _ _ h

/-- Pushing the first factor forward along `β : F ⟶ F'` pushes `externalProduct` along `β ⊗ G`. -/
lemma externalProduct_comp_mk₀_left [M.HasFlatValues] [G.HasFlatValues]
    {F' : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ F') (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct (comp x (mk₀ β)) y = comp (externalProduct x y) (mk₀ (((T).map β).app G)) := by
  rw [externalProduct_apply, externalProduct_apply, map_comp, map_mk₀, comp_assoc]
  rfl

/-- Pushing the second factor forward along `γ : G ⟶ G'` pushes `externalProduct` along `F ⊗ γ`. -/
lemma externalProduct_comp_mk₀_right [M.HasFlatValues] [G.HasFlatValues]
    {G' : C ⥤ AddCommGrpCat.{w}} [G'.HasFlatValues] (γ : G ⟶ G')
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct x (comp y (mk₀ γ)) = comp (externalProduct x y) (mk₀ (((T).obj F).map γ)) := by
  rw [externalProduct_apply, externalProduct_apply, map_comp, map_mk₀, comp_assoc, comp_assoc]
  exact congrArg (comp (map ((T).obj M) y)) (comp_map_mk₀ ((T).flip.obj G) ((T).flip.map γ) x).symm

/-- Naturality of the total external product in both coefficient functors. -/
lemma externalProduct_comp_mk₀_left_right [M.HasFlatValues] [G.HasFlatValues]
    {F' G' : C ⥤ AddCommGrpCat.{w}} [G'.HasFlatValues] (β : F ⟶ F') (γ : G ⟶ G')
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct (comp x (mk₀ β)) (comp y (mk₀ γ)) =
      comp (externalProduct x y) (mk₀ (((T).map β).app G ≫ ((T).obj F').map γ)) := by
  rw [externalProduct_comp_mk₀_right, externalProduct_comp_mk₀_left, comp_assoc, mk₀_comp_mk₀]

/-- Pulling the first factor back along `α : M' ⟶ M` pulls `externalProduct` back along `α ⊗ N`. -/
lemma mk₀_comp_externalProduct_left [M.HasFlatValues] [G.HasFlatValues]
    {M' : C ⥤ AddCommGrpCat.{w}} [M'.HasFlatValues] (α : M' ⟶ M)
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct (comp (mk₀ α) x) y = comp (mk₀ (((T).map α).app N)) (externalProduct x y) := by
  rw [externalProduct_apply, externalProduct_apply, map_comp, map_mk₀, ← comp_assoc, ← comp_assoc]
  exact congrArg (fun z ↦ comp z (map ((T).flip.obj G) x)) (comp_map_mk₀ ((T).obj M') ((T).map α) y)

/-- Pulling the second factor back along `β : N' ⟶ N` pulls `externalProduct` back along `M ⊗ β`. -/
lemma mk₀_comp_externalProduct_right [M.HasFlatValues] [G.HasFlatValues]
    {N' : C ⥤ AddCommGrpCat.{w}} (β : N' ⟶ N) (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct x (comp (mk₀ β) y) = comp (mk₀ (((T).obj M).map β)) (externalProduct x y) := by
  rw [externalProduct_apply, externalProduct_apply, map_comp, map_mk₀, comp_assoc]

/-- Naturality of the total external product in both source functors. -/
lemma mk₀_comp_externalProduct [M.HasFlatValues] [G.HasFlatValues]
    {M' N' : C ⥤ AddCommGrpCat.{w}} [M'.HasFlatValues] (α : M' ⟶ M) (β : N' ⟶ N)
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct (comp (mk₀ α) x) (comp (mk₀ β) y) =
      comp (mk₀ (((T).map α).app N' ≫ ((T).obj M).map β)) (externalProduct x y) := by
  rw [mk₀_comp_externalProduct_left, mk₀_comp_externalProduct_right, ← comp_assoc, mk₀_comp_mk₀]

/-- Restriction along a functor `φ : C' ⥤ C` commutes with the total external product. -/
lemma map_whiskeringLeft_externalProduct {C' : Type u'} [Category.{v'} C']
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] (φ : C' ⥤ C) [M.HasFlatValues] [G.HasFlatValues]
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) (externalProduct x y) =
      externalProduct
        (map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x)
        (map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) y) := by
  rw [externalProduct_apply, externalProduct_apply, map_comp]
  refine congrArg₂ (fun a b ↦ comp a b) ?_ ?_
  · induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]; rfl
    | add _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]; rfl
    | of _ _ =>
      rw [map_of, map_of, map_of, map_of, ← Ext.comp_mapExactFunctor, ← Ext.comp_mapExactFunctor]
      rfl
  · induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]; rfl
    | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]; rfl
    | of i x =>
      have hl : map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
          (map ((T).flip.obj G) (DirectSum.of _ i x)) =
          DirectSum.of _ i (x.mapExactFunctor ((T).flip.obj G ⋙
            (Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)) := by
        rw [map_of, map_of, ← Ext.comp_mapExactFunctor]; rfl
      have hr : map ((objectwiseTensor C').flip.obj (φ ⋙ G))
          (map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) (DirectSum.of _ i x)) =
          DirectSum.of _ i (x.mapExactFunctor
            ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ ⋙
              (objectwiseTensor C').flip.obj (φ ⋙ G))) := by
        rw [map_of, map_of, ← Ext.comp_mapExactFunctor]; rfl
      exact hl.trans hr.symm

end CategoryTheory.Abelian.TotalExt
