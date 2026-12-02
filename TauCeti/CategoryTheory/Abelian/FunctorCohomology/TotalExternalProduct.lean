/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct

/-!
# Total external products of Ext groups of functors

For functors `M, N, F, G : C ⥤ AddCommGrpCat`, with `M` and `G` of flat values
(`CategoryTheory.Functor.HasFlatValues`), the *total external product*
`CategoryTheory.Abelian.TotalExt.externalProduct` is the biadditive map
`TotalExt M F →+ TotalExt N G →+ TotalExt (M ⊗ N) (F ⊗ G)` sending `(x, y)` to the Yoneda
composite of `M ⊗ y` and `x ⊗ G`, where `⊗` is `CategoryTheory.objectwiseTensor`.

## Main definitions and results

* `CategoryTheory.Abelian.TotalExt.externalProduct`: the biadditive total external product.
* `CategoryTheory.Abelian.TotalExt.externalProduct_of_of` and
  `CategoryTheory.Abelian.TotalExt.externalProduct_of_of_comp_mk₀`: compatibility on homogeneous
  classes with `CategoryTheory.Abelian.Ext.externalProduct`.
* `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_left`,
  `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_right`,
  `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_left_right`,
  `CategoryTheory.Abelian.TotalExt.externalProduct_mk₀_left`,
  `CategoryTheory.Abelian.TotalExt.externalProduct_mk₀_right`,
  `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_eq_of_balanced`,
  `CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_end_eq_of_balanced`: coefficient
  naturality, degree-zero factors, and balanced-morphism compatibility.
* `CategoryTheory.Abelian.TotalExt.mk₀_comp_externalProduct_left`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_externalProduct_right`,
  `CategoryTheory.Abelian.TotalExt.mk₀_comp_externalProduct`: source naturality.
* `CategoryTheory.Abelian.TotalExt.map_whiskeringLeft_externalProduct`: restriction compatibility.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `e4a38e1fd292c45690e455458c58cca52d646a87`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/Hodge/CupProduct.lean` (`New.Variety.TotalH.cup`,
  `New.Variety.TotalH.cup_comp_homClass_left`, `New.Variety.TotalH.cup_comp_homClass_right`,
  `New.Variety.TotalH.cup_of`) and `src/Lib/Cohomology/Hodge/Kunneth.lean`
  (`New.Variety.cross_comp_eq_comp_cross`).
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
  (comp.flip.comp (map ((T).flip.obj G))).compl₂ (map ((T).obj M))

lemma externalProduct_apply [M.HasFlatValues] [G.HasFlatValues]
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct x y = comp (map ((T).obj M) y) (map ((T).flip.obj G) x) := by
  rfl

/-- On homogeneous classes, `externalProduct` recovers `Ext.externalProduct` for the identity
pairing. -/
@[simp]
lemma externalProduct_of_of [M.HasFlatValues] [G.HasFlatValues] {a b n : ℕ}
    (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct (DirectSum.of _ a x) (DirectSum.of _ b y) =
      DirectSum.of _ n (Ext.externalProduct (𝟙 (((T).obj F).obj G)) x y h) := by
  rw [externalProduct_apply, map_of, map_of, Ext.externalProduct_def]
  exact (comp_of_of (Y := ((T).obj M).obj G) _ _ (by omega)).trans
    (congrArg (DirectSum.of _ n) (Ext.comp_mk₀_id _).symm)

/-- Pushing `externalProduct` of homogeneous classes forward along a pairing `μ : F ⊗ G ⟶ K`
gives `Ext.externalProduct μ x y h`. -/
lemma externalProduct_of_of_comp_mk₀ [M.HasFlatValues] [G.HasFlatValues]
    {K : C ⥤ AddCommGrpCat.{w}} (μ : ((T).obj F).obj G ⟶ K) {a b n : ℕ}
    (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    comp (externalProduct (DirectSum.of _ a x) (DirectSum.of _ b y)) (mk₀ μ) =
      DirectSum.of _ n (Ext.externalProduct μ x y h) := by
  rw [externalProduct_of_of x y h, comp_of_of _ _ (add_zero n), Ext.externalProduct_comp_mk₀,
    Category.id_comp]

/-- Pushing the first factor forward along `β : F ⟶ F'` pushes `externalProduct` along `β ⊗ G`. -/
lemma externalProduct_comp_mk₀_left [M.HasFlatValues] [G.HasFlatValues]
    {F' : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ F') (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct (comp x (mk₀ β)) y = comp (externalProduct x y) (mk₀ (((T).map β).app G)) := by
  rw [externalProduct_apply, externalProduct_apply, map_comp, map_mk₀, comp_assoc,
    Functor.flip_obj_map]
  -- `((T).flip.obj G).obj F` and `((T).flip.obj G).obj F'` are definitionally `((T).obj F).obj G`
  -- and `((T).obj F').obj G` (`Functor.flip_obj_obj`).
  rfl

/-- Pushing the second factor forward along `γ : G ⟶ G'` pushes `externalProduct` along `F ⊗ γ`. -/
lemma externalProduct_comp_mk₀_right [M.HasFlatValues] [G.HasFlatValues]
    {G' : C ⥤ AddCommGrpCat.{w}} [G'.HasFlatValues] (γ : G ⟶ G')
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct x (comp y (mk₀ γ)) = comp (externalProduct x y) (mk₀ (((T).obj F).map γ)) := by
  rw [externalProduct_apply, externalProduct_apply, map_comp, map_mk₀, comp_assoc, comp_assoc,
    ← Functor.flip_map_app, ← Functor.flip_map_app]
  exact congrArg (comp (map ((T).obj M) y)) (comp_map_mk₀ ((T).flip.obj G) ((T).flip.map γ) x).symm

/-- Naturality of the total external product in both coefficient functors. -/
lemma externalProduct_comp_mk₀_left_right [M.HasFlatValues] [G.HasFlatValues]
    {F' G' : C ⥤ AddCommGrpCat.{w}} [G'.HasFlatValues] (β : F ⟶ F') (γ : G ⟶ G')
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct (comp x (mk₀ β)) (comp y (mk₀ γ)) =
      comp (externalProduct x y) (mk₀ (((T).map β).app G ≫ ((T).obj F').map γ)) := by
  rw [externalProduct_comp_mk₀_right, externalProduct_comp_mk₀_left, comp_assoc, mk₀_comp_mk₀]

/-- External product with a degree-zero left factor `mk₀ f`. -/
@[simp]
lemma externalProduct_mk₀_left [M.HasFlatValues] [G.HasFlatValues]
    (f : M ⟶ F) (y : TotalExt.{t} N G) :
    externalProduct (mk₀ f) y = comp (map ((T).obj M) y) (mk₀ (((T).map f).app G)) := by
  rw [externalProduct_apply, map_mk₀, Functor.flip_obj_map]
  -- `((T).flip.obj G).obj M` and `((T).flip.obj G).obj F` are definitionally `((T).obj M).obj G`
  -- and `((T).obj F).obj G` (`Functor.flip_obj_obj`).
  rfl

/-- External product with a degree-zero right factor `mk₀ f`. -/
@[simp]
lemma externalProduct_mk₀_right [M.HasFlatValues] [N.HasFlatValues] [G.HasFlatValues]
    (x : TotalExt.{t} M F) (f : N ⟶ G) :
    externalProduct x (mk₀ f) = comp (map ((T).flip.obj N) x) (mk₀ (((T).obj F).map f)) := by
  have h := externalProduct_comp_mk₀_right (M := M) (N := N) (F := F) (G := N) (G' := G)
    f x (mk₀ (𝟙 N))
  rw [mk₀_id_comp] at h
  rw [h, externalProduct_apply, map_mk₀, Functor.map_id, mk₀_id_comp]
  -- `((T).flip.obj N).obj F` is definitionally `((T).obj F).obj N` (`Functor.flip_obj_obj`).
  rfl

/-- **Balanced coefficient pushforward on `TotalExt`.** If `β : F ⟶ F'` and `γ : G ⟶ G'` satisfy
`(β ⊗ G) ≫ μ = (F ⊗ γ) ≫ μ'`, then pushing the first factor forward along `β` and pairing by `μ`
agrees with pushing the second factor forward along `γ` and pairing by `μ'`. -/
lemma externalProduct_comp_mk₀_eq_of_balanced [M.HasFlatValues] [G.HasFlatValues]
    {F' G' K : C ⥤ AddCommGrpCat.{w}} [G'.HasFlatValues] (β : F ⟶ F') (γ : G ⟶ G')
    (μ : ((T).obj F').obj G ⟶ K) (μ' : ((T).obj F).obj G' ⟶ K)
    (hbal : ((T).map β).app G ≫ μ = ((T).obj F).map γ ≫ μ')
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    comp (externalProduct (comp x (mk₀ β)) y) (mk₀ μ) =
      comp (externalProduct x (comp y (mk₀ γ))) (mk₀ μ') := by
  rw [externalProduct_comp_mk₀_left, externalProduct_comp_mk₀_right, comp_assoc, comp_assoc,
    mk₀_comp_mk₀, mk₀_comp_mk₀, hbal]

/-- Moving a balanced endomorphism `ρ : F ⟶ F` across a pairing `μ : F ⊗ F ⟶ K` on `TotalExt`. -/
lemma externalProduct_comp_mk₀_end_eq_of_balanced [M.HasFlatValues] [F.HasFlatValues]
    {K : C ⥤ AddCommGrpCat.{w}} (μ : ((T).obj F).obj F ⟶ K) (ρ : F ⟶ F)
    (hbal : ((T).obj F).map ρ ≫ μ = ((T).map ρ).app F ≫ μ)
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N F) :
    comp (externalProduct x (comp y (mk₀ ρ))) (mk₀ μ) =
      comp (externalProduct (comp x (mk₀ ρ)) y) (mk₀ μ) :=
  (externalProduct_comp_mk₀_eq_of_balanced ρ ρ μ μ hbal.symm x y).symm

/-- Pulling the first factor back along `α : M' ⟶ M` pulls `externalProduct` back along `α ⊗ N`. -/
lemma mk₀_comp_externalProduct_left [M.HasFlatValues] [G.HasFlatValues]
    {M' : C ⥤ AddCommGrpCat.{w}} [M'.HasFlatValues] (α : M' ⟶ M)
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    externalProduct (comp (mk₀ α) x) y = comp (mk₀ (((T).map α).app N)) (externalProduct x y) := by
  rw [externalProduct_apply, externalProduct_apply, map_comp, map_mk₀, ← comp_assoc, ← comp_assoc,
    Functor.flip_obj_map]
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
  · rw [map_map, map_map]
    -- The type of `TotalExt.map` depends on the functor through its exactness instances, so
    -- `objectwiseTensor.obj_comp_whiskeringLeft` cannot be rewritten under `map`; both sides are
    -- definitionally equal.
    rfl
  · -- The type of `TotalExt.map` depends on the functor through its exactness instances, so
    -- `objectwiseTensor.flip_obj_comp_whiskeringLeft` cannot be rewritten under `map`; the two
    -- `map_map` equalities meet definitionally.
    exact (map_map ((T).flip.obj G)
        ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ) x).trans
      (map_map ((Functor.whiskeringLeft C' C AddCommGrpCat.{w}).obj φ)
        ((objectwiseTensor C').flip.obj (φ ⋙ G)) x).symm

end CategoryTheory.Abelian.TotalExt
