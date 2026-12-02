/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TotalExternalProduct

/-!
# Balanced coefficient morphisms and external products of Ext groups

Let `C` be a category and `T = CategoryTheory.objectwiseTensor C` the objectwise tensor product on
`C ⥤ AddCommGrpCat`. Suppose coefficient morphisms `β : F ⟶ F'` and `γ : G ⟶ G'` are *balanced*
with respect to pairings `μ : F' ⊗ G ⟶ K` and `μ' : F ⊗ G' ⟶ K`, in the sense that
`(β ⊗ G) ≫ μ = (F ⊗ γ) ≫ μ'`. Then pushing the first factor of an external product forward along
`β` and pairing via `μ` agrees with pushing the second factor forward along `γ` and pairing via
`μ'`, both on total Ext (`CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_eq_of_balanced`)
and on homogeneous Ext groups
(`CategoryTheory.Abelian.Ext.externalProduct_comp_mk₀_eq_of_balanced`).

For a single pairing `μ : F ⊗ F ⟶ K` and a balanced endomorphism `ρ : F ⟶ F` satisfying
`(F ⊗ ρ) ≫ μ = (ρ ⊗ F) ≫ μ`, this moves `ρ` across the external product
(`CategoryTheory.Abelian.TotalExt.externalProduct_comp_mk₀_end_eq_of_balanced`,
`CategoryTheory.Abelian.Ext.externalProduct_comp_mk₀_end_eq_of_balanced`). In particular, when a
morphism `g : M ⟶ F` factors as `f ≫ ρ`, pairing a class `x` on `N` with `g` through `N ⊗ -`
equals pairing `x ≫ ρ` with `f` through `- ⊗ M`
(`CategoryTheory.Abelian.TotalExt.comp_map_mk₀_eq_of_balanced`,
`CategoryTheory.Abelian.TotalExt.comp_map_mk₀_of_eq_of_balanced`), the balancing step used to
commute Leray–Hirsch maps with coefficient endomorphisms in the Künneth formula.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `e4a38e1fd292c45690e455458c58cca52d646a87`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/Hodge/Kunneth.lean` (declaration `New.Variety.cross_comp_eq_comp_cross`).
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {M N F F' G G' K : C ⥤ AddCommGrpCat.{w}}

local notation "T" => objectwiseTensor C

namespace TotalExt

/-- **Balanced coefficient pushforward on `TotalExt`.** If `β : F ⟶ F'` and `γ : G ⟶ G'` satisfy
`(β ⊗ G) ≫ μ = (F ⊗ γ) ≫ μ'`, then pushing the first factor forward along `β` and pairing by `μ`
agrees with pushing the second factor forward along `γ` and pairing by `μ'`. -/
theorem externalProduct_comp_mk₀_eq_of_balanced [M.HasFlatValues] [G.HasFlatValues]
    [G'.HasFlatValues] (β : F ⟶ F') (γ : G ⟶ G') (μ : ((T).obj F').obj G ⟶ K)
    (μ' : ((T).obj F).obj G' ⟶ K)
    (hbal : ((T).map β).app G ≫ μ = ((T).obj F).map γ ≫ μ')
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N G) :
    comp (externalProduct (comp x (mk₀ β)) y) (mk₀ μ) =
      comp (externalProduct x (comp y (mk₀ γ))) (mk₀ μ') := by
  rw [externalProduct_comp_mk₀_left, externalProduct_comp_mk₀_right, comp_assoc, comp_assoc,
    mk₀_comp_mk₀, mk₀_comp_mk₀, hbal]

/-- Moving a balanced endomorphism `ρ : F ⟶ F` across a pairing `μ : F ⊗ F ⟶ K` on `TotalExt`. -/
theorem externalProduct_comp_mk₀_end_eq_of_balanced [M.HasFlatValues] [F.HasFlatValues]
    (μ : ((T).obj F).obj F ⟶ K) (ρ : F ⟶ F)
    (hbal : ((T).obj F).map ρ ≫ μ = ((T).flip.obj F).map ρ ≫ μ)
    (x : TotalExt.{t} M F) (y : TotalExt.{t} N F) :
    comp (externalProduct x (comp y (mk₀ ρ))) (mk₀ μ) =
      comp (externalProduct (comp x (mk₀ ρ)) y) (mk₀ μ) :=
  (externalProduct_comp_mk₀_eq_of_balanced ρ ρ μ μ hbal.symm x y).symm

/-- Moving a balanced endomorphism `ρ : F ⟶ F` across a pairing `μ : F ⊗ F ⟶ K` against a morphism
`g = f ≫ ρ : M ⟶ F`: pairing a class `x ∈ TotalExt N F` with `g` through `N ⊗ -` equals pairing
`x ≫ ρ` with `f` through `- ⊗ M`. -/
theorem comp_map_mk₀_eq_of_balanced [M.HasFlatValues] [N.HasFlatValues] [F.HasFlatValues]
    (μ : ((T).obj F).obj F ⟶ K) (ρ : F ⟶ F)
    (hbal : ((T).obj F).map ρ ≫ μ = ((T).flip.obj F).map ρ ≫ μ)
    {f g : M ⟶ F} (hfac : g = f ≫ ρ) (x : TotalExt.{t} N F) :
    comp (map ((T).obj N) (mk₀ g)) (comp (map ((T).flip.obj F) x) (mk₀ μ)) =
      comp (map ((T).flip.obj M) (comp x (mk₀ ρ))) (mk₀ (((T).obj F).map f ≫ μ)) := by
  subst hfac
  have h1 : comp (map ((T).obj N) (mk₀ (f ≫ ρ))) (comp (map ((T).flip.obj F) x) (mk₀ μ)) =
      comp (externalProduct (comp x (mk₀ ρ)) (mk₀ f)) (mk₀ μ) := by
    rw [← comp_assoc, ← externalProduct_apply, ← mk₀_comp_mk₀]
    exact externalProduct_comp_mk₀_end_eq_of_balanced μ ρ hbal x (mk₀ f)
  have h2 : comp (externalProduct (comp x (mk₀ ρ)) (mk₀ f)) (mk₀ μ) =
      comp (map ((T).flip.obj M) (comp x (mk₀ ρ))) (mk₀ (((T).obj F).map f ≫ μ)) := by
    have hnat := (comp_map_mk₀ ((T).flip.obj M) ((T).flip.map f) (comp x (mk₀ ρ))).symm
    rw [externalProduct_apply, map_mk₀, ← Functor.flip_map_app]
    exact (congrArg (fun z ↦ comp z (mk₀ μ)) hnat).trans
      (by rw [comp_assoc, mk₀_comp_mk₀, Functor.flip_map_app])
  exact h1.trans h2

/-- Homogeneous specialization of `CategoryTheory.Abelian.TotalExt.comp_map_mk₀_eq_of_balanced` for
`x ∈ Extᵃ(N, F)`. -/
theorem comp_map_mk₀_of_eq_of_balanced [M.HasFlatValues] [N.HasFlatValues] [F.HasFlatValues]
    (μ : ((T).obj F).obj F ⟶ K) (ρ : F ⟶ F)
    (hbal : ((T).obj F).map ρ ≫ μ = ((T).flip.obj F).map ρ ≫ μ)
    {f g : M ⟶ F} (hfac : g = f ≫ ρ) {a : ℕ} (x : Ext.{t} N F a) :
    comp (map ((T).obj N) (mk₀ g))
        (DirectSum.of _ a ((x.mapExactFunctor ((T).flip.obj F)).comp (Ext.mk₀ μ) (add_zero a))) =
      comp (map ((T).flip.obj M) (comp (DirectSum.of _ a x) (mk₀ ρ)))
        (mk₀ (((T).obj F).map f ≫ μ)) := by
  rw [← comp_map_mk₀_eq_of_balanced μ ρ hbal hfac (DirectSum.of _ a x)]
  congr 1
  rw [map_of, mk₀, comp_of_of _ _ (add_zero a)]
  rfl

end TotalExt

namespace Ext

/-- **Balanced coefficient pushforward on `Ext.externalProduct`.** If `β : F ⟶ F'` and `γ : G ⟶ G'`
satisfy `(β ⊗ G) ≫ μ = (F ⊗ γ) ≫ μ'`, then pushing the first factor forward along `β` and pairing
by `μ` agrees with pushing the second factor forward along `γ` and pairing by `μ'`. -/
theorem externalProduct_comp_mk₀_eq_of_balanced [M.HasFlatValues] [G.HasFlatValues]
    [G'.HasFlatValues] (β : F ⟶ F') (γ : G ⟶ G') (μ : ((T).obj F').obj G ⟶ K)
    (μ' : ((T).obj F).obj G' ⟶ K)
    (hbal : ((T).map β).app G ≫ μ = ((T).obj F).map γ ≫ μ')
    {a b n : ℕ} (x : Ext.{t} M F a) (y : Ext.{t} N G b) (h : a + b = n) :
    externalProduct μ (x.comp (mk₀ β) (add_zero a)) y h =
      externalProduct μ' x (y.comp (mk₀ γ) (add_zero b)) h := by
  have hl := externalProduct_comp_mk₀_left_right β (𝟙 G) μ x y h
  have hr := externalProduct_comp_mk₀_left_right (𝟙 F) γ μ' x y h
  rw [comp_mk₀_id] at hl hr
  rw [hl, hr, Functor.map_id, Category.id_comp, Functor.map_id, NatTrans.id_app, Category.id_comp,
    hbal]

/-- Moving a balanced endomorphism `ρ : F ⟶ F` across a pairing `μ : F ⊗ F ⟶ K` on
`Ext.externalProduct`. -/
theorem externalProduct_comp_mk₀_end_eq_of_balanced [M.HasFlatValues] [F.HasFlatValues]
    (μ : ((T).obj F).obj F ⟶ K) (ρ : F ⟶ F)
    (hbal : ((T).obj F).map ρ ≫ μ = ((T).flip.obj F).map ρ ≫ μ)
    {a b n : ℕ} (x : Ext.{t} M F a) (y : Ext.{t} N F b) (h : a + b = n) :
    externalProduct μ x (y.comp (mk₀ ρ) (add_zero b)) h =
      externalProduct μ (x.comp (mk₀ ρ) (add_zero a)) y h :=
  (externalProduct_comp_mk₀_eq_of_balanced ρ ρ μ μ hbal.symm x y h).symm

end Ext

end CategoryTheory.Abelian
