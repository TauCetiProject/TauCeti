/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Line
public import TauCeti.CategoryTheory.ObjectProperty.Extensions

import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Line descent and Wang-sequence descent for functor cohomology comparisons

Let `φ : C' ⥤ C` and `β : φ ⋙ F ⟶ F'` be a comparison between coefficient functors
`F : C ⥤ AddCommGrpCat.{w}` and `F' : C' ⥤ AddCommGrpCat.{w}`. This file establishes the
cohomological descent mechanisms used to pass bijectivity of a comparison down along lines on
`TimesBNat C = C × Bℕ`:

* `CategoryTheory.ObjectProperty.IsClosedClass.prop_of_ind` and `prop_free_of_prodNat`: if a closed
  class `P` on `TimesBNat C ⥤ AddCommGrpCat` contains `ind (incl ⋙ M)` (resp. `ℤ[(incl ⋙ Y) × ℕ]`),
  then `P` contains `M` (resp. `ℤ[Y]`), via the short exact Wang sequence
  `TimesBNat.shortExact_wangComplex`.
* `CategoryTheory.Functor.extComparison_comp_extClass_left` and
  `isExtComparisonBijective_X₃_of_shortExact`: compatibility of `extComparison` with connecting
  homomorphisms of short exact sequences of sources, and the five-lemma step giving bijectivity on
  the right term `S.X₃` from bijectivity on `S.X₁` and `S.X₂`.
* `CategoryTheory.TimesBNat.isExtComparisonBijective_prodId_of_incl`: lifting bijectivity of
  `(φ, β)` along `incl C' ⋙ M' ⟶ φ ⋙ (incl C ⋙ M)` (with the `ℕ`-action forgotten) to bijectivity
  of the induced comparison `(φ.prod (𝟭 _), proj C' ◫ β)` on `C × Bℕ` along
  `M' ⟶ φ.prod (𝟭 _) ⋙ M`.
* `CategoryTheory.TimesBNat.isExtComparisonBijective_of_isLineFor`: **line descent for
  comparisons**. Given compatible lines `a : Y ⟶ proj C ⋙ U` for `F` and
  `a' : Y' ⟶ proj C' ⋙ U'` for `F'`, bijectivity of `(φ, β)` on `incl ⋙ Y` implies bijectivity
  of `(φ, β)` on `U`.
* `CategoryTheory.TimesBNat.isExtComparisonBijective_of_lineTower`: iterated `n`-step line descent
  along a tower of `n` compatible lines.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` (`New.Variety.IsClosedClass.of_prod_nat`,
`New.Variety.Comparison.IsBijective.isBijectiveOn_of_compatibleRoots`).
-/

public section

open CategoryTheory Abelian Limits

universe t t' s s' w v u v' u'

namespace CategoryTheory.ObjectProperty.IsClosedClass

variable {C : Type u} [Category.{v} C]

/-- A closed class `P` on `TimesBNat C ⥤ AddCommGrpCat` containing `ind (incl ⋙ M)` also contains
`M`, by the short exact Wang sequence `TimesBNat.shortExact_wangComplex M`. -/
theorem prop_of_ind {P : ObjectProperty (TimesBNat C ⥤ AddCommGrpCat.{w})} [P.IsClosedClass]
    (M : TimesBNat C ⥤ AddCommGrpCat.{w})
    (h : P ((TimesBNat.ind.{w} C).obj (TimesBNat.incl C ⋙ M))) : P M :=
  (prop_X₂_iff_prop_X₃ (TimesBNat.shortExact_wangComplex M) h).mp h

/-- A closed class `P` on `TimesBNat C ⥤ AddCommGrpCat` containing `ℤ[(incl ⋙ Y) × ℕ]` also
contains `ℤ[Y]`. -/
theorem prop_free_of_prodNat {P : ObjectProperty (TimesBNat C ⥤ AddCommGrpCat.{w})}
    [P.IsClosedClass] (Y : TimesBNat C ⥤ Type w)
    (h : P ((TimesBNat.prodNat C).obj (TimesBNat.incl C ⋙ Y) ⋙ AddCommGrpCat.free)) :
    P (Y ⋙ AddCommGrpCat.free) :=
  prop_of_ind (Y ⋙ AddCommGrpCat.free)
    (P.prop_of_iso (TimesBNat.prodNatCompFreeIso (TimesBNat.incl C ⋙ Y)) h)

end CategoryTheory.ObjectProperty.IsClosedClass

namespace CategoryTheory.Functor

section ShortExact

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {F : C ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}

/-- `extComparison` commutes with precomposition by the connecting class `extClass` of a morphism
of short exact sequences of sources. -/
theorem extComparison_comp_extClass_left (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} {S' : ShortComplex (C' ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    (f : S' ⟶ S.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ))
    {n : ℕ} (x : Ext.{t} S.X₁ F n) :
    extComparison.{t, t'} φ β f.τ₃ (n + 1) (hS.extClass.comp x (add_comm 1 n)) =
      hS'.extClass.comp (extComparison.{t, t'} φ β f.τ₁ n x) (add_comm 1 n) := by
  classical
  let W := (whiskeringLeft C' C AddCommGrpCat.{w}).obj φ
  have hmap : hS.extClass.mapExactFunctor W = (hS.map_of_exact W).extClass :=
    Ext.mapExactFunctor_extClass W hS
  have hsq : (Ext.mk₀ f.τ₃).comp (hS.map_of_exact W).extClass (zero_add 1) =
      hS'.extClass.comp (Ext.mk₀ f.τ₁) (add_zero 1) :=
    (ShortComplex.ShortExact.extClass_naturality hS' (hS.map_of_exact W) f).symm
  rw [extComparison_apply, extComparison_apply, Ext.mapExactFunctor_comp, hmap]
  calc
    (Ext.mk₀ f.τ₃).comp (((hS.map_of_exact W).extClass.comp (x.mapExactFunctor W)
        (add_comm 1 n)).comp (Ext.mk₀ β) (add_zero (n + 1))) (zero_add (n + 1))
      = ((Ext.mk₀ f.τ₃).comp (hS.map_of_exact W).extClass (zero_add 1)).comp
          ((x.mapExactFunctor W).comp (Ext.mk₀ β) (add_zero n)) (add_comm 1 n) := by
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_first_deg_zero]
    _ = (hS'.extClass.comp (Ext.mk₀ f.τ₁) (add_zero 1)).comp
          ((x.mapExactFunctor W).comp (Ext.mk₀ β) (add_zero n)) (add_comm 1 n) := by
        rw [hsq]
    _ = hS'.extClass.comp ((Ext.mk₀ f.τ₁).comp
          ((x.mapExactFunctor W).comp (Ext.mk₀ β) (add_zero n)) (zero_add n)) (add_comm 1 n) := by
        rw [Ext.comp_assoc_of_second_deg_zero]

/-- **Five-lemma step for `IsExtComparisonBijective` (right term).** For a morphism
`f : S' ⟶ S.map (whiskeringLeft φ)` between short exact sequences of sources, if `(φ, β)` is
bijective along `f.τ₁` and `f.τ₂`, then it is bijective along `f.τ₃`. -/
theorem isExtComparisonBijective_X₃_of_shortExact (φ : C' ⥤ C) (β : φ ⋙ F ⟶ F')
    {S : ShortComplex (C ⥤ AddCommGrpCat.{w})} {S' : ShortComplex (C' ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (hS' : S'.ShortExact)
    (f : S' ⟶ S.map ((whiskeringLeft C' C AddCommGrpCat.{w}).obj φ))
    (h₁ : IsExtComparisonBijective.{t, t'} φ β f.τ₁)
    (h₂ : IsExtComparisonBijective.{t, t'} φ β f.τ₂) :
    IsExtComparisonBijective.{t, t'} φ β f.τ₃ := by
  have := hS.epi_g; have := hS'.epi_g
  have hcg (n : ℕ) : ((Ext.mk₀ S'.g).precomp F' (zero_add n)).comp
      (extComparison.{t, t'} φ β f.τ₃ n) =
      (extComparison.{t, t'} φ β f.τ₂ n).comp ((Ext.mk₀ S.g).precomp F (zero_add n)) :=
    AddMonoidHom.ext fun x ↦ mk₀_comp_extComparison φ β f.comm₂₃.symm x
  have hcf (n : ℕ) : ((Ext.mk₀ S'.f).precomp F' (zero_add n)).comp
      (extComparison.{t, t'} φ β f.τ₂ n) =
      (extComparison.{t, t'} φ β f.τ₁ n).comp ((Ext.mk₀ S.f).precomp F (zero_add n)) :=
    AddMonoidHom.ext fun x ↦ mk₀_comp_extComparison φ β f.comm₁₂.symm x
  have hcd (n : ℕ) : (hS'.extClass.precomp F' (add_comm 1 n)).comp
      (extComparison.{t, t'} φ β f.τ₁ n) =
      (extComparison.{t, t'} φ β f.τ₃ (n + 1)).comp (hS.extClass.precomp F (add_comm 1 n)) :=
    AddMonoidHom.ext fun x ↦ (extComparison_comp_extClass_left φ β hS hS' f x).symm
  rw [isExtComparisonBijective_iff]
  intro n
  cases n with
  | zero =>
    exact AddMonoidHom.bijective_of_bijective_of_injective_of_left_exact
      (hc₁ := hcg 0) (hc₂ := hcf 0)
      (hf₁ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₂' hS F 0))
      (hg₁ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₂' hS' F' 0))
      (hi₂ := h₂.bijective 0) (hi₃ := (h₁.bijective 0).injective)
      (hf₀ := Ext.precomp_mk₀_injective_of_epi F S.g)
      (hg₀ := Ext.precomp_mk₀_injective_of_epi F' S'.g)
  | succ n =>
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (hc₁ := hcf n) (hc₂ := hcd n) (hc₃ := hcg (n + 1)) (hc₄ := hcf (n + 1))
      (hf₁ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₁' hS F n (n + 1) (add_comm 1 n)))
      (hf₂ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₃' hS F n (n + 1) (add_comm 1 n)))
      (hf₃ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₂' hS F (n + 1)))
      (hg₁ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₁' hS' F' n (n + 1) (add_comm 1 n)))
      (hg₂ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₃' hS' F' n (n + 1) (add_comm 1 n)))
      (hg₃ := (ShortComplex.ab_exact_iff_function_exact _).mp
        (Ext.contravariant_sequence_exact₂' hS' F' (n + 1)))
      (hi₁ := (h₂.bijective n).surjective) (hi₂ := h₁.bijective n)
      (hi₄ := h₂.bijective (n + 1)) (hi₅ := (h₁.bijective (n + 1)).injective)

end ShortExact

end CategoryTheory.Functor

namespace CategoryTheory.TimesBNat

section LineDescent

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']

/-- Functorial map `ind (incl ⋙ M') ⟶ φ.prod (𝟭 _) ⋙ ind (incl ⋙ M)` induced by a morphism
`α : M' ⟶ φ.prod (𝟭 _) ⋙ M` on `TimesBNat`. -/
noncomputable def indCompMap (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    (ind.{w} C').obj (incl C' ⋙ M') ⟶ φ.prod (𝟭 _) ⋙ (ind.{w} C).obj (incl C ⋙ M) :=
  ((indAdj.{w} C').homEquiv (incl C' ⋙ M') (φ.prod (𝟭 _) ⋙ (ind.{w} C).obj (incl C ⋙ M))).symm
    ((incl C').whiskerLeft α ≫ φ.whiskerLeft ((indAdj.{w} C).unit.app (incl C ⋙ M)))

/-- `φ.prod (𝟭 _)` sends `shiftHom c k` to `shiftHom (φ.obj c) k`. -/
@[simp]
theorem prod_map_shiftHom (φ : C' ⥤ C) (c : C') (k : ℕ) :
    (φ.prod (𝟭 (SingleObj (Multiplicative ℕ)))).map (shiftHom c k) = shiftHom (φ.obj c) k := by
  apply Prod.hom_ext
  · simp [shiftHom_fst]
  · simp [shiftHom_snd]

/-- Evaluating `indCompMap φ α` on a generator `Finsupp.single k x`. -/
@[simp]
theorem indCompMap_app_single (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) (p : TimesBNat C') (k : ℕ)
    (x : M'.obj (p.fst, SingleObj.star _)) :
    (indCompMap φ α).app p (Finsupp.single k x) =
      Finsupp.single k (α.app (p.fst, SingleObj.star _) x) := by
  have h := indHomEquiv_symm_apply_app_single
    (ψ := ((incl C').whiskerLeft α ≫ φ.whiskerLeft ((indAdj.{w} C).unit.app (incl C ⋙ M)) :
      incl C' ⋙ M' ⟶ incl C' ⋙ (φ.prod (𝟭 _) ⋙ (ind.{w} C).obj (incl C ⋙ M)))) p k x
  have h1 : (((incl C').whiskerLeft α ≫
        φ.whiskerLeft ((indAdj.{w} C).unit.app (incl C ⋙ M))).app p.fst) x =
      Finsupp.single 0 (α.app (p.fst, SingleObj.star _) x) :=
    indAdj_unit_app_app C (incl C ⋙ M) (φ.obj p.fst) (α.app (p.fst, SingleObj.star _) x)
  have h2 : ((φ.prod (𝟭 _)) ⋙ (ind.{w} C).obj (incl C ⋙ M)).map (shiftHom p.fst k)
        (Finsupp.single 0 (α.app (p.fst, SingleObj.star _) x)) =
      Finsupp.single k (α.app (p.fst, SingleObj.star _) x) := by
    rw [Functor.comp_map, prod_map_shiftHom]
    have hm := ind_obj_map_single C (incl C ⋙ M) (f := shiftHom (φ.obj p.fst) k) 0
      (α.app (p.fst, SingleObj.star _) x)
    rw [shiftHom_fst, shiftHom_snd, toAdd_ofAdd, Nat.zero_add] at hm
    have hid : M.map (Prod.mkHom (𝟙 (φ.obj p.fst)) (𝟙 (SingleObj.star (Multiplicative ℕ))))
        (α.app (p.fst, SingleObj.star _) x) = α.app (p.fst, SingleObj.star _) x := by
      have h1 : Prod.mkHom (𝟙 (φ.obj p.fst)) (𝟙 (SingleObj.star (Multiplicative ℕ))) =
          𝟙 (φ.obj p.fst, SingleObj.star (Multiplicative ℕ)) := rfl
      rw [h1, M.map_id]
      rfl
    exact hm.trans (congrArg (Finsupp.single k) hid)
  have h0 : (indCompMap φ α).app p (Finsupp.single k x) =
      ((φ.prod (𝟭 _)) ⋙ (ind.{w} C).obj (incl C ⋙ M)).map (shiftHom p.fst k)
        ((((incl C').whiskerLeft α ≫
          φ.whiskerLeft ((indAdj.{w} C).unit.app (incl C ⋙ M))).app p.fst) x) := by
    rw [indCompMap, indAdj_homEquiv]
    exact h
  exact h0.trans ((congrArg _ h1).trans h2)

/-- `indCompMap φ α` intertwines `indProj` on `C'` and `C`. -/
theorem indCompMap_comp_indProj (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (indProj (incl C ⋙ M)) =
      indProj (incl C' ⋙ M') ≫ (proj C').whiskerLeft ((incl C').whiskerLeft α) := by
  ext p : 2
  refine ind_hom_ext fun k x ↦ ?_
  have hL : ((indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (indProj (incl C ⋙ M))).app p)
      (Finsupp.single k x) = α.app (p.fst, SingleObj.star _) x :=
    (congrArg ((indProj (incl C ⋙ M)).app ((φ.prod (𝟭 _)).obj p))
      (indCompMap_app_single φ α p k x)).trans
      (indProj_app_single (incl C ⋙ M) ((φ.prod (𝟭 _)).obj p) k _)
  have hR : ((indProj (incl C' ⋙ M') ≫ (proj C').whiskerLeft ((incl C').whiskerLeft α)).app p)
      (Finsupp.single k x) = α.app (p.fst, SingleObj.star _) x :=
    congrArg (α.app (p.fst, SingleObj.star _)) (indProj_app_single (incl C' ⋙ M') p k x)
  exact hL.trans hR.symm

/-- `indCompMap φ α` yields a morphism of short complexes from `wangComplex M'` to the restriction
of `wangComplex M` along `φ.prod (𝟭 _)`. -/
noncomputable def wangComplexMap (φ : C' ⥤ C)
    {M : TimesBNat C ⥤ AddCommGrpCat.{w}} {M' : TimesBNat C' ⥤ AddCommGrpCat.{w}}
    (α : M' ⟶ φ.prod (𝟭 _) ⋙ M) :
    wangComplex M' ⟶
      (wangComplex M).map ((Functor.whiskeringLeft _ _ AddCommGrpCat.{w}).obj (φ.prod (𝟭 _))) :=
  ShortComplex.homMk (indCompMap φ α) (indCompMap φ α) α
    (by
      ext ⟨c, ⟨⟩⟩ : 2
      refine ind_hom_ext fun k x ↦ ?_
      let y : M.obj (φ.obj c, SingleObj.star _) := α.app (c, SingleObj.star _) x
      let y' : M.obj (φ.obj c, SingleObj.star _) :=
        α.app (c, SingleObj.star _) (M'.map (shiftHom c 1) x)
      have hnat : y' = M.map (shiftHom (φ.obj c) 1) y := by
        have h := ConcreteCategory.congr_hom (α.naturality (shiftHom c 1)) x
        rw [Functor.comp_map, prod_map_shiftHom] at h
        exact h
      have hL : ((indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (wangSub M)).app
            (c, SingleObj.star _)) (Finsupp.single k x) =
          Finsupp.single k (M.map (shiftHom (φ.obj c) 1) y) - Finsupp.single (k + 1) y :=
        (congrArg ((wangSub M).app ((φ.prod (𝟭 _)).obj (c, SingleObj.star _)))
          (indCompMap_app_single φ α (c, SingleObj.star _) k x)).trans
          (wangSub_app_single M ((φ.prod (𝟭 _)).obj (c, SingleObj.star _)) k y)
      have hR : ((wangSub M' ≫ indCompMap φ α).app (c, SingleObj.star _)) (Finsupp.single k x) =
          Finsupp.single k y' - Finsupp.single (k + 1) y :=
        (congrArg ((indCompMap φ α).app (c, SingleObj.star _))
          (wangSub_app_single M' (c, SingleObj.star _) k x)).trans <|
          (map_sub _ _ _).trans <|
            congrArg₂ (· - ·) (indCompMap_app_single φ α (c, SingleObj.star _) k _)
              (indCompMap_app_single φ α (c, SingleObj.star _) (k + 1) x)
      exact hL.trans ((congrArg (fun z ↦ Finsupp.single k z - Finsupp.single (k + 1) y)
        hnat.symm).trans hR.symm))
    (by
      ext ⟨c, ⟨⟩⟩ : 2
      refine ind_hom_ext fun k x ↦ ?_
      have hnat : α.app (c, SingleObj.star _) (M'.map (shiftHom c k) x) =
          M.map (shiftHom (φ.obj c) k) (α.app (c, SingleObj.star _) x) := by
        have h := ConcreteCategory.congr_hom (α.naturality (shiftHom c k)) x
        rw [Functor.comp_map, prod_map_shiftHom] at h
        exact h
      have hL : ((indCompMap φ α ≫ (φ.prod (𝟭 _)).whiskerLeft (wangPow M)).app
            (c, SingleObj.star _)) (Finsupp.single k x) =
          M.map (shiftHom (φ.obj c) k) (α.app (c, SingleObj.star _) x) :=
        (congrArg ((wangPow M).app ((φ.prod (𝟭 _)).obj (c, SingleObj.star _)))
          (indCompMap_app_single φ α (c, SingleObj.star _) k x)).trans
          (wangPow_app_single M ((φ.prod (𝟭 _)).obj (c, SingleObj.star _)) k _)
      have hR : ((wangPow M' ≫ α).app (c, SingleObj.star _)) (Finsupp.single k x) =
          α.app (c, SingleObj.star _) (M'.map (shiftHom c k) x) :=
        congrArg (α.app (c, SingleObj.star _)) (wangPow_app_single M' (c, SingleObj.star _) k x)
      exact hL.trans (hnat.symm.trans hR.symm))

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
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
    rw [Functor.isExtComparisonBijective_iff]
    intro n
    refine (Function.Bijective.of_comp_iff (g := Functor.extComparison.{t, s} (proj C)
        (𝟙 (proj C ⋙ F)) (indProj (incl C ⋙ M)) n) ?_ (hL.bijective n)).mp ?_
    have heq : ⇑(Functor.extComparison.{s, s'} (F := proj C ⋙ F) (F' := proj C' ⋙ F')
          (φ.prod (𝟭 _)) ((proj C').whiskerLeft β) (indCompMap φ α) n) ∘
        ⇑(Functor.extComparison.{t, s} (proj C) (𝟙 (proj C ⋙ F)) (indProj (incl C ⋙ M)) n) =
        ⇑(Functor.extComparison.{t, s'} (N := incl C ⋙ M) (proj C' ⋙ φ)
          ((proj C').whiskerLeft β ≫ 𝟙 (proj C' ⋙ F'))
          (indProj (incl C' ⋙ M') ≫ (proj C').whiskerLeft ((incl C').whiskerLeft α)) n) := by
      funext x
      refine (Functor.extComparison_extComparison (proj C) (φ.prod (𝟭 _)) (𝟙 _)
        ((proj C').whiskerLeft β) (indProj _) (indCompMap φ α) x).trans ?_
      rw [indCompMap_comp_indProj φ α]
      simp only [Functor.whiskerLeft_id', Category.comp_id]
      rfl
    rw [heq]
    exact hcomp.bijective n
  exact Functor.isExtComparisonBijective_X₃_of_shortExact (F := proj C ⋙ F) (F' := proj C' ⋙ F')
    (φ.prod (𝟭 _)) ((proj C').whiskerLeft β)
    (shortExact_wangComplex M) (shortExact_wangComplex M') (wangComplexMap φ α) hind hind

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
  rw [Functor.isExtComparisonBijective_iff]
  intro n
  refine (Function.Bijective.of_comp_iff' (((isLineFor_iff F' a').mp ha').bijective n) _).mp ?_
  have heq : ⇑(Functor.extComparison.{t', s'} (N := U' ⋙ AddCommGrpCat.free) (proj C')
        (𝟙 (proj C' ⋙ F')) (Functor.whiskerRight a' AddCommGrpCat.free) n) ∘
      ⇑(Functor.extComparison.{t, t'} (N := U ⋙ AddCommGrpCat.free) φ β
        (Functor.whiskerRight u AddCommGrpCat.free) n) =
      ⇑(Functor.extComparison.{t, s'} (N := U ⋙ AddCommGrpCat.free) (φ.prod (𝟭 _) ⋙ proj C)
        ((φ.prod (𝟭 _)).whiskerLeft (𝟙 (proj C ⋙ F)) ≫ (proj C').whiskerLeft β)
        (Functor.whiskerRight y AddCommGrpCat.free ≫
          (φ.prod (𝟭 _)).whiskerLeft (Functor.whiskerRight a AddCommGrpCat.free)) n) := by
    funext x
    refine (Functor.extComparison_extComparison (N := U ⋙ AddCommGrpCat.free) φ (proj C') β (𝟙 _)
      (Functor.whiskerRight u AddCommGrpCat.free)
      (Functor.whiskerRight a' AddCommGrpCat.free) x).trans ?_
    have hα : Functor.whiskerRight a' AddCommGrpCat.free ≫
          (proj C').whiskerLeft (Functor.whiskerRight u AddCommGrpCat.free) =
        Functor.whiskerRight y AddCommGrpCat.free ≫
          (φ.prod (𝟭 _)).whiskerLeft (Functor.whiskerRight a AddCommGrpCat.free) := by
      ext p : 2
      simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
        ← Functor.map_comp] using congrArg AddCommGrpCat.free.map (NatTrans.congr_app hsq p)
    rw [hα]
    simp only [Functor.whiskerLeft_id', Category.comp_id]
    rfl
  rw [heq]
  exact hcomp.bijective n

/-- **Iterated line descent for comparisons.** Given a tower of `n` compatible lines over `U` and
`U'`, bijectivity of `(φ, β)` at the top of the tower descends step by step to `U`. -/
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
      (_ : ∀ i, incl C ⋙ Y i = U i.succ) (_ : ∀ i, incl C' ⋙ Y' i = U' i.succ)
      (_ : ∀ i, Functor.IsExtComparisonBijective.{t, t'} (N := U i.succ ⋙ AddCommGrpCat.free) φ β
          (Functor.whiskerRight (u i.succ) AddCommGrpCat.free) →
        Functor.IsExtComparisonBijective.{t, t'} (N := (incl C ⋙ Y i) ⋙ AddCommGrpCat.free) φ β
          (Functor.whiskerRight ((incl C').whiskerLeft (y i)) AddCommGrpCat.free)),
      Functor.IsExtComparisonBijective.{t, t'} (N := U (Fin.last n) ⋙ AddCommGrpCat.free) φ β
        (Functor.whiskerRight (u (Fin.last n)) AddCommGrpCat.free) →
      Functor.IsExtComparisonBijective.{t, t'} (N := U 0 ⋙ AddCommGrpCat.free) φ β
        (Functor.whiskerRight (u 0) AddCommGrpCat.free)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htop => htop
  | n + 1, U, U', u, Y, Y', y, a, a', hsq, ha, ha', hY, hY', htrans, htop => by
    have hstep : Functor.IsExtComparisonBijective.{t, t'} (N := U 1 ⋙ AddCommGrpCat.free) φ β
        (Functor.whiskerRight (u (1 : Fin (n + 2))) AddCommGrpCat.free) :=
      isExtComparisonBijective_of_lineTower φ β
        (fun i ↦ U i.succ) (fun i ↦ U' i.succ) (fun i ↦ u i.succ)
        (fun i ↦ Y i.succ) (fun i ↦ Y' i.succ) (fun i ↦ y i.succ)
        (fun i ↦ a i.succ) (fun i ↦ a' i.succ)
        (fun i ↦ hsq i.succ) (fun i ↦ ha i.succ) (fun i ↦ ha' i.succ)
        (fun i ↦ hY i.succ) (fun i ↦ hY' i.succ) (fun i ↦ htrans i.succ) htop
    exact isExtComparisonBijective_of_isLineFor.{t, t', s, s'} φ β (u 0) (y 0) (hsq 0)
      (ha 0) (ha' 0) (htrans 0 hstep)

end LineDescent

end CategoryTheory.TimesBNat
