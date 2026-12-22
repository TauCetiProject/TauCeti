/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.FilteredColimits
import TauCeti.Algebra.Category.ModuleCat.FiniteGeneration
import TauCeti.Algebra.Category.ModuleCat.FinitePresentation.Presentable
import TauCeti.CategoryTheory.Filtered.Under
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Presentable.IsCardinalFiltered

/-!
# Descent of module morphisms over filtered ring colimits

A map between modules extended to the colimit descends to a stage if its source
was finitely presented over the starting ring. If two maps at the same stage
agree after extension to the colimit, their extensions agree at a later stage
provided their source is finitely generated over the starting ring.
Together these results descend maps between base-changed modules and enforce their equations at
a later stage, for example for overlap maps in Noetherian approximation.

Factorization uses `IsCardinalPresentable.exists_hom_of_isColimit` over the
essentially small index category `Under i`. Agreement at a later stage uses
`IsColimit.exists_comp_map_eq_zero_of_finite` on the difference of the two maps.
-/

public section

universe u v w

open CategoryTheory Limits ModuleCat Cardinal
open scoped ChangeOfRings

namespace CategoryTheory.Limits.IsColimit

variable {J : Type v} [Category.{w} J] [IsFiltered J] [UnivLE.{v, u}] [UnivLE.{w, u}]
  {D : J ⥤ CommRingCat.{u}} {c : Cocone D} {i : J}

/-- A morphism over the colimit ring factors through the scalar extension of a stage
morphism if the source module is finitely presented over the starting ring. -/
theorem exists_extendScalars_map_factorization (hc : IsColimit c) (M N : ModuleCat.{u} (D.obj i))
    [Module.FinitePresentation (D.obj i) M]
    (f : (extendScalars (c.ι.app i).hom).obj M ⟶ (extendScalars (c.ι.app i).hom).obj N) :
    ∃ (j : J) (a : i ⟶ j),
      let F := extendScalars (D.map a).hom
      let G := extendScalars (c.ι.app j).hom
      let e := extendScalarsComp' (D.map a).hom (c.ι.app j).hom (c.ι.app i).hom
        (congrArg CommRingCat.Hom.hom (c.w a).symm)
      ∃ g : F.obj M ⟶ F.obj N, f ≫ e.hom.app N = e.hom.app M ≫ G.map g := by
  let : IsFinitelyPresentable.{u} M :=
    (isFinitelyPresentable_iff_finitePresentation M).2 inferInstance
  let : IsCardinalFiltered (Under i) ℵ₀ := (isCardinalFiltered_aleph0_iff.{u} (Under i)).2
    inferInstance
  let f' : M ⟶ (c.scalarExtensionCocone N).pt :=
    (extendRestrictScalarsAdj (c.ι.app i).hom).homEquiv M _ f
  obtain ⟨j, g', hg'⟩ :=
    IsCardinalPresentable.exists_hom_of_isColimit ℵ₀ (hc.scalarExtensionCocone N) f'
  let a := (D.map j.hom).hom
  let r : D.obj j.right →+* c.pt := (c.ι.app j.right).hom
  let s : D.obj i →+* c.pt := (c.ι.app i).hom
  let h : s = r.comp a := congrArg CommRingCat.Hom.hom (c.w j.hom).symm
  let E := (extendRestrictScalarsAdj a).homEquiv M ((extendScalars a).obj N)
  let g := E.symm g'
  let e := extendScalarsComp' a r s h
  have hstage : g' = (extendRestrictScalarsAdj a).unit.app M ≫ (restrictScalars a).map g :=
    (E.apply_symm_apply g').symm.trans (Adjunction.homEquiv_unit _ _ _ _)
  have hleft : f' ≫ (restrictScalars s).map (e.hom.app N) =
      g' ≫ (restrictScalars a).map ((extendRestrictScalarsAdj r).unit.app
        ((extendScalars a).obj N)) ≫
        (restrictScalarsComp'App a r s h _).inv := by
    rw [← hg', Category.assoc]
    exact congrArg (g' ≫ ·) (c.scalarExtensionCocone_ι_app_comp N j)
  have hnat :
      ((extendRestrictScalarsAdj a).unit.app M ≫ (restrictScalars a).map g) ≫
        (restrictScalars a).map ((extendRestrictScalarsAdj r).unit.app ((extendScalars a).obj N)) ≫
          (restrictScalarsComp'App a r s h _).inv =
        ((extendRestrictScalarsAdj a).unit.app M ≫
          (restrictScalars a).map ((extendRestrictScalarsAdj r).unit.app
            ((extendScalars a).obj M)) ≫ (restrictScalarsComp'App a r s h _).inv) ≫
          (restrictScalars s).map ((extendScalars r).map g) := by
    simp only [Category.assoc, ← restrictScalarsComp'App_inv_naturality,
      ← Functor.map_comp_assoc, Adjunction.unit_naturality]
  refine ⟨j.right, j.hom, g, ?_⟩
  apply ((extendRestrictScalarsAdj s).homEquiv M _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    homEquiv_extendScalarsComp' a r s h, hleft, hstage]
  exact hnat

/-- Two maps from a finitely generated module that agree after extending scalars to the
colimit already agree after extending scalars to a later stage. -/
theorem exists_extendScalars_map_eq (hc : IsColimit c)
    {M N : ModuleCat.{u} (D.obj i)} [Module.Finite (D.obj i) M] {f g : M ⟶ N}
    (h : (extendScalars (c.ι.app i).hom).map f = (extendScalars (c.ι.app i).hom).map g) :
    ∃ (j : J) (a : i ⟶ j), (extendScalars (D.map a).hom).map f =
      (extendScalars (D.map a).hom).map g := by
  let b : Under i := Under.mk (𝟙 i)
  let T := D.scalarExtensionDiagram i N
  let C := c.scalarExtensionCocone N
  let s : D.obj i →+* c.pt := (c.ι.app i).hom
  let unit : N ⟶ T.obj b := (extendRestrictScalarsAdj (D.map b.hom).hom).unit.app N
  have hunit (x : N) : unit x = (1 : D.obj b.right) ⊗ₜ[D.obj i, (D.map b.hom).hom] x :=
    extendRestrictScalarsAdj_unit_app_apply (D.map b.hom).hom N x
  have hleg_apply (x : N) :
      (C.ι.app b) (unit x) =
        (1 : c.pt) ⊗ₜ[D.obj i, s] x := by
    rw [hunit]
    simpa only [map_one, s] using c.scalarExtensionCocone_ι_app_tmul N b (1 : D.obj b.right) x
  have hleg : (f ≫ unit) ≫ C.ι.app b = (g ≫ unit) ≫ C.ι.app b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun p ↦ p ((1 : c.pt) ⊗ₜ[D.obj i, (c.ι.app i).hom] x)) h
    simp only [ExtendScalars.map_tmul] at hx
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    simp only [hleg_apply]
    exact hx
  let H := forget (ModuleCat.{u} (D.obj i))
  let : PreservesColimitsOfShape (Under i) H :=
    preservesColimitsOfShape_under_of_univLE.{u} i H
  obtain ⟨j, a, ha⟩ := (hc.scalarExtensionCocone N).exists_comp_map_eq_zero_of_finite
    (f := f ≫ unit - g ≫ unit) (by rw [Preadditive.sub_comp, hleg, sub_self])
  rw [Preadditive.sub_comp, sub_eq_zero] at ha
  refine ⟨j.right, j.hom, ?_⟩
  apply ((extendRestrictScalarsAdj (D.map j.hom).hom).homEquiv M _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := ConcreteCategory.congr_hom ha x
  simp only [ConcreteCategory.comp_apply, hunit] at hx
  simp only [Functor.scalarExtensionDiagram_map_tmul, map_one] at hx
  have happ (p : M ⟶ N) :
      (extendRestrictScalarsAdj (D.map j.hom).hom).homEquiv M _
        ((extendScalars (D.map j.hom).hom).map p) x =
          (1 : D.obj j.right) ⊗ₜ[D.obj i, (D.map j.hom).hom] (p x) :=
    (extendRestrictScalarsAdj_homEquiv_apply _ x).trans
      (ExtendScalars.map_tmul (D.map j.hom).hom p 1 x)
  exact (happ f).trans (hx.trans (happ g).symm)

end CategoryTheory.Limits.IsColimit
