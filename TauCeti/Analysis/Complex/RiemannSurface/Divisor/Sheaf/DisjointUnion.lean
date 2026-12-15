/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sheaf
import Mathlib.LinearAlgebra.Pi
import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic.Sum
import TauCeti.Geometry.Manifold.ContMDiff.Sum

/-!
# Divisor sheaves on a disjoint union

For a divisor on `X ⊕ Y`, a section of the restricted divisor on `Y` extends by zero on `X`.
Extension and restriction split the divisor presheaf along the right inclusion and commute
with enlarging the divisor bound.
-/

public noncomputable section

open CategoryTheory Filter Opposite TopologicalSpace Topology
open TauCeti.AlgebraicGeometry
open scoped Manifold

namespace TauCeti.RiemannSurface

universe u

section

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def inrOnOpen (U : Opens (X ⊕ Y)) :
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U) → U :=
  fun y ↦ ⟨.inr y.val, y.property⟩

private theorem inrOnOpen_injective (U : Opens (X ⊕ Y)) : Function.Injective (inrOnOpen U) :=
  fun _ _ h ↦ Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))

private theorem extend_inrOnOpen_inl (U : Opens (X ⊕ Y))
    (f : ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U) → ℂ)
    (x : X) (hx : Sum.inl x ∈ U) :
    Function.extend (inrOnOpen U) f 0 ⟨.inl x, hx⟩ = 0 :=
  Function.extend_apply' f (0 : U → ℂ) ⟨.inl x, hx⟩ fun ⟨_, h⟩ ↦
    Sum.inr_ne_inl (congrArg Subtype.val h)

end

variable {X Y : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

variable (D : WeilDivisor (X ⊕ Y))

/-- The divisor condition at a point of the right summand is the divisor condition for
the restricted function and the pulled-back divisor. -/
@[simp] theorem isDivisorSectionAt_inr_iff (f : X ⊕ Y → ℂ) (y : Y) :
    IsDivisorSectionAt D f (.inr y) ↔
      IsDivisorSectionAt (WeilDivisor.pullback Sum.inr_injective D) (f ∘ Sum.inr) y := by
  have hd : WeilDivisor.pullback Sum.inr_injective D y = D (.inr y) := by
    rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_pullback, WeilDivisor.coeff_eq_apply]
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨meromorphicAt_sum_inr_iff.mp a, by rwa [hd, ← meromorphicOrderAt_sum_inr],
      fun h ↦ contMDiffAt_sum_inr_iff.mp (c (hd ▸ h)), fun h ↦ d (hd ▸ h)⟩
  · rintro ⟨a, b, c, d⟩
    exact ⟨meromorphicAt_sum_inr_iff.mpr a, by rwa [← hd, meromorphicOrderAt_sum_inr],
      fun h ↦ contMDiffAt_sum_inr_iff.mpr (c (hd ▸ h)), fun h ↦ d (hd ▸ h)⟩

/-! ### Extension by zero and restriction of sections -/

private def extendInr (U : Opens (X ⊕ Y)) :
    divisorSections (WeilDivisor.pullback Sum.inr_injective D)
        ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U) →ₗ[ℂ]
      divisorSections D U :=
  (Function.ExtendByZero.linearMap ℂ ℂ (inrOnOpen U)).restrict fun f hf ↦ by
    let g := Sum.elim (0 : X → ℂ) (Subtype.val.extend f 0)
    have he : Function.ExtendByZero.linearMap ℂ ℂ (inrOnOpen U) f = g ∘ Subtype.val := by
      funext ⟨z, hz⟩
      cases z with
      | inl x => exact extend_inrOnOpen_inl U f x hz
      | inr y =>
        exact ((inrOnOpen_injective U).extend_apply f 0 ⟨y, hz⟩).trans
          (Subtype.val_injective.extend_apply f 0 ⟨y, hz⟩).symm
    rw [he]
    apply comp_val_mem_divisorSections
    rintro (x | y) h
    · refine (IsDivisorSectionAt.zero D (.inl x)).congr ?_
      rw [EventuallyEq, nhds_inl, eventually_map]
      exact .of_forall fun _ ↦ rfl
    · rw [isDivisorSectionAt_inr_iff]
      exact isDivisorSectionAt_extend hf ⟨y, h⟩

private def restrictInr (U : Opens (X ⊕ Y)) :
    divisorSections D U →ₗ[ℂ]
      divisorSections (WeilDivisor.pullback Sum.inr_injective D)
        ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U) :=
  (LinearMap.funLeft ℂ ℂ (inrOnOpen U)).restrict fun f hf ↦ by
    refine mem_divisorSections_iff.mpr fun y ↦ ?_
    refine ⟨Subtype.val.extend f 0 ∘ Sum.inr,
      (isDivisorSectionAt_inr_iff D _ y.val).mp
        (isDivisorSectionAt_extend hf ⟨.inr y.val, y.property⟩), ?_⟩
    exact .of_forall fun z ↦ (Subtype.val_injective.extend_apply f 0
      (⟨.inr z.val, z.property⟩ : U)).symm

-- Transport the two linear maps through the divisor sheaf's section equivalences.
private def extendApp (U : Opens (X ⊕ Y)) :
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
        (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)) ⟶
      (divisorSheaf D).obj.obj (op U) :=
  ModuleCat.ofHom ((LinearEquiv.arrowCongr (divisorSheafSectionsEquiv _ _)
    (divisorSheafSectionsEquiv D U)).symm (extendInr D U))

private def restrictApp (U : Opens (X ⊕ Y)) :
    (divisorSheaf D).obj.obj (op U) ⟶
      (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
        (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)) :=
  ModuleCat.ofHom ((LinearEquiv.arrowCongr (divisorSheafSectionsEquiv D U)
    (divisorSheafSectionsEquiv _ _)).symm (restrictInr D U))

private theorem extendApp_inl (U : Opens (X ⊕ Y))
    (f : (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
      (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)))
    (x : X) (hx : Sum.inl x ∈ U) :
    (divisorSheafSectionsEquiv D U (extendApp D U f)).val ⟨.inl x, hx⟩ = 0 := by
  rw [extendApp, ModuleCat.ofHom_apply, LinearEquiv.arrowCongr_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact extend_inrOnOpen_inl U _ x hx

private theorem extendApp_inr (U : Opens (X ⊕ Y))
    (f : (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
      (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)))
    (y : Y) (hy : Sum.inr y ∈ U) :
    (divisorSheafSectionsEquiv D U (extendApp D U f)).val ⟨.inr y, hy⟩ =
      (divisorSheafSectionsEquiv _ _ f).val ⟨y, hy⟩ := by
  rw [extendApp, ModuleCat.ofHom_apply, LinearEquiv.arrowCongr_symm_apply,
    LinearEquiv.apply_symm_apply]
  exact (inrOnOpen_injective U).extend_apply _ (0 : U → ℂ) ⟨y, hy⟩

private theorem restrictApp_inr (U : Opens (X ⊕ Y))
    (f : (divisorSheaf D).obj.obj (op U)) (y : Y) (hy : Sum.inr y ∈ U) :
    (divisorSheafSectionsEquiv _ _ (restrictApp D U f)).val ⟨y, hy⟩ =
      (divisorSheafSectionsEquiv D U f).val ⟨.inr y, hy⟩ := by
  rw [restrictApp, ModuleCat.ofHom_apply, LinearEquiv.arrowCongr_symm_apply]
  exact congrArg (fun g : divisorSections (WeilDivisor.pullback Sum.inr_injective D)
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U) ↦ g.val ⟨y, hy⟩)
    ((divisorSheafSectionsEquiv _ _).apply_symm_apply
      (restrictInr D U (divisorSheafSectionsEquiv D U f)))

private theorem extendApp_naturality {U V : (Opens (X ⊕ Y))ᵒᵖ} (h : U ⟶ V) :
    (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.map
      ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop).op ≫
        extendApp D V.unop =
      extendApp D U.unop ≫ (divisorSheaf D).obj.map h := by
  apply ConcreteCategory.hom_ext
  intro f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  apply (divisorSheafSectionsEquiv D V.unop).injective
  apply Subtype.ext
  funext ⟨z, hz⟩
  refine Eq.trans ?_ (congrFun (divisorSheafSectionsEquiv_map D h.unop
    (extendApp D U.unop f)) ⟨z, hz⟩).symm
  let g := (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.map
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop).op f
  cases z with
  | inl x =>
    exact (extendApp_inl D _ g x hz).trans (extendApp_inl D _ f x (h.unop.le hz)).symm
  | inr y =>
    refine (extendApp_inr D _ g y hz).trans ?_
    exact (congrFun (divisorSheafSectionsEquiv_map _
      ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop) f)
      ⟨y, hz⟩).trans
        (extendApp_inr D _ f y (h.unop.le hz)).symm

private theorem restrictApp_naturality {U V : (Opens (X ⊕ Y))ᵒᵖ} (h : U ⟶ V) :
    (divisorSheaf D).obj.map h ≫ restrictApp D V.unop =
      restrictApp D U.unop ≫ (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.map
        ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop).op := by
  apply ConcreteCategory.hom_ext
  intro f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  apply (divisorSheafSectionsEquiv (WeilDivisor.pullback Sum.inr_injective D)
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj V.unop)).injective
  apply Subtype.ext
  funext ⟨y, hy⟩
  refine (restrictApp_inr D V.unop ((divisorSheaf D).obj.map h f) y hy).trans ?_
  refine Eq.trans ?_ (congrFun (divisorSheafSectionsEquiv_map _
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map h.unop)
      (restrictApp D U.unop f)) ⟨y, hy⟩).symm
  exact (congrFun (divisorSheafSectionsEquiv_map D h.unop f) ⟨.inr y, hy⟩).trans
    (restrictApp_inr D U.unop f y (h.unop.le hy)).symm

/-- The pushforward of the divisor presheaf on `Y` is a retract of the divisor presheaf
on `X ⊕ Y`, by extension by zero and restriction. -/
def divisorSheafInrRetract :
    Retract ((TopCat.Presheaf.pushforward (ModuleCat.{u} ℂ)
      (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj
        (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj) (divisorSheaf D).obj where
  i.app U := extendApp D U.unop
  i.naturality _ _ h := extendApp_naturality D h
  r.app U := restrictApp D U.unop
  r.naturality _ _ h := restrictApp_naturality D h
  retract := by
    apply NatTrans.ext
    funext U
    -- The categorical rewrites unfold the cofan point to the topological sum.
    erw [NatTrans.comp_app, NatTrans.id_app]
    apply ConcreteCategory.hom_ext
    intro f
    rw [ModuleCat.comp_apply, ModuleCat.id_apply]
    apply (divisorSheafSectionsEquiv (WeilDivisor.pullback Sum.inr_injective D)
      ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U.unop)).injective
    apply Subtype.ext
    funext ⟨y, hy⟩
    exact (restrictApp_inr D U.unop (extendApp D U.unop f) y hy).trans (extendApp_inr D _ f y hy)

-- Simplify these evaluations before `TopCat.Presheaf.pushforward_obj_obj`
-- rewrites the implicit domain or codomain of the map on sections.
/-- Extension by zero vanishes on the left summand. -/
@[simp↓]
theorem divisorSheafInrRetract_i_app_inl (U : Opens (X ⊕ Y))
    (f : (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
      (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)))
    (x : X) (hx : Sum.inl x ∈ U) :
    (divisorSheafSectionsEquiv D U ((divisorSheafInrRetract D).i.app (op U) f)).val
      ⟨.inl x, hx⟩ = 0 :=
  extendApp_inl D U f x hx

/-- Extension by zero preserves values on the right summand. -/
@[simp↓]
theorem divisorSheafInrRetract_i_app_inr (U : Opens (X ⊕ Y))
    (f : (divisorSheaf (WeilDivisor.pullback Sum.inr_injective D)).obj.obj
      (op ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)))
    (y : Y) (hy : Sum.inr y ∈ U) :
    (divisorSheafSectionsEquiv D U ((divisorSheafInrRetract D).i.app (op U) f)).val
      ⟨.inr y, hy⟩ = (divisorSheafSectionsEquiv _ _ f).val ⟨y, hy⟩ :=
  extendApp_inr D U f y hy

/-- Restriction to the right summand evaluates the section at its image under `Sum.inr`. -/
@[simp↓]
theorem divisorSheafInrRetract_r_app (U : Opens (X ⊕ Y))
    (f : (divisorSheaf D).obj.obj (op U)) (y : Y) (hy : Sum.inr y ∈ U) :
    (divisorSheafSectionsEquiv (WeilDivisor.pullback Sum.inr_injective D)
      ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U)
        ((divisorSheafInrRetract D).r.app (op U) f)).val ⟨y, hy⟩ =
      (divisorSheafSectionsEquiv D U f).val ⟨.inr y, hy⟩ :=
  restrictApp_inr D U f y hy

variable {D} {E : WeilDivisor (X ⊕ Y)}

/-- Extending by zero commutes with enlarging the divisor bound. -/
@[reassoc]
theorem divisorSheafInrRetract_i_naturality (h : D ≤ E) :
    (divisorSheafInrRetract D).i ≫ (divisorSheafMapOfLE h).hom =
      (TopCat.Presheaf.pushforward (ModuleCat.{u} ℂ)
        (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map
          (divisorSheafMapOfLE (WeilDivisor.pullback_mono Sum.inr_injective h)).hom ≫
        (divisorSheafInrRetract E).i := by
  classical
  apply NatTrans.ext
  funext (U : (Opens (X ⊕ Y))ᵒᵖ)
  erw [← op_unop U, NatTrans.comp_app, NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app']
  simp only [unop_op]
  apply ConcreteCategory.hom_ext
  intro f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  apply (divisorSheafSectionsEquiv E U.unop).injective
  apply Subtype.ext
  funext ⟨z, hz⟩
  have h' := WeilDivisor.pullback_mono Sum.inr_injective h
  let V := (Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U.unop
  let g := (divisorSheafMapOfLE h').hom.app (op V) f
  refine (congrFun (divisorSheafMapOfLE_app h U.unop
    ((divisorSheafInrRetract D).i.app (op U.unop) f)) ⟨z, hz⟩).trans ?_
  cases z with
  | inl x =>
    refine Eq.trans ?_ (divisorSheafInrRetract_i_app_inl E U.unop g x hz).symm
    rw [Set.indicator_apply, divisorSheafInrRetract_i_app_inl D U.unop f x hz, ite_self]
  | inr y =>
    refine Eq.trans ?_ (divisorSheafInrRetract_i_app_inr E U.unop g y hz).symm
    refine Eq.trans ?_ (congrFun (divisorSheafMapOfLE_app h' V f) ⟨y, hz⟩).symm
    erw [Set.indicator_apply, Set.indicator_apply, divisorSheafInrRetract_i_app_inr D U.unop f y hz]
    simp only [V, Set.mem_ofPred_eq, ← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_pullback]

/-- Restriction to the right summand commutes with enlarging the divisor bound. -/
@[reassoc]
theorem divisorSheafInrRetract_r_naturality (h : D ≤ E) :
    (divisorSheafMapOfLE h).hom ≫ (divisorSheafInrRetract E).r =
      (divisorSheafInrRetract D).r ≫
        (TopCat.Presheaf.pushforward (ModuleCat.{u} ℂ)
          (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).map
          (divisorSheafMapOfLE (WeilDivisor.pullback_mono Sum.inr_injective h)).hom := by
  classical
  apply NatTrans.ext
  funext (U : (Opens (X ⊕ Y))ᵒᵖ)
  erw [← op_unop U, NatTrans.comp_app, NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app']
  simp only [unop_op]
  apply ConcreteCategory.hom_ext
  intro f
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  apply (divisorSheafSectionsEquiv (WeilDivisor.pullback Sum.inr_injective E)
    ((Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U.unop)).injective
  apply Subtype.ext
  funext ⟨y, hy⟩
  have h' := WeilDivisor.pullback_mono Sum.inr_injective h
  let V := (Opens.map (TopCat.binaryCofan (TopCat.of X) (TopCat.of Y)).inr).obj U.unop
  refine (divisorSheafInrRetract_r_app E U.unop ((divisorSheafMapOfLE h).hom.app _ f) y hy).trans ?_
  refine (congrFun (divisorSheafMapOfLE_app h U.unop f) ⟨.inr y, hy⟩).trans ?_
  refine Eq.trans ?_ (congrFun (divisorSheafMapOfLE_app h' V
    ((divisorSheafInrRetract D).r.app _ f)) ⟨y, hy⟩).symm
  erw [Set.indicator_apply, Set.indicator_apply, divisorSheafInrRetract_r_app D U.unop f y hy]
  simp only [Set.mem_ofPred_eq, ← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_pullback]

end TauCeti.RiemannSurface
