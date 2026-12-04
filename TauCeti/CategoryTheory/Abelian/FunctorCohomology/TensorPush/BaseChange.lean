/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.TensorPush
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Base change compatibility and faithfully flat descent for `tensorPush`

For `Φ : C ⥤ ModuleCat S` over a commutative ring `S`, a commutative `S`-algebra `V`, and a
`V`-module `M` with compatible `S`-action, `Φ.scalarExtension V` has underlying abelian-group
functor isomorphic to `tensorCoeff Φ V` (`CategoryTheory.Functor.scalarExtensionForgetIso`), and
`M ⊗[V] Φ.scalarExtension V` is isomorphic to `tensorCoeff Φ M`
(`CategoryTheory.Functor.cancelBaseChangeCoeff`). Under these identifications, `extBaseChange` on
`m ⊗ₜ[V] x` agrees with `tensorPush` along `v ↦ v • m`
(`CategoryTheory.Functor.extBaseChange_tmul_comp_cancelBaseChangeCoeff`), yielding:

* `CategoryTheory.Functor.tmul_eq_zero_of_tensorPush_eq_zero` and
  `CategoryTheory.Functor.one_tmul_eq_zero_of_tensorPush_algebraMap`: injectivity of
  `extBaseChange` transfers vanishing of `tensorPush` to `m ⊗ₜ[V] x = 0` (resp. `1 ⊗ₜ[V] x = 0`).
* `CategoryTheory.Functor.tensorPush_algebraMap_injective` and
  `CategoryTheory.Functor.HasFlatBaseChange.tensorPush_algebraMap_injective`: faithfully flat
  descent for `tensorPush` along `V →ₐ[S] A`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/Descent/AlmostDescent.lean` (declarations
  `New.Variety.one_tmul_eq_zero_of_tensorPush`, `New.Variety.faithfullyFlat_descent`).
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Sections 2.6 and 3.4.
-/

public section

open CategoryTheory Abelian MonoidalCategory TensorProduct TauCeti.Abelian
open scoped ChangeOfRings

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {S : Type w} [CommRing S]

/-- Natural isomorphism identifying the underlying abelian-group functor of `Φ.scalarExtension V`
with `tensorCoeff Φ V`, sending `v ⊗ₜ[S, algebraMap S V] y` to `v ⊗ₜ[S] y`. -/
noncomputable def scalarExtensionForgetIso (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V]
    [Algebra S V] :
    Φ.scalarExtension V ⋙ forget₂ (ModuleCat.{w} V) AddCommGrpCat.{w} ≅ tensorCoeff Φ V :=
  NatIso.ofComponents
    (fun c ↦ (forget₂ (ModuleCat.{w} V) AddCommGrpCat.{w}).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (S := V) (Φ.obj c)))
    fun {_ _} u ↦ by
      ext x
      exact ConcreteCategory.congr_hom
        (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := V) (Φ.map u)) x

/-- Evaluation of `scalarExtensionForgetIso` on a pure tensor. -/
@[simp]
theorem scalarExtensionForgetIso_hom_app_tmul (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V]
    [Algebra S V] (c : C) (v : V) (y : Φ.obj c) :
    (scalarExtensionForgetIso Φ V).hom.app c (v ⊗ₜ[S, algebraMap S V] y) = v ⊗ₜ[S] y :=
  ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := V) (Φ.obj c) v y

/-- Natural isomorphism cancelling the intermediate base change `V`:
`M ⊗[V] (Φ.scalarExtension V) ≅ M ⊗[S] Φ` as abelian-group functors, sending
`m ⊗ₜ[V] (v ⊗ₜ[S, algebraMap S V] y)` to `(v • m) ⊗ₜ[S] y`. -/
noncomputable def cancelBaseChangeCoeff (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V]
    [Algebra S V] (M : Type w) [AddCommGroup M] [Module V M] [Module S M] [IsScalarTower S V M] :
    (Φ.scalarExtension V ⋙ tensorLeft (ModuleCat.of V M)) ⋙
        forget₂ (ModuleCat.{w} V) AddCommGrpCat.{w} ≅
      tensorCoeff Φ M :=
  NatIso.ofComponents
    (fun c ↦
      ((TensorProduct.congr (LinearEquiv.refl V M)
        (ModuleCat.extendScalarsAlgebraMapIso (S := V) (Φ.obj c)).toLinearEquiv).trans
        (AlgebraTensorModule.cancelBaseChange S V V M (Φ.obj c))).toAddEquiv.toAddCommGrpIso)
    fun {c d} u ↦ by
      let iso (x : C) := (ModuleCat.extendScalarsAlgebraMapIso (S := V) (Φ.obj x)).toLinearEquiv
      let e (x : C) := (TensorProduct.congr (LinearEquiv.refl V M) (iso x)).trans
        (AlgebraTensorModule.cancelBaseChange S V V M (Φ.obj x))
      have hlin : (e d).toLinearMap.comp (LinearMap.lTensor M ((Φ.scalarExtension V).map u).hom) =
          (AlgebraTensorModule.lTensor V M (Φ.map u).hom).comp (e c).toLinearMap := by
        refine TensorProduct.ext' fun m w ↦ ?_
        have hstep :
            ((AlgebraTensorModule.cancelBaseChange S V V M (Φ.obj d)).toLinearMap.comp
                (TensorProduct.mk V M _ m)).comp ((Φ.map u).hom.baseChange V) =
              (AlgebraTensorModule.lTensor V M (Φ.map u).hom).comp
                ((AlgebraTensorModule.cancelBaseChange S V V M (Φ.obj c)).toLinearMap.comp
                  (TensorProduct.mk V M _ m)) :=
          LinearMap.restrictScalars_injective S (TensorProduct.ext' fun v y ↦ by simp)
        have hnat : iso d (((Φ.scalarExtension V).map u) w) =
            ((Φ.map u).hom.baseChange V) (iso c w) :=
          ConcreteCategory.congr_hom
            (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := V) (Φ.map u)) w
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul, e,
          LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hnat,
          TensorProduct.mk_apply] using LinearMap.congr_fun hstep (iso c w)
      exact AddCommGrpCat.hom_ext (congrArg LinearMap.toAddMonoidHom hlin)

/-- Evaluation of `cancelBaseChangeCoeff` on a nested pure tensor. -/
@[simp]
theorem cancelBaseChangeCoeff_hom_app_tmul (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V]
    [Algebra S V] (M : Type w) [AddCommGroup M] [Module V M] [Module S M] [IsScalarTower S V M]
    (c : C) (m : M) (v : V) (y : Φ.obj c) :
    (cancelBaseChangeCoeff Φ V M).hom.app c (m ⊗ₜ[V] (v ⊗ₜ[S, algebraMap S V] y)) =
      (v • m) ⊗ₜ[S] y := by
  let iso := (ModuleCat.extendScalarsAlgebraMapIso (S := V) (Φ.obj c)).toLinearEquiv
  have h1 : iso (v ⊗ₜ[S, algebraMap S V] y) = v ⊗ₜ[S] y :=
    ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (S := V) (Φ.obj c) v y
  rw [← AlgebraTensorModule.cancelBaseChange_tmul S V V m y v, ← h1]
  exact congrArg (AlgebraTensorModule.cancelBaseChange S V V M (Φ.obj c))
    (TensorProduct.congr_tmul (LinearEquiv.refl V M) iso m (v ⊗ₜ[S, algebraMap S V] y))

/-- Tensoring on the left with `m : M` followed by cancelling `V` agrees with pushing forward along
`v ↦ v • m : V →ₗ[S] M`. -/
theorem tensorLeftMk_comp_cancelBaseChangeCoeff (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V]
    [Algebra S V] {M : Type w} [AddCommGroup M] [Module V M] [Module S M] [IsScalarTower S V M]
    (m : M) :
    tensorLeftMk m (Φ.scalarExtension V) ≫ (cancelBaseChangeCoeff Φ V M).hom =
      (scalarExtensionForgetIso Φ V).hom ≫
        tensorCoeffMap Φ ((LinearMap.toSpanSingleton V M m).restrictScalars S) := by
  refine NatTrans.ext (funext fun c ↦ ?_)
  let iso := (ModuleCat.extendScalarsAlgebraMapIso (S := V) (Φ.obj c)).toLinearEquiv
  let e := (TensorProduct.congr (LinearEquiv.refl V M) iso).trans
    (AlgebraTensorModule.cancelBaseChange S V V M (Φ.obj c))
  have hlin :
      ((e.toLinearMap.comp (TensorProduct.mk V M _ m)).comp iso.symm.toLinearMap).restrictScalars S
        = ((LinearMap.toSpanSingleton V M m).restrictScalars S).rTensor (Φ.obj c) :=
    TensorProduct.ext' fun v y ↦ by simp [e]
  ext w
  rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  have hw := LinearMap.congr_fun hlin (iso w)
  simp only [LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    TensorProduct.mk_apply, iso.symm_apply_apply] at hw
  simp only [tensorLeftMk_app_apply, coe_tensorCoeffMap_app]
  exact hw

section Ext

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- Under `scalarExtensionForgetIso` and `cancelBaseChangeCoeff`, `extBaseChange` on a pure tensor
`m ⊗ₜ[V] x` agrees with `tensorPush` along `v ↦ v • m : V →ₗ[S] M`. -/
theorem extBaseChange_tmul_comp_cancelBaseChangeCoeff (N : C ⥤ AddCommGrpCat.{w})
    (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V] [Algebra S V]
    {M : Type w} [AddCommGroup M] [Module V M] [Module S M] [IsScalarTower S V M]
    (n : ℕ) (m : M) (x : ExtWithAction (moduleScalarAction (Φ.scalarExtension V)) N n) :
    (ExtWithAction.toExt _ (extBaseChange.{t} M N (Φ.scalarExtension V) n (m ⊗ₜ[V] x))).comp
        (Ext.mk₀ (cancelBaseChangeCoeff Φ V M).hom) (add_zero n) =
      tensorPush.{t} N Φ n ((LinearMap.toSpanSingleton V M m).restrictScalars S)
        ((ExtWithAction.toExt _ x).comp (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom)
          (add_zero n)) := by
  rw [extBaseChange_tmul, tensorPush_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    tensorLeftMk_comp_cancelBaseChangeCoeff]

/-- If `extBaseChange M N (Φ.scalarExtension V) n` is injective and `tensorPush` along `v ↦ v • m`
kills the class corresponding to `x`, then `m ⊗ₜ[V] x = 0`. -/
theorem tmul_eq_zero_of_tensorPush_eq_zero {N : C ⥤ AddCommGrpCat.{w}}
    {Φ : C ⥤ ModuleCat.{w} S} {V : Type w} [CommRing V] [Algebra S V]
    {M : Type w} [AddCommGroup M] [Module V M] [Module S M] [IsScalarTower S V M]
    {n : ℕ} (hinj : Function.Injective (extBaseChange.{t} M N (Φ.scalarExtension V) n))
    (m : M) {x : ExtWithAction (moduleScalarAction (Φ.scalarExtension V)) N n}
    (hx : tensorPush.{t} N Φ n ((LinearMap.toSpanSingleton V M m).restrictScalars S)
      ((ExtWithAction.toExt _ x).comp (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom)
        (add_zero n)) = 0) :
    m ⊗ₜ[V] x = 0 := by
  apply hinj
  rw [map_zero]
  apply (ExtWithAction.toExt _).injective
  rw [map_zero]
  have hcomp := extBaseChange_tmul_comp_cancelBaseChangeCoeff.{t} N Φ V n m x
  rw [hx] at hcomp
  have h0 := congrArg
    (fun z ↦ z.comp (Ext.mk₀ (cancelBaseChangeCoeff Φ V M).inv) (add_zero n)) hcomp
  simpa [Ext.mk₀_comp_mk₀] using h0

/-- Specialization of `tmul_eq_zero_of_tensorPush_eq_zero` to `m = 1` in a `V`-algebra `A`:
if `extBaseChange A N (Φ.scalarExtension V) n` is injective and `tensorPush` along `V →ₐ[S] A`
kills the class corresponding to `x`, then `(1 : A) ⊗ₜ[V] x = 0`. -/
theorem one_tmul_eq_zero_of_tensorPush_algebraMap {N : C ⥤ AddCommGrpCat.{w}}
    {Φ : C ⥤ ModuleCat.{w} S} {V A : Type w} [CommRing V] [Ring A]
    [Algebra S V] [Algebra V A] [Algebra S A] [IsScalarTower S V A]
    {n : ℕ} (hinj : Function.Injective (extBaseChange.{t} A N (Φ.scalarExtension V) n))
    {x : ExtWithAction (moduleScalarAction (Φ.scalarExtension V)) N n}
    (hx : tensorPush.{t} N Φ n (IsScalarTower.toAlgHom S V A).toLinearMap
      ((ExtWithAction.toExt _ x).comp (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom)
        (add_zero n)) = 0) :
    (1 : A) ⊗ₜ[V] x = 0 := by
  have hlin : (LinearMap.toSpanSingleton V A (1 : A)).restrictScalars S =
      (IsScalarTower.toAlgHom S V A).toLinearMap := by
    ext v; simp [Algebra.algebraMap_eq_smul_one]
  exact tmul_eq_zero_of_tensorPush_eq_zero.{t} hinj (1 : A) (hlin.symm ▸ hx)

/-- Faithfully flat descent for `tensorPush`: if `A` is a faithfully flat `V`-algebra and
`extBaseChange A N (Φ.scalarExtension V) n` is injective, then `tensorPush` along `V →ₐ[S] A` is
injective. -/
theorem tensorPush_algebraMap_injective {N : C ⥤ AddCommGrpCat.{w}}
    (Φ : C ⥤ ModuleCat.{w} S) (V A : Type w) [CommRing V] [Ring A]
    [Algebra S V] [Algebra V A] [Algebra S A] [IsScalarTower S V A]
    [Module.FaithfullyFlat V A] {n : ℕ}
    (hinj : Function.Injective (extBaseChange.{t} A N (Φ.scalarExtension V) n)) :
    Function.Injective (tensorPush.{t} N Φ n (IsScalarTower.toAlgHom S V A).toLinearMap) := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
  let x : ExtWithAction (moduleScalarAction (Φ.scalarExtension V)) N n :=
    (ExtWithAction.toExt _).symm
      (y.comp (Ext.mk₀ (scalarExtensionForgetIso Φ V).inv) (add_zero n))
  have hx_eq : (ExtWithAction.toExt _ x).comp (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom)
      (add_zero n) = y := by
    simp [x, Ext.mk₀_comp_mk₀]
  have hx0 : x = 0 :=
    (Module.FaithfullyFlat.one_tmul_eq_zero_iff V _ x).mp
      (one_tmul_eq_zero_of_tensorPush_algebraMap.{t} hinj (hx_eq.symm ▸ hy))
  rw [← hx_eq, hx0, map_zero, Ext.zero_comp]

/-- If `N` has flat base change and `A` is a faithfully flat `V`-algebra, then `tensorPush` along
the structure map `V →ₐ[S] A` is injective in every degree. -/
theorem HasFlatBaseChange.tensorPush_algebraMap_injective {N : C ⥤ AddCommGrpCat.{w}}
    (hN : HasFlatBaseChange.{t} N) (Φ : C ⥤ ModuleCat.{w} S) (V A : Type w) [CommRing V] [Ring A]
    [Algebra S V] [Algebra V A] [Algebra S A] [IsScalarTower S V A]
    [Module.FaithfullyFlat V A] (n : ℕ) :
    Function.Injective (tensorPush.{t} N Φ n (IsScalarTower.toAlgHom S V A).toLinearMap) :=
  CategoryTheory.Functor.tensorPush_algebraMap_injective.{t} Φ V A
    (hN.bijective V A (Φ.scalarExtension V) n).injective

end Ext

end CategoryTheory.Functor
