/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push
public import TauCeti.Algebra.Category.ModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.LinearAlgebra.TensorProduct.Along

/-!
# Base change compatibility and faithfully flat descent for `tensorPush`

For `Φ : C ⥤ ModuleCat S` over a commutative ring `S`, a commutative `S`-algebra `V`, and a
`V`-module `M` with compatible `S`-action, `Φ.scalarExtension V` has underlying abelian-group
functor isomorphic to `tensorCoeff Φ V` (`CategoryTheory.Functor.scalarExtensionForgetIso`), and
`M ⊗[V] Φ.scalarExtension V` is isomorphic to `tensorCoeff Φ M`
(`CategoryTheory.Functor.scalarExtensionTensorLeftForgetIso`). Under these identifications,
`extBaseChange` on `m ⊗ₜ[V] x` agrees with `tensorPush` along `v ↦ v • m`
(`CategoryTheory.Functor.extBaseChange_tmul_comp_scalarExtensionTensorLeftForgetIso`), yielding:

* `CategoryTheory.Functor.tensorPush_mulLeft`: `tensorPush` along multiplication by `s : V` is the
  action of `s` on `Ext`.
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

universe t w v u v' u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] {S : Type w} [CommRing S]

/-- Natural isomorphism identifying the underlying abelian-group functor of `Φ.scalarExtension V`
with `tensorCoeff Φ V`, sending `v ⊗ₜ[S, algebraMap S V] y` to `v ⊗ₜ[S] y`. -/
noncomputable def scalarExtensionForgetIso (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V]
    [Algebra S V] :
    Φ.scalarExtension V ⋙ forget₂ (ModuleCat.{w} V) AddCommGrpCat.{w} ≅ tensorCoeff Φ V :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Φ
      (Functor.isoWhiskerRight
        (ModuleCat.extendScalarsCompRestrictScalarsIso (algebraMap S V) ≪≫
          (curriedTensor (ModuleCat.{w} S)).mapIso
            (ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := V) V))
        (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))

/-- Evaluation of `scalarExtensionForgetIso` on a pure tensor. -/
theorem scalarExtensionForgetIso_hom_app_tmul (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V]
    [Algebra S V] (c : C) (v : V) (y : Φ.obj c) :
    (scalarExtensionForgetIso Φ V).hom.app c (v ⊗ₜ[S, algebraMap S V] y) = v ⊗ₜ[S] y := by
  -- `rfl` unfolds the associator, whiskering, and `curriedTensor.mapIso`; `simp` cannot rewrite
  -- inside `isoWhiskerRight` because `restrictScalars ⋙ forget₂ = forget₂` is only defeq.
  have h1 :
      (scalarExtensionForgetIso Φ V).hom.app c (v ⊗ₜ[S, algebraMap S V] y) =
        ((ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := V) V).hom ▷ Φ.obj c)
          ((ModuleCat.extendScalarsCompRestrictScalarsIso (algebraMap S V)).hom.app (Φ.obj c)
            (v ⊗ₜ[S, algebraMap S V] y)) := rfl
  rw [h1, ModuleCat.extendScalarsCompRestrictScalarsIso_hom_app_tmul]
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply
      (ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := V) V).hom (Φ.obj c) v y,
    ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := S) (S := V) V v]

/-- `scalarExtensionForgetIso` is natural in the coefficient functor: for `β : φ ⋙ Φ ⟶ Φ'`,
extending scalars along `β` corresponds to tensoring `β` with `V`. -/
theorem whiskerModuleCoeff_extendScalars_comp_scalarExtensionForgetIso {C' : Type u'}
    [Category.{v'} C'] {φ : C' ⥤ C} {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    (V : Type w) [CommRing V] [Algebra S V] (β : φ ⋙ Φ ⟶ Φ') :
    whiskerModuleCoeff (ModuleCat.extendScalars (algebraMap S V)) β ≫
        (scalarExtensionForgetIso Φ' V).hom =
      φ.whiskerLeft (scalarExtensionForgetIso Φ V).hom ≫
        whiskerModuleCoeff (tensorLeft (ModuleCat.of S V)) β := by
  let G := Functor.isoWhiskerRight
    (ModuleCat.extendScalarsCompRestrictScalarsIso (algebraMap S V) ≪≫
      (curriedTensor (ModuleCat.{w} S)).mapIso
        (ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := V) V))
    (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w})
  -- The components at `c` are those of `G`, up to identity associators, so the square is the
  -- naturality of `G` at `β.app c`.
  refine NatTrans.ext (funext fun c ↦ ?_)
  exact G.hom.naturality (β.app c)

/-- Natural isomorphism cancelling the intermediate base change `V`:
`M ⊗[V] (Φ.scalarExtension V) ≅ M ⊗[S] Φ` as abelian-group functors, sending
`m ⊗ₜ[V] (v ⊗ₜ[S, algebraMap S V] y)` to `(v • m) ⊗ₜ[S] y`. -/
noncomputable def scalarExtensionTensorLeftForgetIso (Φ : C ⥤ ModuleCat.{w} S) (V : Type w)
    [CommRing V] [Algebra S V] (M : Type w) [AddCommGroup M] [Module V M] [Module S M]
    [IsScalarTower S V M] :
    (Φ.scalarExtension V ⋙ tensorLeft (ModuleCat.of V M)) ⋙
        forget₂ (ModuleCat.{w} V) AddCommGrpCat.{w} ≅
      tensorCoeff Φ M :=
  Functor.associator _ _ _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Φ
      (Functor.isoWhiskerRight
        (ModuleCat.extendScalarsCompTensorLeftIso (algebraMap S V) (ModuleCat.of V M) ≪≫
          (curriedTensor (ModuleCat.{w} S)).mapIso
            (ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := V) M))
        (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))

/-- Evaluation of `scalarExtensionTensorLeftForgetIso` on a nested pure tensor. -/
theorem scalarExtensionTensorLeftForgetIso_hom_app_tmul (Φ : C ⥤ ModuleCat.{w} S) (V : Type w)
    [CommRing V] [Algebra S V] (M : Type w) [AddCommGroup M] [Module V M] [Module S M]
    [IsScalarTower S V M] (c : C) (m : M) (v : V) (y : Φ.obj c) :
    (scalarExtensionTensorLeftForgetIso Φ V M).hom.app c (m ⊗ₜ[V] (v ⊗ₜ[S, algebraMap S V] y)) =
      (v • m) ⊗ₜ[S] y := by
  -- `rfl` unfolds the nested associators, whiskering, and `curriedTensor.mapIso`; `simp` cannot
  -- rewrite inside `isoWhiskerRight` because `restrictScalars ⋙ forget₂ = forget₂` is only defeq.
  have h1 :
      (scalarExtensionTensorLeftForgetIso Φ V M).hom.app c (m ⊗ₜ[V] (v ⊗ₜ[S, algebraMap S V] y)) =
        ((ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := V) M).hom ▷ Φ.obj c)
          ((ModuleCat.extendScalarsCompTensorLeftIso (algebraMap S V) (ModuleCat.of V M)).hom.app
            (Φ.obj c) (m ⊗ₜ[V] (v ⊗ₜ[S, algebraMap S V] y))) := rfl
  rw [h1, ModuleCat.extendScalarsCompTensorLeftIso_hom_app_tmul]
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply
      (ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := V) M).hom (Φ.obj c) (v • m) y,
    ModuleCat.restrictScalarsAlgebraMapIso_hom_apply (R := S) (S := V) M (v • m)]

/-- Tensoring on the left with `m : M` followed by cancelling `V` agrees with pushing forward along
`v ↦ v • m : V →ₗ[S] M`. -/
theorem tensorLeftMk_comp_scalarExtensionTensorLeftForgetIso (Φ : C ⥤ ModuleCat.{w} S) (V : Type w)
    [CommRing V] [Algebra S V] {M : Type w} [AddCommGroup M] [Module V M] [Module S M]
    [IsScalarTower S V M] (m : M) :
    tensorLeftMk m (Φ.scalarExtension V) ≫ (scalarExtensionTensorLeftForgetIso Φ V M).hom =
      (scalarExtensionForgetIso Φ V).hom ≫
        tensorCoeffMap Φ ((LinearMap.toSpanSingleton V M m).restrictScalars S) := by
  have htmul (c : C) (v : V) (y : Φ.obj c) :
      (scalarExtensionTensorLeftForgetIso Φ V M).hom.app c
        ((tensorLeftMk m (Φ.scalarExtension V)).app c (v ⊗ₜ[S, algebraMap S V] y)) =
      (tensorCoeffMap Φ ((LinearMap.toSpanSingleton V M m).restrictScalars S)).app c
        ((scalarExtensionForgetIso Φ V).hom.app c (v ⊗ₜ[S, algebraMap S V] y)) := by
    -- `rw [tensorLeftMk_app_apply]` fails at implicit transparency because
    -- `v ⊗ₜ[S, algebraMap S V] y` uses the `restrictScalars` carrier of `V`.
    refine (congrArg _ (tensorLeftMk_app_apply m (Φ.scalarExtension V) c _)).trans ?_
    rw [scalarExtensionTensorLeftForgetIso_hom_app_tmul, scalarExtensionForgetIso_hom_app_tmul,
      tensorCoeffMap_app_tmul, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]
  refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext ?_)
  exact TauCeti.TensorAlong.addHom_ext (f := algebraMap S V) fun v y ↦ by
    rw [TauCeti.TensorAlong.tmul_def]
    exact htmul c v y

section Ext

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- Under `scalarExtensionForgetIso` and `scalarExtensionTensorLeftForgetIso`, `extBaseChange` on a
pure tensor `m ⊗ₜ[V] x` agrees with `tensorPush` along `v ↦ v • m : V →ₗ[S] M`. -/
theorem extBaseChange_tmul_comp_scalarExtensionTensorLeftForgetIso (N : C ⥤ AddCommGrpCat.{w})
    (Φ : C ⥤ ModuleCat.{w} S) (V : Type w) [CommRing V] [Algebra S V]
    {M : Type w} [AddCommGroup M] [Module V M] [Module S M] [IsScalarTower S V M]
    (n : ℕ) (m : M) (x : ExtWithAction (moduleScalarAction (Φ.scalarExtension V)) N n) :
    (ExtWithAction.toExt _ (extBaseChange.{t} M N (Φ.scalarExtension V) n (m ⊗ₜ[V] x))).comp
        (Ext.mk₀ (scalarExtensionTensorLeftForgetIso Φ V M).hom) (add_zero n) =
      tensorPush.{t} N Φ n ((LinearMap.toSpanSingleton V M m).restrictScalars S)
        ((ExtWithAction.toExt _ x).comp (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom)
          (add_zero n)) := by
  rw [extBaseChange_tmul, tensorPush_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    tensorLeftMk_comp_scalarExtensionTensorLeftForgetIso]

/-- Under `scalarExtensionForgetIso`, `tensorPush` along multiplication by `s : V` is the action of
`s` on `Ext` groups with coefficients in `V`-modules. -/
theorem tensorPush_mulLeft (N : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) {V : Type w}
    [CommRing V] [Algebra S V] (n : ℕ) (s : V)
    (x : ExtWithAction (moduleScalarAction (Φ.scalarExtension V)) N n) :
    tensorPush.{t} N Φ n (LinearMap.mulLeft S s)
      ((ExtWithAction.toExt _ x).comp (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom) (add_zero n)) =
    (ExtWithAction.toExt _ (s • x)).comp
      (Ext.mk₀ (scalarExtensionForgetIso Φ V).hom) (add_zero n) := by
  -- Both sides are `extBaseChange` of `s ⊗ₜ x = 1 ⊗ₜ (s • x)` with coefficients `V`.
  have hs : (LinearMap.toSpanSingleton V V s).restrictScalars S = LinearMap.mulLeft S s :=
    LinearMap.ext fun v ↦ by simp [mul_comm]
  have h₁ : (LinearMap.toSpanSingleton V V (1 : V)).restrictScalars S = LinearMap.id :=
    LinearMap.ext fun v ↦ by simp
  have hst : s ⊗ₜ[V] x = (1 : V) ⊗ₜ[V] (s • x) := by
    rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  rw [← hs, ← extBaseChange_tmul_comp_scalarExtensionTensorLeftForgetIso.{t} N Φ V (M := V) n s x,
    hst, extBaseChange_tmul_comp_scalarExtensionTensorLeftForgetIso, h₁, tensorPush_id]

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
  have hcomp := extBaseChange_tmul_comp_scalarExtensionTensorLeftForgetIso.{t} N Φ V n m x
  rw [hx] at hcomp
  have h0 := congrArg
    (fun z ↦ z.comp (Ext.mk₀ (scalarExtensionTensorLeftForgetIso Φ V M).inv) (add_zero n)) hcomp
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
