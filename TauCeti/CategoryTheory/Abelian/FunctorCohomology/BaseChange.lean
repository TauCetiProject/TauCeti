/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic

/-!
# Flat base change in functor cohomology

For a commutative ring `S`, `Φ : C ⥤ ModuleCat S`, and an `S`-module `M`,
`CategoryTheory.Functor.moduleScalarAction Φ` gives `Extⁿ(N, Φ)` an `S`-module structure via
`TauCeti.Abelian.ExtWithAction`, and pushing forward along `y ↦ m ⊗ₜ y` defines the `S`-linear
base change map `CategoryTheory.Functor.extBaseChange : M ⊗[S] Extⁿ(N, Φ) →ₗ[S] Extⁿ(N, M ⊗[S] Φ)`.
We define the predicate `CategoryTheory.Functor.HasFlatBaseChange` and prove that free abelian
functors on corepresentable functors have flat base change
(`CategoryTheory.Functor.bijective_extBaseChange_free`,
`CategoryTheory.Functor.hasFlatBaseChange_free`).

## References

* `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `grh/src/Lib/General/Algebra/CohomologyBaseChange.lean`.
-/

public section

open CategoryTheory Abelian MonoidalCategory TensorProduct TauCeti.Abelian

universe t w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

/-- The natural `S`-action on the underlying abelian-group functor of `Φ : C ⥤ ModuleCat S`. -/
def moduleScalarAction {S : Type*} [Ring S] (Φ : C ⥤ ModuleCat.{w} S) :
    S →+* End (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) where
  toFun s := End.of
    { app c := AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom (Φ.obj c) s)
      naturality _ _ f := by ext x; exact ((Φ.map f).hom.map_smul s x).symm }
  map_one' := End.ext <| by ext c (x : Φ.obj c); exact one_smul S x
  map_mul' _ _ := End.ext <| by ext c (x : Φ.obj c); exact mul_smul _ _ x
  map_zero' := End.ext <| by ext c (x : Φ.obj c); exact zero_smul S x
  map_add' _ _ := End.ext <| by ext c (x : Φ.obj c); exact add_smul _ _ x

/-- Evaluation of `moduleScalarAction` on an object and element is scalar multiplication. -/
theorem moduleScalarAction_app {S : Type*} [Ring S] (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C)
    (x : Φ.obj c) : (moduleScalarAction Φ s).asHom.app c x = s • x := by rfl

variable {S : Type w} [CommRing S]

/-- The natural transformation `Φ ⟶ M ⊗[S] Φ` sending `y` to `m ⊗ₜ y` on abelian groups. -/
noncomputable def tensorLeftMk {M : Type w} [AddCommGroup M] [Module S M] (m : M)
    (Φ : C ⥤ ModuleCat.{w} S) :
    Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      (Φ ⋙ tensorLeft (ModuleCat.of S M)) ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} where
  app c := AddCommGrpCat.ofHom (TensorProduct.mk S M (Φ.obj c) m).toAddMonoidHom
  naturality _ _ f := by
    ext (x : Φ.obj _)
    exact (ModuleCat.MonoidalCategory.whiskerLeft_apply (ModuleCat.of S M) (Φ.map f) m x).symm

/-- Evaluation of `tensorLeftMk` on an object and element is `m ⊗ₜ[S] x`. -/
theorem tensorLeftMk_app {M : Type w} [AddCommGroup M] [Module S M] (m : M)
    (Φ : C ⥤ ModuleCat.{w} S) (c : C) (x : Φ.obj c) :
    (tensorLeftMk m Φ).app c x = m ⊗ₜ[S] x := by rfl

private theorem freeHomAddEquiv_symm_comp {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A)
    {F G : C ⥤ AddCommGrpCat.{w}} (g : F ⟶ G) (x : F.obj A) :
    (e.freeHomAddEquiv F).symm x ≫ g = (e.freeHomAddEquiv G).symm (g.app A x) :=
  (e.freeHomAddEquiv G).injective <| by
    rw [e.freeHomAddEquiv_comp, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- The `S`-linear base change map `M ⊗[S] Extⁿ(N, Φ) →ₗ[S] Extⁿ(N, M ⊗[S] Φ)`. -/
noncomputable def extBaseChange (M : Type w) [AddCommGroup M] [Module S M]
    (N : C ⥤ AddCommGrpCat.{w}) (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    M ⊗[S] ExtWithAction (moduleScalarAction Φ) N n →ₗ[S]
      ExtWithAction (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of S M))) N n :=
  TensorProduct.lift
    { toFun m :=
        { toFun x := (ExtWithAction.toExt _).symm
            ((ExtWithAction.toExt _ x).comp (Ext.mk₀ (tensorLeftMk m Φ)) (add_zero n))
          map_add' _ _ := (ExtWithAction.toExt _).injective (by simp [Ext.add_comp])
          map_smul' s _ := (ExtWithAction.toExt _).injective <| by
            have hcomm : (moduleScalarAction Φ s).asHom ≫ tensorLeftMk m Φ =
                tensorLeftMk m Φ ≫
                  (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of S M)) s).asHom := by
              ext c (y : Φ.obj c); exact tmul_smul s m y
            simp only [AddEquiv.apply_symm_apply, RingHom.id_apply, ExtWithAction.toExt_smul,
              Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hcomm] }
      map_add' m₁ m₂ := LinearMap.ext fun _ ↦ (ExtWithAction.toExt _).injective <| by
        have hadd : tensorLeftMk (m₁ + m₂) Φ = tensorLeftMk m₁ Φ + tensorLeftMk m₂ Φ := by
          ext c (y : Φ.obj c); exact add_tmul m₁ m₂ y
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.map_add,
          AddEquiv.apply_symm_apply, hadd, Ext.mk₀_add, Ext.comp_add]
      map_smul' s m := LinearMap.ext fun _ ↦ (ExtWithAction.toExt _).injective <| by
        have hsmul : tensorLeftMk (s • m) Φ =
            tensorLeftMk m Φ ≫
              (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of S M)) s).asHom := by
          ext c (y : Φ.obj c); exact smul_tmul' s m y
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          ExtWithAction.toExt_smul, AddEquiv.apply_symm_apply, hsmul, ← Ext.mk₀_comp_mk₀,
          Ext.comp_assoc_of_third_deg_zero] }

/-- Value of `extBaseChange` on a pure tensor `m ⊗ₜ x`. -/
@[simp]
theorem extBaseChange_tmul {M : Type w} [AddCommGroup M] [Module S M]
    {N : C ⥤ AddCommGrpCat.{w}} {Φ : C ⥤ ModuleCat.{w} S} {n : ℕ}
    (m : M) (x : ExtWithAction (moduleScalarAction Φ) N n) :
    ExtWithAction.toExt _ (extBaseChange.{t} M N Φ n (m ⊗ₜ[S] x)) =
      (ExtWithAction.toExt _ x).comp (Ext.mk₀ (tensorLeftMk m Φ)) (add_zero n) := by
  simp [extBaseChange]

/-- A functor `N : C ⥤ AddCommGrpCat` *has flat base change* if `extBaseChange` is bijective in
every degree for every commutative ring `S`, flat `S`-module `M`, and `Φ : C ⥤ ModuleCat S`. -/
def HasFlatBaseChange (N : C ⥤ AddCommGrpCat.{w}) : Prop :=
  ∀ (S : Type w) [CommRing S] (M : Type w) [AddCommGroup M] [Module S M] [Module.Flat S M]
    (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ), Function.Bijective (extBaseChange.{t} M N Φ n)

private noncomputable def freeExtEquiv {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A)
    (Φ : C ⥤ ModuleCat.{w} S) :
    Φ.obj A ≃ₗ[S] ExtWithAction (moduleScalarAction Φ) (Y ⋙ AddCommGrpCat.free) 0 :=
  AddEquiv.toLinearEquiv
    (((e.freeHomAddEquiv (Φ ⋙ forget₂ _ _)).symm.trans Ext.addEquiv₀.symm).trans
      (ExtWithAction.toExt _).symm)
    fun s y ↦ (ExtWithAction.toExt _).injective <| by
      simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply, Ext.addEquiv₀_symm_apply,
        ExtWithAction.toExt_smul, Ext.mk₀_comp_mk₀,
        freeHomAddEquiv_symm_comp e (moduleScalarAction Φ s).asHom y, moduleScalarAction_app]

private theorem toExt_freeExtEquiv {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A)
    (Φ : C ⥤ ModuleCat.{w} S) (x : Φ.obj A) :
    ExtWithAction.toExt _ (freeExtEquiv.{t} e Φ x) =
      Ext.mk₀ ((e.freeHomAddEquiv (Φ ⋙ forget₂ _ _)).symm x) := by
  simp [freeExtEquiv, Ext.addEquiv₀_symm_apply]

/-- For a corepresentable functor `Y : C ⥤ Type w`, `extBaseChange` on `ℤ[Y]` is bijective in
every degree for every `S`-module `M` (no flatness of `M` is needed). -/
theorem bijective_extBaseChange_free {Y : C ⥤ Type w} [Y.IsCorepresentable]
    (M : Type w) [AddCommGroup M] [Module S M] (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M (Y ⋙ AddCommGrpCat.free) Φ n) := by
  cases n with
  | zero =>
    obtain ⟨A, ⟨e⟩⟩ := ‹Y.IsCorepresentable›
    let e₁ := freeExtEquiv.{t} e Φ
    let e₂ := freeExtEquiv.{t} e (Φ ⋙ tensorLeft (ModuleCat.of S M))
    have hsq : (extBaseChange.{t} M (Y ⋙ AddCommGrpCat.free) Φ 0).comp
        (e₁.lTensor M).toLinearMap = e₂.toLinearMap := by
      refine TensorProduct.ext' fun m y ↦ (ExtWithAction.toExt _).injective ?_
      let z : (Φ ⋙ tensorLeft (ModuleCat.of S M)).obj A := m ⊗ₜ[S] y
      have h : ExtWithAction.toExt _ (extBaseChange.{t} M _ Φ 0 (m ⊗ₜ[S] e₁ y)) =
          ExtWithAction.toExt _ (e₂ z) := by
        rw [extBaseChange_tmul, toExt_freeExtEquiv, toExt_freeExtEquiv, Ext.mk₀_comp_mk₀,
          freeHomAddEquiv_symm_comp e (tensorLeftMk m Φ) y]
        exact congrArg (Ext.mk₀ ∘ (e.freeHomAddEquiv _).symm) (tensorLeftMk_app m Φ A y)
      exact h
    have hsq' : extBaseChange.{t} M (Y ⋙ AddCommGrpCat.free) Φ 0 ∘ e₁.lTensor M = e₂ :=
      congrArg DFunLike.coe hsq
    exact ((e₁.lTensor M).bijective.of_comp_iff _).mp (hsq' ▸ e₂.bijective)
  | succ n =>
    have hsub (Ψ : C ⥤ ModuleCat.{w} S) :
        Subsingleton (ExtWithAction (moduleScalarAction Ψ) (Y ⋙ AddCommGrpCat.free) (n + 1)) :=
      ⟨fun _ _ ↦ (ExtWithAction.toExt _).injective <|
        (Ext.eq_zero_of_projective _).trans (Ext.eq_zero_of_projective _).symm⟩
    have := hsub Φ; have := hsub (Φ ⋙ tensorLeft (ModuleCat.of S M))
    exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Every free abelian functor on a corepresentable functor has flat base change. -/
theorem hasFlatBaseChange_free {Y : C ⥤ Type w} [Y.IsCorepresentable] :
    HasFlatBaseChange.{t} (Y ⋙ AddCommGrpCat.free) :=
  fun _ _ M _ _ _ Φ n ↦ bijective_extBaseChange_free.{t} M Φ n

end CategoryTheory.Functor
