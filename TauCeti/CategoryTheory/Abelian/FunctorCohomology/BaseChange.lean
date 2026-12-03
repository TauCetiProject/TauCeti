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
We define `CategoryTheory.Functor.HasFlatBaseChange` (with `hasFlatBaseChange_iff` and
`HasFlatBaseChange.bijective`), export the degree-0 identification
`CategoryTheory.Functor.CorepresentableBy.extWithActionFreeZeroLinearEquiv`, and prove that free
abelian functors on corepresentable functors have flat base change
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

/-- The natural `S`-action on the underlying abelian-group functor of `Φ : C ⥤ ModuleCat S`,
obtained by whiskering `ModuleCat.smulNatTrans S` with `Φ`. -/
def moduleScalarAction {S : Type*} [Ring S] (Φ : C ⥤ ModuleCat.{w} S) :
    S →+* End (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) where
  toFun s := End.of (Φ.whiskerLeft (ModuleCat.smulNatTrans S s).asHom)
  map_one' := End.ext <| by simp
  map_mul' _ _ := End.ext <| by simp
  map_zero' := End.ext <| by ext c; simp
  map_add' _ _ := End.ext <| by ext c; simp

/-- Evaluation of `moduleScalarAction` on an object is `ModuleCat.smul`. -/
@[simp]
theorem moduleScalarAction_app {S : Type*} [Ring S] (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) :
    (moduleScalarAction Φ s).asHom.app c = ((Φ.obj c).smul s).asHom := by rfl

variable {S : Type w} [CommRing S]

/-- The natural transformation `Φ ⟶ M ⊗[S] Φ` sending `y` to `m ⊗ₜ y` on abelian groups. -/
noncomputable def tensorLeftMk {M : Type w} [AddCommGroup M] [Module S M] (m : M)
    (Φ : C ⥤ ModuleCat.{w} S) :
    Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      (Φ ⋙ tensorLeft (ModuleCat.of S M)) ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} where
  app c := AddCommGrpCat.ofHom (TensorProduct.mk S M (Φ.obj c) m).toAddMonoidHom
  naturality _ _ f := by
    ext (x : Φ.obj _)
    simpa using (ModuleCat.MonoidalCategory.whiskerLeft_apply (ModuleCat.of S M) (Φ.map f) m x).symm

/-- Evaluation of `tensorLeftMk` on an object is `y ↦ m ⊗ₜ[S] y`. -/
@[simp]
theorem tensorLeftMk_app {M : Type w} [AddCommGroup M] [Module S M] (m : M)
    (Φ : C ⥤ ModuleCat.{w} S) (c : C) :
    (tensorLeftMk m Φ).app c =
      AddCommGrpCat.ofHom (TensorProduct.mk S M (Φ.obj c) m).toAddMonoidHom := by rfl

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
              ext c (y : Φ.obj c); simp [ModuleCat.smul]
            simp only [AddEquiv.apply_symm_apply, RingHom.id_apply, ExtWithAction.toExt_smul,
              Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hcomm] }
      map_add' m₁ m₂ := LinearMap.ext fun _ ↦ (ExtWithAction.toExt _).injective <| by
        have hadd : tensorLeftMk (m₁ + m₂) Φ = tensorLeftMk m₁ Φ + tensorLeftMk m₂ Φ := by
          ext c (y : Φ.obj c); simp
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.map_add,
          AddEquiv.apply_symm_apply, hadd, Ext.mk₀_add, Ext.comp_add]
      map_smul' s m := LinearMap.ext fun _ ↦ (ExtWithAction.toExt _).injective <| by
        have hsmul : tensorLeftMk (s • m) Φ =
            tensorLeftMk m Φ ≫
              (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of S M)) s).asHom := by
          ext c (y : Φ.obj c); simp [ModuleCat.smul]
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

/-- Characterization of `HasFlatBaseChange`. -/
theorem hasFlatBaseChange_iff (N : C ⥤ AddCommGrpCat.{w}) :
    HasFlatBaseChange.{t} N ↔
      ∀ (S : Type w) [CommRing S] (M : Type w) [AddCommGroup M] [Module S M] [Module.Flat S M]
        (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ), Function.Bijective (extBaseChange.{t} M N Φ n) :=
  Iff.rfl

/-- A functor with flat base change has bijective `extBaseChange` for every flat module `M`. -/
theorem HasFlatBaseChange.bijective {N : C ⥤ AddCommGrpCat.{w}} (h : HasFlatBaseChange.{t} N)
    (S : Type w) [CommRing S] (M : Type w) [AddCommGroup M] [Module S M] [Module.Flat S M]
    (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) : Function.Bijective (extBaseChange.{t} M N Φ n) :=
  (hasFlatBaseChange_iff.{t} N).1 h S M Φ n

/-- For `e : Y.CorepresentableBy A`, the `S`-linear identification
`Φ.obj A ≃ₗ[S] Ext⁰(ℤ[Y], Φ)` induced by `CorepresentableBy.freeHomAddEquiv`. -/
noncomputable def CorepresentableBy.extWithActionFreeZeroLinearEquiv {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) (Φ : C ⥤ ModuleCat.{w} S) :
    Φ.obj A ≃ₗ[S] ExtWithAction (moduleScalarAction Φ) (Y ⋙ AddCommGrpCat.free) 0 :=
  AddEquiv.toLinearEquiv
    (((e.freeHomAddEquiv (Φ ⋙ forget₂ _ _)).symm.trans Ext.addEquiv₀.symm).trans
      (ExtWithAction.toExt _).symm)
    fun s y ↦ (ExtWithAction.toExt _).injective <| by
      simp [Ext.addEquiv₀_symm_apply, ExtWithAction.toExt_smul, Ext.mk₀_comp_mk₀,
        e.freeHomAddEquiv_symm_comp, ModuleCat.smul]

/-- Underlying `Ext⁰` class of `CorepresentableBy.extWithActionFreeZeroLinearEquiv`. -/
@[simp]
theorem CorepresentableBy.toExt_extWithActionFreeZeroLinearEquiv {Y : C ⥤ Type w} {A : C}
    (e : Y.CorepresentableBy A) (Φ : C ⥤ ModuleCat.{w} S) (x : Φ.obj A) :
    ExtWithAction.toExt _ (e.extWithActionFreeZeroLinearEquiv.{t} Φ x) =
      Ext.mk₀ ((e.freeHomAddEquiv (Φ ⋙ forget₂ _ _)).symm x) := by
  simp [CorepresentableBy.extWithActionFreeZeroLinearEquiv, Ext.addEquiv₀_symm_apply]

/-- For a corepresentable functor `Y : C ⥤ Type w`, `extBaseChange` on `ℤ[Y]` is bijective in
every degree for every `S`-module `M` (no flatness of `M` is needed). -/
theorem bijective_extBaseChange_free {Y : C ⥤ Type w} [Y.IsCorepresentable]
    (M : Type w) [AddCommGroup M] [Module S M] (Φ : C ⥤ ModuleCat.{w} S) (n : ℕ) :
    Function.Bijective (extBaseChange.{t} M (Y ⋙ AddCommGrpCat.free) Φ n) := by
  cases n with
  | zero =>
    obtain ⟨A, ⟨e⟩⟩ := ‹Y.IsCorepresentable›
    let e₁ := e.extWithActionFreeZeroLinearEquiv.{t} Φ
    let e₂ := e.extWithActionFreeZeroLinearEquiv.{t} (Φ ⋙ tensorLeft (ModuleCat.of S M))
    have hsq : (extBaseChange.{t} M (Y ⋙ AddCommGrpCat.free) Φ 0).comp
        (e₁.lTensor M).toLinearMap = e₂.toLinearMap := by
      refine TensorProduct.ext' fun m y ↦ (ExtWithAction.toExt _).injective ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.lTensor_tmul,
        extBaseChange_tmul, e₁, e₂, CorepresentableBy.toExt_extWithActionFreeZeroLinearEquiv,
        Ext.mk₀_comp_mk₀, e.freeHomAddEquiv_symm_comp, tensorLeftMk_app, AddCommGrpCat.hom_ofHom,
        LinearMap.toAddMonoidHom_coe]
      rw [e.toExt_extWithActionFreeZeroLinearEquiv (Φ ⋙ tensorLeft (ModuleCat.of S M)) (m ⊗ₜ[S] y)]
      congr 2
    have heq : extBaseChange.{t} M (Y ⋙ AddCommGrpCat.free) Φ 0 =
        e₂.toLinearMap.comp (e₁.lTensor M).symm.toLinearMap := by
      rw [← hsq, LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
    rw [heq]
    exact e₂.bijective.comp (e₁.lTensor M).symm.bijective
  | succ n =>
    have hsub (Ψ : C ⥤ ModuleCat.{w} S) :
        Subsingleton (ExtWithAction (moduleScalarAction Ψ) (Y ⋙ AddCommGrpCat.free) (n + 1)) :=
      have := Ext.subsingleton_of_projective (Y ⋙ AddCommGrpCat.free) (Ψ ⋙ forget₂ _ _) n
      (ExtWithAction.toExt _).toEquiv.subsingleton
    have := hsub Φ; have := hsub (Φ ⋙ tensorLeft (ModuleCat.of S M))
    exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Every free abelian functor on a corepresentable functor has flat base change. -/
theorem hasFlatBaseChange_free {Y : C ⥤ Type w} [Y.IsCorepresentable] :
    HasFlatBaseChange.{t} (Y ⋙ AddCommGrpCat.free) :=
  (hasFlatBaseChange_iff.{t} _).2 fun _ _ M _ _ _ Φ n ↦
    bijective_extBaseChange_free.{t} M Φ n

end CategoryTheory.Functor
