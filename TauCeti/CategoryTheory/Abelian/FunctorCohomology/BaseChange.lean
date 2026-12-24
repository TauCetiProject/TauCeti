/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.TensorMk
public import TauCeti.Algebra.Homology.DerivedCategory.Ext.WithAction
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Flat base change in functor cohomology

For a ring `S` and `Φ : C ⥤ ModuleCat S`, `CategoryTheory.Functor.moduleScalarAction Φ` gives
`Extⁿ(N, Φ)` an `S`-module structure via `TauCeti.Abelian.ExtWithAction`, and we export the
degree-0 identification `CategoryTheory.Functor.CorepresentableBy.extWithActionFreeZeroLinearEquiv`
for corepresentable functors.

When `S` is commutative and `M` is an `S`-module, pushing forward along
`CategoryTheory.Functor.tensorLeftMk` defines the `S`-linear base change map
`CategoryTheory.Functor.extBaseChange : M ⊗[S] Extⁿ(N, Φ) →ₗ[S] Extⁿ(N, M ⊗[S] Φ)`,
which is natural in `N` (`CategoryTheory.Functor.extBaseChange_comp_lTensor_precompLinearMap`, and
`CategoryTheory.Functor.extBaseChange_comp_lTensor_precompLinearEquiv` for isomorphisms).
We define `CategoryTheory.Functor.HasFlatBaseChange` (with `hasFlatBaseChange_iff`,
`HasFlatBaseChange.bijective`, `HasFlatBaseChange.of_iso`, and `hasFlatBaseChange_iff_of_iso`) and
prove that free abelian functors on corepresentable functors have flat base change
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

variable {C : Type u} [Category.{v} C] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- For `e : Y.CorepresentableBy A`, the `S`-linear identification
`Φ.obj A ≃ₗ[S] Ext⁰(ℤ[Y], Φ)` induced by `CorepresentableBy.freeHomAddEquiv`. -/
noncomputable def CorepresentableBy.extWithActionFreeZeroLinearEquiv {S : Type*} [Ring S]
    {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A) (Φ : C ⥤ ModuleCat.{w} S) :
    Φ.obj A ≃ₗ[S] ExtWithAction (moduleScalarAction Φ) (Y ⋙ AddCommGrpCat.free) 0 :=
  AddEquiv.toLinearEquiv
    (((e.freeHomAddEquiv (Φ ⋙ forget₂ _ _)).symm.trans Ext.addEquiv₀.symm).trans
      (ExtWithAction.toExt _).symm)
    fun s y ↦ (ExtWithAction.toExt _).injective <| by
      simp [Ext.addEquiv₀_symm_apply, Ext.mk₀_comp_mk₀,
        e.freeHomAddEquiv_symm_comp, ModuleCat.smul]

/-- Underlying `Ext⁰` class of `CorepresentableBy.extWithActionFreeZeroLinearEquiv`. -/
@[simp]
theorem CorepresentableBy.toExt_extWithActionFreeZeroLinearEquiv {S : Type*} [Ring S]
    {Y : C ⥤ Type w} {A : C} (e : Y.CorepresentableBy A) (Φ : C ⥤ ModuleCat.{w} S)
    (x : Φ.obj A) :
    ExtWithAction.toExt _ (e.extWithActionFreeZeroLinearEquiv.{t} Φ x) =
      Ext.mk₀ ((e.freeHomAddEquiv (Φ ⋙ forget₂ _ _)).symm x) := by
  simp [CorepresentableBy.extWithActionFreeZeroLinearEquiv, Ext.addEquiv₀_symm_apply]

variable {S : Type w} [CommRing S]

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
            simp only [AddEquiv.apply_symm_apply, RingHom.id_apply, ExtWithAction.toExt_smul,
              Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
              moduleScalarAction_comp_tensorLeftMk] }
      map_add' m₁ m₂ := LinearMap.ext fun _ ↦ (ExtWithAction.toExt _).injective <| by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.map_add,
          AddEquiv.apply_symm_apply, tensorLeftMk_add, Ext.mk₀_add, Ext.comp_add]
      map_smul' s m := LinearMap.ext fun _ ↦ (ExtWithAction.toExt _).injective <| by
        simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          ExtWithAction.toExt_smul, AddEquiv.apply_symm_apply, tensorLeftMk_smul,
          ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero] }

/-- Value of `extBaseChange` on a pure tensor `m ⊗ₜ x`. -/
@[simp]
theorem extBaseChange_tmul {M : Type w} [AddCommGroup M] [Module S M]
    {N : C ⥤ AddCommGrpCat.{w}} {Φ : C ⥤ ModuleCat.{w} S} {n : ℕ}
    (m : M) (x : ExtWithAction (moduleScalarAction Φ) N n) :
    ExtWithAction.toExt _ (extBaseChange.{t} M N Φ n (m ⊗ₜ[S] x)) =
      (ExtWithAction.toExt _ x).comp (Ext.mk₀ (tensorLeftMk m Φ)) (add_zero n) := by
  simp [extBaseChange]

/-- `extBaseChange` commutes with precomposition by an `Ext` class. -/
theorem extBaseChange_comp_lTensor_precompLinearMap (M : Type w) [AddCommGroup M] [Module S M]
    {N N' : C ⥤ AddCommGrpCat.{w}} {Φ : C ⥤ ModuleCat.{w} S} {m n n' : ℕ}
    (α : Ext N N' m) (h : m + n = n') :
    (extBaseChange.{t} M N Φ n').comp ((ExtWithAction.precompLinearMap _ α h).lTensor M) =
      (ExtWithAction.precompLinearMap _ α h).comp (extBaseChange.{t} M N' Φ n) := by
  refine TensorProduct.ext' fun x y ↦ (ExtWithAction.toExt _).injective ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, extBaseChange_tmul,
    ExtWithAction.toExt_precompLinearMap]
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

/-- Pointwise form of `extBaseChange_comp_lTensor_precompLinearMap`. -/
theorem extBaseChange_lTensor_precompLinearMap_apply (M : Type w) [AddCommGroup M] [Module S M]
    {N N' : C ⥤ AddCommGrpCat.{w}} {Φ : C ⥤ ModuleCat.{w} S} {m n n' : ℕ}
    (α : Ext N N' m) (h : m + n = n')
    (z : M ⊗[S] ExtWithAction (moduleScalarAction Φ) N' n) :
    extBaseChange.{t} M N Φ n' ((ExtWithAction.precompLinearMap _ α h).lTensor M z) =
      ExtWithAction.precompLinearMap _ α h (extBaseChange.{t} M N' Φ n z) :=
  DFunLike.congr_fun (extBaseChange_comp_lTensor_precompLinearMap.{t} M α h) z

/-- `extBaseChange` commutes with precomposition by an isomorphism of the source functors. This is
the `Ext.mk₀ e.hom` case of `extBaseChange_comp_lTensor_precompLinearMap`, stated with the
precomposition equivalences. -/
theorem extBaseChange_comp_lTensor_precompLinearEquiv (M : Type w) [AddCommGroup M] [Module S M]
    {N N' : C ⥤ AddCommGrpCat.{w}} {Φ : C ⥤ ModuleCat.{w} S} (e : N ≅ N') (n : ℕ) :
    (ExtWithAction.precompLinearEquiv (moduleScalarAction
        (Φ ⋙ tensorLeft (ModuleCat.of S M))) e n).toLinearMap.comp
        (extBaseChange.{t} M N' Φ n) =
      (extBaseChange.{t} M N Φ n).comp
        ((ExtWithAction.precompLinearEquiv (moduleScalarAction Φ) e n).lTensor M).toLinearMap := by
  refine TensorProduct.ext' fun m x ↦ (ExtWithAction.toExt _).injective ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.lTensor_tmul,
    ExtWithAction.toExt_precompLinearEquiv, extBaseChange_tmul]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- Pointwise form of `extBaseChange_comp_lTensor_precompLinearEquiv`. -/
theorem extBaseChange_lTensor_precompLinearEquiv_apply (M : Type w) [AddCommGroup M] [Module S M]
    {N N' : C ⥤ AddCommGrpCat.{w}} {Φ : C ⥤ ModuleCat.{w} S} (e : N ≅ N') (n : ℕ)
    (x : M ⊗[S] ExtWithAction (moduleScalarAction Φ) N' n) :
    ExtWithAction.precompLinearEquiv (moduleScalarAction (Φ ⋙ tensorLeft (ModuleCat.of S M))) e n
        (extBaseChange.{t} M N' Φ n x) =
      extBaseChange.{t} M N Φ n
        ((ExtWithAction.precompLinearEquiv (moduleScalarAction Φ) e n).lTensor M x) :=
  LinearMap.congr_fun (extBaseChange_comp_lTensor_precompLinearEquiv.{t} M e n) x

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

/-- Flat base change is preserved along isomorphisms of the source functor `N`. -/
theorem HasFlatBaseChange.of_iso {N N' : C ⥤ AddCommGrpCat.{w}} (e : N ≅ N')
    (h : HasFlatBaseChange.{t} N) : HasFlatBaseChange.{t} N' :=
  (hasFlatBaseChange_iff.{t} N').2 fun S _ M _ _ _ Φ n ↦
    (LinearEquiv.bijective_iff_of_comp_eq _ _
      (extBaseChange_comp_lTensor_precompLinearEquiv.{t} M e n)).1 (h.bijective S M Φ n)

/-- Isomorphic functors simultaneously have flat base change. -/
theorem hasFlatBaseChange_iff_of_iso {N N' : C ⥤ AddCommGrpCat.{w}} (e : N ≅ N') :
    HasFlatBaseChange.{t} N ↔ HasFlatBaseChange.{t} N' :=
  ⟨HasFlatBaseChange.of_iso e, HasFlatBaseChange.of_iso e.symm⟩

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
        Ext.mk₀_comp_mk₀, e.freeHomAddEquiv_symm_comp, tensorLeftMk_app_apply]
      -- `m ⊗ₜ[S] y` has type `M ⊗[S] Φ.obj A`, which is only defeq to
      -- `(Φ ⋙ tensorLeft (ModuleCat.of S M)).obj A`, so `simp` needs the functor specified.
      rw [e.toExt_extWithActionFreeZeroLinearEquiv (Φ ⋙ tensorLeft (ModuleCat.of S M))]
    exact (LinearEquiv.bijective_iff_of_comp_eq (e₁.lTensor M) (LinearEquiv.refl S _)
      (by simpa using hsq.symm)).2 e₂.bijective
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
