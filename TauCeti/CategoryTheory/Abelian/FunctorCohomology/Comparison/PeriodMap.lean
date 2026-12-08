/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison

/-!
# Naturality, equivariance, and bijectivity of period maps on functor cohomology

Given categories `C` and `C'`, a functor `φ : C' ⥤ C`, a module-valued coefficient functor
`Φ : C ⥤ ModuleCat S` over a commutative ring `S`, an `S`-module `M`, a target coefficient functor
`Ψ : C' ⥤ AddCommGrpCat`, a comparison map
`γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S M)) ⋙ forget₂ _ _ ⟶ Ψ`, and a morphism
of source functors `α : N' ⟶ φ ⋙ N`, composing `extBaseChange M N Φ n` with
`extComparison φ γ α n` yields the additive *period map*

`extPeriodMap γ α n : M ⊗[S] ExtWithAction (moduleScalarAction Φ) N n →+ Ext N' Ψ n`.

When `M = K` is a commutative `S`-algebra, `Ψ : C' ⥤ ModuleCat K`, and `γ` is `K`-linear on the
left tensor factor, this upgrades to a `K`-linear map
`extPeriodMapLinearMap : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N n →ₗ[K]
  ExtWithAction (moduleScalarAction Ψ) N' n`.

## Main definitions

* `CategoryTheory.Functor.extPeriodMap`: the additive period map
  `M ⊗[S] ExtWithAction (moduleScalarAction Φ) N n →+ Ext N' Ψ n`.
* `CategoryTheory.Functor.extPeriodMapLinearMap`: the `K`-linear upgrade for a commutative
  `S`-algebra `K` and `K`-module coefficients `Ψ : C' ⥤ ModuleCat K`.

## Main results

* `CategoryTheory.Functor.extPeriodMap_tmul`: on a pure tensor `m ⊗ₜ[S] x`, `extPeriodMap γ α n`
  equals `extComparison φ (φ.whiskerLeft (tensorLeftMk m Φ) ≫ γ) α n (ExtWithAction.toExt _ x)`.
* `CategoryTheory.Functor.extPeriodMap_natural`: naturality of `extPeriodMap` in `(N, N')` along a
  commuting square `f' ≫ α₁ = α₂ ≫ φ.whiskerLeft f`.
* `CategoryTheory.Functor.extPeriodMap_equivariant`: equivariance of `extPeriodMap` with respect
  to an `S`-linear map `σ : M →ₗ[S] M`, a source endomorphism `ρ : N ⟶ N`, an endofunctor
  `τ : C' ⥤ C'` with natural transformation `η : τ ⋙ φ ⟶ φ`, a coefficient map `β : τ ⋙ Ψ ⟶ Ψ`,
  and a point identification `δ : N' ⟶ τ ⋙ N'`.
* `CategoryTheory.Functor.extPeriodMap_bijective`: bijectivity of `extPeriodMap` from bijectivity
  of `extBaseChange` and `extComparison`.
* `CategoryTheory.Functor.extComparison_tensorLeftMk_mul`: scalar compatibility of `extComparison`
  when `γ` is `K`-linear in the first tensor factor.
* `CategoryTheory.Functor.toExt_extPeriodMapLinearMap`,
  `CategoryTheory.Functor.extPeriodMapLinearMap_natural`,
  `CategoryTheory.Functor.extPeriodMapLinearMap_equivariant`,
  `CategoryTheory.Functor.extPeriodMapLinearMap_bijective`: compatibility, naturality,
  equivariance, and bijectivity of the `K`-linear period map.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/PeriodMap.lean` (`New.Variety.IsPadicPeriodMap`,
`New.Variety.exists_period_map`).
-/

public section

open CategoryTheory Abelian MonoidalCategory TensorProduct TauCeti.Abelian

namespace CategoryTheory.Functor

universe t t' u u' v v' w

section Additive

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {S : Type w} [CommRing S] {M : Type w} [AddCommGroup M] [Module S M]
  {φ : C' ⥤ C} {Φ : C ⥤ ModuleCat.{w} S} {Ψ : C' ⥤ AddCommGrpCat.{w}}

/-- The period map `M ⊗[S] Extⁿ(N, Φ) →+ Extⁿ(N', Ψ)` obtained by composing base change
`extBaseChange M N Φ n` with the comparison map `extComparison φ γ α n`. -/
noncomputable def extPeriodMap
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S M)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶ Ψ)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ) :
    M ⊗[S] ExtWithAction (moduleScalarAction Φ) N n →+ Ext.{t'} N' Ψ n :=
  (extComparison.{t, t'} φ γ α n).comp
    ((ExtWithAction.toExt _).toAddMonoidHom.comp (extBaseChange.{t} M N Φ n).toAddMonoidHom)

/-- On a pure tensor `m ⊗ₜ[S] x`, `extPeriodMap γ α n` is the comparison map along
`φ.whiskerLeft (tensorLeftMk m Φ) ≫ γ`. -/
@[simp]
theorem extPeriodMap_tmul
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S M)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶ Ψ)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ) (m : M) (x : ExtWithAction (moduleScalarAction Φ) N n) :
    extPeriodMap.{t, t'} γ α n (m ⊗ₜ[S] x) =
      extComparison.{t, t'} φ (φ.whiskerLeft (tensorLeftMk m Φ) ≫ γ) α n
        (ExtWithAction.toExt _ x) := by
  simp only [extPeriodMap, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    AddEquiv.coe_toAddMonoidHom, extBaseChange_tmul]
  exact (extComparison_comp_mk₀ φ (γ' := 𝟙 Ψ) (by simp) α (ExtWithAction.toExt _ x)).trans
    (Ext.comp_mk₀_id _)

/-- Naturality of `extPeriodMap` in the source functors: if `f' ≫ α₁ = α₂ ≫ φ.whiskerLeft f`,
then `extPeriodMap` commutes with `1 ⊗ f^*` and `(f')^*`. -/
theorem extPeriodMap_natural
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S M)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶ Ψ)
    {N₁ N₂ : C ⥤ AddCommGrpCat.{w}} {N'₁ N'₂ : C' ⥤ AddCommGrpCat.{w}}
    {f : N₂ ⟶ N₁} {f' : N'₂ ⟶ N'₁} {α₁ : N'₁ ⟶ φ ⋙ N₁} {α₂ : N'₂ ⟶ φ ⋙ N₂}
    (h : f' ≫ α₁ = α₂ ≫ φ.whiskerLeft f) (n : ℕ)
    (z : M ⊗[S] ExtWithAction (moduleScalarAction Φ) N₁ n) :
    extPeriodMap.{t, t'} γ α₂ n
        (LinearMap.lTensor M (ExtWithAction.precompLinearMap _ (Ext.mk₀ f) (zero_add n)) z) =
      (Ext.mk₀ f').comp (extPeriodMap.{t, t'} γ α₁ n z) (zero_add n) := by
  simp only [extPeriodMap, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    AddEquiv.coe_toAddMonoidHom, extBaseChange_lTensor_precompLinearMap_apply,
    ExtWithAction.toExt_precompLinearMap]
  exact (mk₀_comp_extComparison φ γ h _).symm

/-- Equivariance of `extPeriodMap`: given an `S`-linear endomorphism `σ : M →ₗ[S] M`, a source
endomorphism `ρ : N ⟶ N`, an endofunctor `τ : C' ⥤ C'` with `η : τ ⋙ φ ⟶ φ`, a coefficient map
`β : τ ⋙ Ψ ⟶ Ψ`, and `δ : N' ⟶ τ ⋙ N'` compatible on coefficients (on each `m : M`) and on
points (`α ≫ φ.whiskerLeft ρ = δ ≫ τ.whiskerLeft α ≫ whiskerRight η N`), `extPeriodMap`
intertwines `σ ⊗ ρ^*` with `extComparison τ β δ n`. -/
theorem extPeriodMap_equivariant
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S M)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶ Ψ)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    (σ : M →ₗ[S] M) (ρ : N ⟶ N)
    (τ : C' ⥤ C') (η : τ ⋙ φ ⟶ φ) (β : τ ⋙ Ψ ⟶ Ψ) (δ : N' ⟶ τ ⋙ N')
    (hcoeff : ∀ m : M,
      whiskerRight η (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) ≫
        φ.whiskerLeft (tensorLeftMk (σ m) Φ) ≫ γ =
      τ.whiskerLeft (φ.whiskerLeft (tensorLeftMk m Φ) ≫ γ) ≫ β)
    (hpt : α ≫ φ.whiskerLeft ρ = δ ≫ τ.whiskerLeft α ≫ whiskerRight η N)
    (z : M ⊗[S] ExtWithAction (moduleScalarAction Φ) N n) :
    extPeriodMap.{t, t'} γ α n
        (TensorProduct.map σ (ExtWithAction.precompLinearMap _ (Ext.mk₀ ρ) (zero_add n)) z) =
      extComparison.{t', t'} τ β δ n (extPeriodMap.{t, t'} γ α n z) := by
  refine TensorProduct.inductionOn z (fun m x ↦ ?_) fun x y hx hy ↦ by simp [hx, hy]
  simp only [TensorProduct.map_tmul, extPeriodMap_tmul, ExtWithAction.toExt_precompLinearMap]
  rw [extComparison_extComparison, ← hcoeff m, extComparison_whiskerRight_comp]
  have hsq : 𝟙 N' ≫ (δ ≫ τ.whiskerLeft α) ≫ whiskerRight η N = α ≫ φ.whiskerLeft ρ := by
    simp [Category.assoc, hpt]
  exact (mk₀_comp_extComparison φ (φ.whiskerLeft (tensorLeftMk (σ m) Φ) ≫ γ) hsq
    (ExtWithAction.toExt _ x)).symm.trans (Ext.mk₀_id_comp _)

/-- `extPeriodMap γ α n` is bijective whenever both `extBaseChange M N Φ n` and
`extComparison φ γ α n` are bijective. -/
theorem extPeriodMap_bijective
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S M)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶ Ψ)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    (hbase : Function.Bijective (extBaseChange.{t} M N Φ n))
    (hcmp : Function.Bijective (extComparison.{t, t'} φ γ α n)) :
    Function.Bijective (extPeriodMap.{t, t'} γ α n) :=
  hcmp.comp ((ExtWithAction.toExt _).bijective.comp hbase)

end Additive

section Linear

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {S K : Type w} [CommRing S] [CommRing K] [Algebra S K]
  {φ : C' ⥤ C} {Φ : C ⥤ ModuleCat.{w} S} {Ψ : C' ⥤ ModuleCat.{w} K}

/-- When `γ` is `K`-linear in the first tensor factor, multiplying the scalar `a : K` by `k : K`
in `φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ` postcomposes the induced comparison map with the action
of `k` on `Ψ`. -/
theorem extComparison_tensorLeftMk_mul
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      Ψ ⋙ forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})
    (hγ : ∀ (k a : K),
      φ.whiskerLeft (tensorLeftMk (k * a) Φ) ≫ γ =
        φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ ≫ (moduleScalarAction Ψ k).asHom)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ) (k a : K)
    (y : Ext.{t} N (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) n) :
    extComparison.{t, t'} φ (φ.whiskerLeft (tensorLeftMk (k * a) Φ) ≫ γ) α n y =
      (extComparison.{t, t'} φ (φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ) α n y).comp
        (Ext.mk₀ (moduleScalarAction Ψ k).asHom) (add_zero n) := by
  have h := extComparison_comp_mk₀.{t, t'} φ
    (β := φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ)
    (β' := φ.whiskerLeft (tensorLeftMk (k * a) Φ) ≫ γ)
    (γ := 𝟙 (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}))
    (γ' := (moduleScalarAction Ψ k).asHom)
    (by simpa [Category.assoc] using hγ k a) α y
  simpa [Ext.comp_mk₀_id] using h

/-- The `K`-linear period map `K ⊗[S] Extⁿ(N, Φ) →ₗ[K] Extⁿ(N', Ψ)` when `K` is a commutative
`S`-algebra, `Ψ` takes values in `K`-modules, and `γ` is `K`-linear in the first tensor factor. -/
noncomputable def extPeriodMapLinearMap
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      Ψ ⋙ forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})
    (hγ : ∀ (k a : K),
      φ.whiskerLeft (tensorLeftMk (k * a) Φ) ≫ γ =
        φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ ≫ (moduleScalarAction Ψ k).asHom)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ) :
    K ⊗[S] ExtWithAction (moduleScalarAction Φ) N n →ₗ[K]
      ExtWithAction (moduleScalarAction Ψ) N' n where
  toFun z := (ExtWithAction.toExt _).symm (extPeriodMap.{t, t'} γ α n z)
  map_add' x y := by simp
  map_smul' k z := by
    refine TensorProduct.inductionOn z (fun a x ↦ ?_) fun x y hx hy ↦ by
      simp [smul_add, hx, hy]
    apply (ExtWithAction.toExt _).injective
    simp only [RingHom.id_apply, AddEquiv.apply_symm_apply, smul_tmul', smul_eq_mul,
      extPeriodMap_tmul, ExtWithAction.toExt_smul,
      extComparison_tensorLeftMk_mul γ hγ α n k a]

/-- Under `ExtWithAction.toExt`, the `K`-linear period map `extPeriodMapLinearMap γ hγ α n` agrees
with the additive period map `extPeriodMap γ α n`. -/
@[simp]
theorem toExt_extPeriodMapLinearMap
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      Ψ ⋙ forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})
    (hγ : ∀ (k a : K),
      φ.whiskerLeft (tensorLeftMk (k * a) Φ) ≫ γ =
        φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ ≫ (moduleScalarAction Ψ k).asHom)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    (z : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N n) :
    ExtWithAction.toExt _ (extPeriodMapLinearMap.{t, t'} γ hγ α n z) =
      extPeriodMap.{t, t'} γ α n z := by
  simp [extPeriodMapLinearMap]

/-- Naturality of the `K`-linear period map `extPeriodMapLinearMap` in the source functors: if
`f' ≫ α₁ = α₂ ≫ φ.whiskerLeft f`, then `extPeriodMapLinearMap` commutes with `1 ⊗ f^*` and
`(f')^*`. -/
theorem extPeriodMapLinearMap_natural
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      Ψ ⋙ forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})
    (hγ : ∀ (k a : K),
      φ.whiskerLeft (tensorLeftMk (k * a) Φ) ≫ γ =
        φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ ≫ (moduleScalarAction Ψ k).asHom)
    {N₁ N₂ : C ⥤ AddCommGrpCat.{w}} {N'₁ N'₂ : C' ⥤ AddCommGrpCat.{w}}
    {f : N₂ ⟶ N₁} {f' : N'₂ ⟶ N'₁} {α₁ : N'₁ ⟶ φ ⋙ N₁} {α₂ : N'₂ ⟶ φ ⋙ N₂}
    (h : f' ≫ α₁ = α₂ ≫ φ.whiskerLeft f) (n : ℕ)
    (z : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N₁ n) :
    extPeriodMapLinearMap.{t, t'} γ hγ α₂ n
        (LinearMap.lTensor K (ExtWithAction.precompLinearMap _ (Ext.mk₀ f) (zero_add n)) z) =
      ExtWithAction.precompLinearMap _ (Ext.mk₀ f') (zero_add n)
        (extPeriodMapLinearMap.{t, t'} γ hγ α₁ n z) := by
  apply (ExtWithAction.toExt _).injective
  simp only [toExt_extPeriodMapLinearMap, ExtWithAction.toExt_precompLinearMap]
  exact extPeriodMap_natural γ h n z

/-- Equivariance of the `K`-linear period map `extPeriodMapLinearMap`, read through
`ExtWithAction.toExt`: it intertwines `σ ⊗ ρ^*` with `extComparison τ β δ n`. -/
theorem extPeriodMapLinearMap_equivariant
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      Ψ ⋙ forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})
    (hγ : ∀ (k a : K),
      φ.whiskerLeft (tensorLeftMk (k * a) Φ) ≫ γ =
        φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ ≫ (moduleScalarAction Ψ k).asHom)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    (σ : K →ₗ[S] K) (ρ : N ⟶ N)
    (τ : C' ⥤ C') (η : τ ⋙ φ ⟶ φ)
    (β : τ ⋙ Ψ ⋙ forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w} ⟶
      Ψ ⋙ forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})
    (δ : N' ⟶ τ ⋙ N')
    (hcoeff : ∀ a : K,
      whiskerRight η (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) ≫
        φ.whiskerLeft (tensorLeftMk (σ a) Φ) ≫ γ =
      τ.whiskerLeft (φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ) ≫ β)
    (hpt : α ≫ φ.whiskerLeft ρ = δ ≫ τ.whiskerLeft α ≫ whiskerRight η N)
    (z : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N n) :
    ExtWithAction.toExt _ (extPeriodMapLinearMap.{t, t'} γ hγ α n
        (TensorProduct.map σ (ExtWithAction.precompLinearMap _ (Ext.mk₀ ρ) (zero_add n)) z)) =
      extComparison.{t', t'} τ β δ n
        (ExtWithAction.toExt _ (extPeriodMapLinearMap.{t, t'} γ hγ α n z)) := by
  simp only [toExt_extPeriodMapLinearMap]
  exact extPeriodMap_equivariant γ α n σ ρ τ η β δ hcoeff hpt z

/-- `extPeriodMapLinearMap` is bijective whenever `extBaseChange` and `extComparison` are. -/
theorem extPeriodMapLinearMap_bijective
    (γ : φ ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶
      Ψ ⋙ forget₂ (ModuleCat.{w} K) AddCommGrpCat.{w})
    (hγ : ∀ (k a : K),
      φ.whiskerLeft (tensorLeftMk (k * a) Φ) ≫ γ =
        φ.whiskerLeft (tensorLeftMk a Φ) ≫ γ ≫ (moduleScalarAction Ψ k).asHom)
    {N : C ⥤ AddCommGrpCat.{w}} {N' : C' ⥤ AddCommGrpCat.{w}}
    (α : N' ⟶ φ ⋙ N) (n : ℕ)
    (hbase : Function.Bijective (extBaseChange.{t} K N Φ n))
    (hcmp : Function.Bijective (extComparison.{t, t'} φ γ α n)) :
    Function.Bijective (extPeriodMapLinearMap.{t, t'} γ hγ α n) :=
  (ExtWithAction.toExt _).symm.bijective.comp (extPeriodMap_bijective γ α n hbase hcmp)

end Linear

end CategoryTheory.Functor
