/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.PeriodMap
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Basic
import TauCeti.Algebra.Module.LinearMap.WeightTransfer

/-!
# Period-map lifts and semilinear naturality for weighted Ext comparisons

Given a `K`-linear period map `extPeriodMapLinearMap` (`Comparison/PeriodMap.lean`), a `k`-linear
comparison `extComparisonBaseChangeLinearMap` into the same `K`-module cohomology, a `k`-linear
restriction-to-pairs comparison `extComparisonLinearMap`, and a weighted Ext comparison
`weightedExtComparison` (`Total/Weighted/Basic.lean`), this file combines them with
`LinearMap.existsUnique_apply_eq_smul_of_bijective_intertwine` and `LinearMap.semilinearCompSymm`
(`Algebra/Module/LinearMap/WeightTransfer.lean`) to lift weighted comparison classes to period-map
vectors with transferred operator weights and semilinear naturality along source pullbacks.

## Main definitions

* `CategoryTheory.Functor.extComparisonBaseChangeLinearMap`: the `k`-linear upgrade of
  `extComparison φ β α n` from `k`-module coefficients `G₀` to `K`-module coefficients `Ψ` over
  a `k`-algebra `K`.

## Main results

* `CategoryTheory.Functor.toExt_extComparisonBaseChangeLinearMap`,
  `CategoryTheory.Functor.extComparisonBaseChangeLinearMap_natural`,
  `CategoryTheory.Functor.bijective_extComparisonBaseChangeLinearMap_iff`: evaluation, naturality,
  and bijectivity of `extComparisonBaseChangeLinearMap`.
* `CategoryTheory.Functor.exists_weight_and_semilinear_of_weightedExtComparison`: given a weighted
  comparison class `weightedExtComparison φ_H β_H κ π α_HY h q x` whose restriction-to-pairs
  preimage `ξ` transforms with weight `c g` under a family of twists `g : G`, and a bijective
  equivariant period map `J_Y = extPeriodMapLinearMap`, there exist a vector `v` in
  `K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eY (q + h • d)` and an `ε`-semilinear map
  `Θ : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eW (q + h • d) →ₛₗ[ε]
    ExtWithAction (moduleScalarAction S_pair) N'_W (q + h • d)` such that `v` has weight
  `algebraMap k K (c g)` for every `g : G` and `Θ` intertwines pullback of `v` with pullback of
  `weightedExtComparison` for every compatible tuple of source morphisms.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/PeriodMap.lean` (`New.Variety.exists_hasHodgeTateWeight`).
-/

public section

open CategoryTheory Abelian MonoidalCategory TensorProduct TauCeti.Abelian

namespace CategoryTheory.Functor

universe t t' t₀ t_B t_H u u' u₀ u_B u_H v v' v₀ v_B v_H w

section BaseChangeComparison

variable {C₀ : Type u₀} [Category.{v₀} C₀] {C : Type u} [Category.{v} C]
  [HasExt.{t₀} (C₀ ⥤ AddCommGrpCat.{w})] [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
  {k K : Type w} [CommRing k] [CommRing K] [Algebra k K]
  {φ : C ⥤ C₀} {G₀ : C₀ ⥤ ModuleCat.{w} k} {Ψ : C ⥤ ModuleCat.{w} K}

/-- The `k`-linear comparison map `Extⁿ(N₀, G₀) →ₗ[k] Extⁿ(N, Ψ)` induced by a coefficient map
`β : φ ⋙ G₀ ⋙ forget₂ _ _ ⟶ Ψ ⋙ forget₂ _ _` intertwining `k`-scalar multiplication on `G₀` with
`algebraMap k K`-scalar multiplication on `Ψ`. -/
noncomputable def extComparisonBaseChangeLinearMap
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    {N₀ : C₀ ⥤ AddCommGrpCat.{w}} {N : C ⥤ AddCommGrpCat.{w}}
    (α : N ⟶ φ ⋙ N₀) (n : ℕ)
    [Module k (ExtWithAction (moduleScalarAction Ψ) N n)]
    [IsScalarTower k K (ExtWithAction (moduleScalarAction Ψ) N n)] :
    ExtWithAction (moduleScalarAction G₀) N₀ n →ₗ[k]
      ExtWithAction (moduleScalarAction Ψ) N n where
  toFun x := (ExtWithAction.toExt (moduleScalarAction Ψ)).symm
    (extComparison φ β α n (ExtWithAction.toExt (moduleScalarAction G₀) x))
  map_add' x y := by simp only [_root_.map_add]
  map_smul' a x := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul K a ((ExtWithAction.toExt (moduleScalarAction Ψ)).symm _),
      ExtWithAction.smul_toExt_symm, ExtWithAction.toExt_smul,
      extComparison_comp_mk₀ φ (hβ a) α]

@[simp]
theorem toExt_extComparisonBaseChangeLinearMap
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    {N₀ : C₀ ⥤ AddCommGrpCat.{w}} {N : C ⥤ AddCommGrpCat.{w}}
    (α : N ⟶ φ ⋙ N₀) (n : ℕ)
    [Module k (ExtWithAction (moduleScalarAction Ψ) N n)]
    [IsScalarTower k K (ExtWithAction (moduleScalarAction Ψ) N n)]
    (x : ExtWithAction (moduleScalarAction G₀) N₀ n) :
    ExtWithAction.toExt _ (extComparisonBaseChangeLinearMap β hβ α n x) =
      extComparison φ β α n (ExtWithAction.toExt _ x) :=
  (ExtWithAction.toExt _).apply_symm_apply _

/-- Naturality of `extComparisonBaseChangeLinearMap` in the source functors. -/
theorem extComparisonBaseChangeLinearMap_natural
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    {N₀₁ N₀₂ : C₀ ⥤ AddCommGrpCat.{w}} {N₁ N₂ : C ⥤ AddCommGrpCat.{w}}
    {f₀ : N₀₂ ⟶ N₀₁} {f : N₂ ⟶ N₁} {α₁ : N₁ ⟶ φ ⋙ N₀₁} {α₂ : N₂ ⟶ φ ⋙ N₀₂}
    (h : f ≫ α₁ = α₂ ≫ φ.whiskerLeft f₀) (n : ℕ)
    [Module k (ExtWithAction (moduleScalarAction Ψ) N₁ n)]
    [IsScalarTower k K (ExtWithAction (moduleScalarAction Ψ) N₁ n)]
    [Module k (ExtWithAction (moduleScalarAction Ψ) N₂ n)]
    [IsScalarTower k K (ExtWithAction (moduleScalarAction Ψ) N₂ n)]
    (x : ExtWithAction (moduleScalarAction G₀) N₀₁ n) :
    extComparisonBaseChangeLinearMap β hβ α₂ n
        (ExtWithAction.precompLinearMap _ (Ext.mk₀ f₀) (zero_add n) x) =
      ExtWithAction.precompLinearMap _ (Ext.mk₀ f) (zero_add n)
        (extComparisonBaseChangeLinearMap β hβ α₁ n x) := by
  apply (ExtWithAction.toExt (moduleScalarAction Ψ)).injective
  rw [toExt_extComparisonBaseChangeLinearMap, ExtWithAction.toExt_precompLinearMap,
    ExtWithAction.toExt_precompLinearMap, toExt_extComparisonBaseChangeLinearMap]
  exact (mk₀_comp_extComparison φ β h (ExtWithAction.toExt _ x)).symm

/-- `extComparisonBaseChangeLinearMap` is bijective iff the underlying `extComparison` is. -/
theorem bijective_extComparisonBaseChangeLinearMap_iff
    (β : φ ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ : ∀ a : k, φ.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β =
      β ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    {N₀ : C₀ ⥤ AddCommGrpCat.{w}} {N : C ⥤ AddCommGrpCat.{w}}
    (α : N ⟶ φ ⋙ N₀) (n : ℕ)
    [Module k (ExtWithAction (moduleScalarAction Ψ) N n)]
    [IsScalarTower k K (ExtWithAction (moduleScalarAction Ψ) N n)] :
    Function.Bijective (extComparisonBaseChangeLinearMap β hβ α n) ↔
      Function.Bijective (extComparison φ β α n) := by
  have hcomp :
      ⇑(ExtWithAction.toExt (moduleScalarAction Ψ)) ∘
        ⇑(extComparisonBaseChangeLinearMap β hβ α n) =
      ⇑(extComparison φ β α n) ∘
        ⇑(ExtWithAction.toExt (moduleScalarAction G₀)) :=
    funext (toExt_extComparisonBaseChangeLinearMap β hβ α n)
  rw [← (ExtWithAction.toExt (moduleScalarAction Ψ)).bijective.of_comp_iff', hcomp,
    (ExtWithAction.toExt (moduleScalarAction G₀)).bijective.of_comp_iff]

end BaseChangeComparison

section WeightedPeriodLift

variable {C_e : Type u} [Category.{v} C_e] {C₀ : Type u₀} [Category.{v₀} C₀]
  {C_B : Type u_B} [Category.{v_B} C_B]
  {C_H : Type u_H} [Category.{v_H} C_H] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C_e ⥤ AddCommGrpCat.{w})] [HasExt.{t₀} (C₀ ⥤ AddCommGrpCat.{w})]
  [HasExt.{t_B} (C_B ⥤ AddCommGrpCat.{w})]
  [HasExt.{t_H} (C_H ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {R₀ S k K : Type w} [CommSemiring R₀] [CommRing S] [CommRing k] [CommRing K]
  [Algebra R₀ K] [Algebra S K] [Algebra k K]
  {φ_J : C_B ⥤ C_e} {φ_B : C_B ⥤ C₀} {Φ : C_e ⥤ ModuleCat.{w} S} {Ψ : C_B ⥤ ModuleCat.{w} K}
  {G₀ : C₀ ⥤ ModuleCat.{w} k}
  {φ_H : C' ⥤ C_H} {F : C_H ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}
  {S_pair : C' ⥤ ModuleCat.{w} k} {ψ : C' ⥤ C₀}

/-- **Period-map lift with weight transfer and semilinear naturality for weighted Ext comparisons.**
Given:
* a `K`-linear period map `J = extPeriodMapLinearMap γ_J hγ_J` from `K ⊗[S] Ext(N_e, Φ)` to
  `Ext(N_B, Ψ)` that is bijective at `Y` and equivariant under a family `g : G`,
* a `k`-linear comparison `B = extComparisonBaseChangeLinearMap β_B hβ_B` from `Ext(N₀, G₀)` to
  `Ext(N_B, Ψ)` that is bijective at `W` and commutes with the `G`-twists at `Y`,
* a `k`-linear restriction-to-pairs comparison `r = extComparisonLinearMap γ_pair` from
  `Ext(N₀, G₀)` to `Ext(N', S_pair)` that is bijective at `Y`,
* a weighted comparison class `weightedExtComparison φ_H β_H κ π α_HY h q x` whose preimage
  `ξ` under `r_Y` transforms with scalar weight `c g : k` under `g : G`, and
* a ring homomorphism `ε : R₀ →+* k` compatible with the `K`-algebra structures,

there exist a vector `v : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eY (q + h • d)` and an
`ε`-semilinear map `Θ : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eW (q + h • d) →ₛₗ[ε]
  ExtWithAction (moduleScalarAction S_pair) N'_W (q + h • d)` such that:
1. `v` has weight `algebraMap k K (c g)` under `σ g ⊗ (ρ g)^*` for every `g : G`;
2. for every compatible tuple of source pullback morphisms `(u_e, u_B, u₀, u_H, u')`, `Θ` maps the
   pullback of `v` along `u_e` to the pullback of `weightedExtComparison φ_H β_H κ π α_HY h q x`
   along `u_H`. -/
theorem exists_weight_and_semilinear_of_weightedExtComparison
    (γ_J : φ_J ⋙ (Φ ⋙ MonoidalCategory.tensorLeft (ModuleCat.of S K)) ⋙
      forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w} ⟶ moduleCoeff Ψ)
    (hγ_J : ∀ (a b : K),
      φ_J.whiskerLeft (tensorLeftMk (a * b) Φ) ≫ γ_J =
        φ_J.whiskerLeft (tensorLeftMk b Φ) ≫ γ_J ≫ (moduleScalarAction Ψ a).asHom)
    (β_B : φ_B ⋙ moduleCoeff G₀ ⟶ moduleCoeff Ψ)
    (hβ_B : ∀ a : k, φ_B.whiskerLeft (moduleScalarAction G₀ a).asHom ≫ β_B =
      β_B ≫ (moduleScalarAction Ψ (algebraMap k K a)).asHom)
    (γ_pair : ψ ⋙ G₀ ⟶ S_pair)
    (β_H : φ_H ⋙ F ⟶ F') {d : ℕ} (κ : Ext.{t'} F' F' d) (π : F' ⟶ moduleCoeff S_pair)
    {N_eY N_eW : C_e ⥤ AddCommGrpCat.{w}} {N_BY N_BW : C_B ⥤ AddCommGrpCat.{w}}
    {N₀Y N₀W : C₀ ⥤ AddCommGrpCat.{w}} {N_HY N_HW : C_H ⥤ AddCommGrpCat.{w}}
    {N'_Y N'_W : C' ⥤ AddCommGrpCat.{w}}
    (α_JY : N_BY ⟶ φ_J ⋙ N_eY) (α_JW : N_BW ⟶ φ_J ⋙ N_eW)
    (α_BY : N_BY ⟶ φ_B ⋙ N₀Y) (α_BW : N_BW ⟶ φ_B ⋙ N₀W)
    (δ_Y : N'_Y ⟶ ψ ⋙ N₀Y) (δ_W : N'_W ⟶ ψ ⋙ N₀W)
    (α_HY : N'_Y ⟶ φ_H ⋙ N_HY) (α_HW : N'_W ⟶ φ_H ⋙ N_HW)
    {h q : ℕ}
    [Module k (ExtWithAction (moduleScalarAction Ψ) N_BY (q + h • d))]
    [IsScalarTower k K (ExtWithAction (moduleScalarAction Ψ) N_BY (q + h • d))]
    [Module k (ExtWithAction (moduleScalarAction Ψ) N_BW (q + h • d))]
    [IsScalarTower k K (ExtWithAction (moduleScalarAction Ψ) N_BW (q + h • d))]
    (hJ_bij : Function.Bijective (extPeriodMapLinearMap γ_J hγ_J α_JY (q + h • d)))
    (hB_bij : Function.Bijective (extComparisonBaseChangeLinearMap β_B hβ_B α_BW (q + h • d)))
    (hr_bij : Function.Bijective (extComparison ψ (moduleCoeffMap γ_pair) δ_Y (q + h • d)))
    (ε : R₀ →+* k) (hε : ∀ z : R₀, algebraMap k K (ε z) = algebraMap R₀ K z)
    {G : Type*} (σ : G → (K →ₗ[S] K)) (ρ : G → (N_eY ⟶ N_eY))
    (τ : G → (C_B ⥤ C_B)) (η : ∀ g, τ g ⋙ φ_J ⟶ φ_J)
    (β_tw : ∀ g, τ g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (δ_tw : ∀ g, N_BY ⟶ τ g ⋙ N_BY)
    (hcoeff : ∀ g (a : K),
      whiskerRight (η g) (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) ≫
        φ_J.whiskerLeft (tensorLeftMk (σ g a) Φ) ≫ γ_J =
      (τ g).whiskerLeft (φ_J.whiskerLeft (tensorLeftMk a Φ) ≫ γ_J) ≫ β_tw g)
    (hpt : ∀ g, α_JY ≫ φ_J.whiskerLeft (ρ g) =
      δ_tw g ≫ (τ g).whiskerLeft α_JY ≫ whiskerRight (η g) N_eY)
    (τ_H : G → ExtWithAction (moduleScalarAction G₀) N₀Y (q + h • d) →
      ExtWithAction (moduleScalarAction G₀) N₀Y (q + h • d))
    (hB_tw : ∀ g ξ,
      ExtWithAction.toExt _ (extComparisonBaseChangeLinearMap β_B hβ_B α_BY (q + h • d)
        (τ_H g ξ)) =
      extComparison (τ g) (β_tw g) (δ_tw g) (q + h • d)
        (ExtWithAction.toExt _ (extComparisonBaseChangeLinearMap β_B hβ_B α_BY (q + h • d) ξ)))
    (c : G → k) (x : Ext.{t_H} N_HY F q)
    (hξ_tw : ∀ ξ : ExtWithAction (moduleScalarAction G₀) N₀Y (q + h • d),
      weightedExtComparison φ_H β_H κ π α_HY h q x =
        totalExtComparison ψ (moduleCoeffMap γ_pair) δ_Y
          (DirectSum.of _ (q + h • d) (ExtWithAction.toExt _ ξ)) →
      ∀ g : G, τ_H g ξ = c g • ξ) :
    ∃ (v : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eY (q + h • d))
      (Θ : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eW (q + h • d) →ₛₗ[ε]
        ExtWithAction (moduleScalarAction S_pair) N'_W (q + h • d)),
      (∀ g : G,
        TensorProduct.map (σ g) (ExtWithAction.precompLinearMap _ (Ext.mk₀ (ρ g)) (zero_add _)) v =
          algebraMap k K (c g) • v) ∧
      (∀ (u_e : N_eW ⟶ N_eY) (u_B : N_BW ⟶ N_BY) (u₀ : N₀W ⟶ N₀Y)
          (u_H : N_HW ⟶ N_HY) (u' : N'_W ⟶ N'_Y),
        u_B ≫ α_JY = α_JW ≫ φ_J.whiskerLeft u_e →
        u_B ≫ α_BY = α_BW ≫ φ_B.whiskerLeft u₀ →
        u' ≫ δ_Y = δ_W ≫ ψ.whiskerLeft u₀ →
        u' ≫ α_HY = α_HW ≫ φ_H.whiskerLeft u_H →
        DirectSum.of _ (q + h • d) (ExtWithAction.toExt _
          (Θ (LinearMap.lTensor K
            (ExtWithAction.precompLinearMap _ (Ext.mk₀ u_e) (zero_add _)) v))) =
          weightedExtComparison φ_H β_H κ π α_HW h q ((Ext.mk₀ u_H).comp x (zero_add q))) := by
  let J_Y := extPeriodMapLinearMap γ_J hγ_J α_JY (q + h • d)
  let J_W := extPeriodMapLinearMap γ_J hγ_J α_JW (q + h • d)
  let B_Y := extComparisonBaseChangeLinearMap β_B hβ_B α_BY (q + h • d)
  let B_W := LinearEquiv.ofBijective
    (extComparisonBaseChangeLinearMap β_B hβ_B α_BW (q + h • d)) hB_bij
  let r_Y := extComparisonLinearMap γ_pair δ_Y (q + h • d)
  let r_W := extComparisonLinearMap γ_pair δ_W (q + h • d)
  obtain ⟨ξ₀, hξ₀, -⟩ := existsUnique_weightedExtComparison_eq_totalExtComparison_of_bijective
    φ_H β_H κ π α_HY ψ (moduleCoeffMap γ_pair) δ_Y h q hr_bij x
  let ξ : ExtWithAction (moduleScalarAction G₀) N₀Y (q + h • d) := (ExtWithAction.toExt _).symm ξ₀
  have hξ_eq : weightedExtComparison φ_H β_H κ π α_HY h q x =
      totalExtComparison ψ (moduleCoeffMap γ_pair) δ_Y
        (DirectSum.of _ (q + h • d) (ExtWithAction.toExt _ ξ)) := by
    simpa only [ξ, AddEquiv.apply_symm_apply] using hξ₀
  obtain ⟨v, ⟨hv, hv_wt⟩, -⟩ := J_Y.existsUnique_apply_eq_smul_of_bijective_intertwine hJ_bij B_Y
    (fun g ↦ TensorProduct.map (σ g)
      (ExtWithAction.precompLinearMap _ (Ext.mk₀ (ρ g)) (zero_add (q + h • d))))
    (fun g z ↦ (ExtWithAction.toExt _).symm
      (extComparison (τ g) (β_tw g) (δ_tw g) (q + h • d) (ExtWithAction.toExt _ z)))
    τ_H c ξ
    (fun g m ↦ (ExtWithAction.toExt _).injective (by
      rw [AddEquiv.apply_symm_apply]
      exact extPeriodMapLinearMap_equivariant γ_J hγ_J α_JY (q + h • d) (σ g) (ρ g) (τ g) (η g)
        (β_tw g) (δ_tw g) (hcoeff g) (hpt g) m))
    (fun g ↦ (ExtWithAction.toExt _).injective (by rw [AddEquiv.apply_symm_apply]; exact hB_tw g ξ))
    (hξ_tw ξ hξ_eq)
  refine ⟨v, J_W.semilinearCompSymm B_W r_W ε hε, hv_wt,
    fun u_e u_B u₀ u_H u' hJ_nat hB_nat hr_nat hH_nat ↦ ?_⟩
  have hΘ_eq := J_W.semilinearCompSymm_apply_eq B_W r_W ε hε J_Y B_Y r_Y
    (LinearMap.lTensor K (ExtWithAction.precompLinearMap _ (Ext.mk₀ u_e) (zero_add _)))
    (ExtWithAction.precompLinearMap _ (Ext.mk₀ u_B) (zero_add _))
    (ExtWithAction.precompLinearMap _ (Ext.mk₀ u₀) (zero_add _))
    (ExtWithAction.precompLinearMap _ (Ext.mk₀ u') (zero_add _)) v ξ hv
    (extPeriodMapLinearMap_natural γ_J hγ_J hJ_nat (q + h • d) v)
    (extComparisonBaseChangeLinearMap_natural β_B hβ_B hB_nat (q + h • d) ξ)
    ((ExtWithAction.toExt _).injective (by
      simp only [r_W, r_Y, extComparisonLinearMap_apply, ExtWithAction.toExt_precompLinearMap]
      exact (mk₀_comp_extComparison ψ (moduleCoeffMap γ_pair) hr_nat _).symm))
  rw [hΘ_eq, ExtWithAction.toExt_precompLinearMap, extComparisonLinearMap_apply,
    ← TotalExt.comp_of_of (Ext.mk₀ u') _ (zero_add _), ← totalExtComparison_of, ← hξ_eq,
    mk₀_comp_weightedExtComparison φ_H β_H κ π hH_nat h q x]

end WeightedPeriodLift

end CategoryTheory.Functor
