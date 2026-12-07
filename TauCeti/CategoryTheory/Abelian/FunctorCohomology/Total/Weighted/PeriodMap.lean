/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LinearMap.WeightTransfer
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.PeriodMap
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Weighted.Basic

/-!
# Period-map lifts and semilinear naturality for weighted Ext comparisons

Given a `K`-linear period map `extPeriodMapLinearMap` (`Comparison/PeriodMap.lean`), a `k`-linear
comparison `extComparisonAlgebraLinearMap` (`Comparison.lean`) into the same `K`-module cohomology,
a `k`-linear restriction-to-pairs comparison `extComparisonLinearMap`, and a weighted Ext
comparison `weightedExtComparison` (`Total/Weighted/Basic.lean`), this file combines them with
`LinearMap.existsUnique_apply_eq_smul_of_bijective_intertwine` and `LinearMap.semilinearCompSymm`
(`Algebra/Module/LinearMap/WeightTransfer.lean`) to lift weighted comparison classes uniquely to
period-map vectors with transferred operator weights and explicit semilinear naturality along
source pullbacks.

## Main results

* `CategoryTheory.Functor.existsUnique_weight_and_semilinear_of_weightedExtComparison`: given a
  weighted comparison class `weightedExtComparison φ_H β_H κ π α_HY h q x` whose
  restriction-to-pairs preimage `ξ` transforms with weight `c g` under a family `g : G`, and a
  bijective equivariant period map `J_Y = extPeriodMapLinearMap`, there is a unique vector `v` in
  `K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eY (q + h • d)` satisfying `J_Y v = B_Y ξ`
  (where `ξ` is the unique preimage of the weighted class under `r_Y`); moreover, `v` has weight
  `algebraMap k K (c g)` for every `g : G`, and the concrete `ε`-semilinear composite
  `Θ = J_W.semilinearCompSymm B_W r_W ε hε` maps the pullback of `v` along `u_e` to
  `weightedExtComparison φ_H β_H κ π α_HW h q` applied to the pullback of `x` along `u_H`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/HodgeTate/PeriodMap.lean` (`New.Variety.exists_hasHodgeTateWeight`).
-/

public section

open CategoryTheory Abelian MonoidalCategory TensorProduct TauCeti.Abelian

namespace CategoryTheory.Functor

universe t t' t₀ t_B t_H u u' u₀ u_B u_H v v' v₀ v_B v_H w

section WeightedPeriodLift

variable {C_e : Type u} [Category.{v} C_e] {C₀ : Type u₀} [Category.{v₀} C₀]
  {C_B : Type u_B} [Category.{v_B} C_B]
  {C_H : Type u_H} [Category.{v_H} C_H] {C' : Type u'} [Category.{v'} C']
  [HasExt.{t} (C_e ⥤ AddCommGrpCat.{w})] [HasExt.{t₀} (C₀ ⥤ AddCommGrpCat.{w})]
  [HasExt.{t_B} (C_B ⥤ AddCommGrpCat.{w})]
  [HasExt.{t_H} (C_H ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
  {R₀ : Type*} [CommSemiring R₀]
  {S k K : Type w} [CommRing S] [CommRing k] [CommRing K]
  [Algebra R₀ K] [Algebra S K] [Algebra k K]
  {φ_J : C_B ⥤ C_e} {φ_B : C_B ⥤ C₀} {Φ : C_e ⥤ ModuleCat.{w} S} {Ψ : C_B ⥤ ModuleCat.{w} K}
  {G₀ : C₀ ⥤ ModuleCat.{w} k}
  {φ_H : C' ⥤ C_H} {F : C_H ⥤ AddCommGrpCat.{w}} {F' : C' ⥤ AddCommGrpCat.{w}}
  {S_pair : C' ⥤ ModuleCat.{w} k} {ψ : C' ⥤ C₀}

/-- **Unique period-map lift with weight transfer and semilinear naturality for weighted Ext
comparisons.** Given:
* a `K`-linear period map `J = extPeriodMapLinearMap γ_J hγ_J` from `K ⊗[S] Ext(N_e, Φ)` to
  `Ext(N_B, Ψ)` that is bijective at `Y` and equivariant under a family `g : G`,
* a `k`-linear comparison `B = extComparisonAlgebraLinearMap β_B hβ_B` from `Ext(N₀, G₀)` to
  `Ext(N_B, Ψ)` that is bijective at `W` and commutes with the `G`-twists at `Y`,
* a `k`-linear restriction-to-pairs comparison `r = extComparisonLinearMap γ_pair` from
  `Ext(N₀, G₀)` to `Ext(N', S_pair)` that is bijective at `Y`,
* a weighted comparison class `weightedExtComparison φ_H β_H κ π α_HY h q x` whose preimage
  `ξ` under `r_Y` transforms with scalar weight `c g : k` under `g : G`, and
* a ring homomorphism `ε : R₀ →+* k` compatible with the `K`-algebra structures,

there exists a unique vector `v : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eY (q + h • d)`
satisfying:
1. `J_Y v = B_Y ξ` for the unique preimage `ξ` of `weightedExtComparison φ_H β_H κ π α_HY h q x`
   under `r_Y`;
2. `v` has weight `algebraMap k K (c g)` under `σ g ⊗ (ρ g)^*` for every `g : G`;
3. for every compatible tuple of source pullback morphisms `(u_e, u_B, u₀, u_H, u')`, the
   `ε`-semilinear composite `Θ = J_W.semilinearCompSymm B_W r_W ε hε` maps the pullback of `v`
   along `u_e` to `weightedExtComparison φ_H β_H κ π α_HW h q` applied to the pullback of `x`
   along `u_H`. By `mk₀_comp_weightedExtComparison`, this equals the pullback of the weighted
   class along `u'`. -/
theorem existsUnique_weight_and_semilinear_of_weightedExtComparison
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
    (hB_bij : Function.Bijective (extComparisonAlgebraLinearMap β_B hβ_B α_BW (q + h • d)))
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
      ExtWithAction.toExt _ (extComparisonAlgebraLinearMap β_B hβ_B α_BY (q + h • d) (τ_H g ξ)) =
      extComparison (τ g) (β_tw g) (δ_tw g) (q + h • d)
        (ExtWithAction.toExt _ (extComparisonAlgebraLinearMap β_B hβ_B α_BY (q + h • d) ξ)))
    (c : G → k) (x : Ext.{t_H} N_HY F q)
    (hξ_tw : ∀ ξ : ExtWithAction (moduleScalarAction G₀) N₀Y (q + h • d),
      weightedExtComparison φ_H β_H κ π α_HY h q x =
        totalExtComparison ψ (moduleCoeffMap γ_pair) δ_Y
          (DirectSum.of _ (q + h • d) (ExtWithAction.toExt _ ξ)) →
      ∀ g : G, τ_H g ξ = c g • ξ) :
    ∃! v : K ⊗[S] ExtWithAction (moduleScalarAction Φ) N_eY (q + h • d),
      (∃ ξ : ExtWithAction (moduleScalarAction G₀) N₀Y (q + h • d),
        weightedExtComparison φ_H β_H κ π α_HY h q x =
          totalExtComparison ψ (moduleCoeffMap γ_pair) δ_Y
            (DirectSum.of _ (q + h • d) (ExtWithAction.toExt _ ξ)) ∧
        extPeriodMapLinearMap γ_J hγ_J α_JY (q + h • d) v =
          extComparisonAlgebraLinearMap β_B hβ_B α_BY (q + h • d) ξ) ∧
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
          ((extPeriodMapLinearMap γ_J hγ_J α_JW (q + h • d)).semilinearCompSymm
            (LinearEquiv.ofBijective
              (extComparisonAlgebraLinearMap β_B hβ_B α_BW (q + h • d)) hB_bij)
            (extComparisonLinearMap γ_pair δ_W (q + h • d)) ε hε
            (LinearMap.lTensor K
              (ExtWithAction.precompLinearMap _ (Ext.mk₀ u_e) (zero_add _)) v))) =
          weightedExtComparison φ_H β_H κ π α_HW h q ((Ext.mk₀ u_H).comp x (zero_add q))) := by
  let J_Y := extPeriodMapLinearMap γ_J hγ_J α_JY (q + h • d)
  let J_W := extPeriodMapLinearMap γ_J hγ_J α_JW (q + h • d)
  let B_Y := extComparisonAlgebraLinearMap β_B hβ_B α_BY (q + h • d)
  let B_W := LinearEquiv.ofBijective
    (extComparisonAlgebraLinearMap β_B hβ_B α_BW (q + h • d)) hB_bij
  let r_Y := extComparisonLinearMap γ_pair δ_Y (q + h • d)
  let r_W := extComparisonLinearMap γ_pair δ_W (q + h • d)
  obtain ⟨ξ₀, hξ₀, hξ₀_uniq⟩ :=
    existsUnique_weightedExtComparison_eq_totalExtComparison_of_bijective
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
  refine ⟨v, ⟨⟨ξ, hξ_eq, hv⟩, hv_wt, fun u_e u_B u₀ u_H u' hJ_nat hB_nat hr_nat hH_nat ↦ ?_⟩, ?_⟩
  · have hΘ_eq := J_W.semilinearCompSymm_apply_eq B_W r_W ε hε J_Y B_Y r_Y
      (LinearMap.lTensor K (ExtWithAction.precompLinearMap _ (Ext.mk₀ u_e) (zero_add _)))
      (ExtWithAction.precompLinearMap _ (Ext.mk₀ u_B) (zero_add _))
      (ExtWithAction.precompLinearMap _ (Ext.mk₀ u₀) (zero_add _))
      (ExtWithAction.precompLinearMap _ (Ext.mk₀ u') (zero_add _)) v ξ hv
      (extPeriodMapLinearMap_natural γ_J hγ_J hJ_nat (q + h • d) v)
      (extComparisonAlgebraLinearMap_natural β_B hβ_B hB_nat (q + h • d) ξ)
      ((ExtWithAction.toExt _).injective (by
        simp only [r_W, r_Y, extComparisonLinearMap_apply, ExtWithAction.toExt_precompLinearMap]
        exact (mk₀_comp_extComparison ψ (moduleCoeffMap γ_pair) hr_nat _).symm))
    rw [hΘ_eq, ExtWithAction.toExt_precompLinearMap, extComparisonLinearMap_apply,
      ← TotalExt.comp_of_of (Ext.mk₀ u') _ (zero_add _), ← totalExtComparison_of, ← hξ_eq,
      mk₀_comp_weightedExtComparison φ_H β_H κ π hH_nat h q x]
  · rintro w ⟨⟨ξ', hξ', hw⟩, -, -⟩
    have hξ'_eq : ξ' = ξ := (ExtWithAction.toExt _).injective
      ((hξ₀_uniq _ hξ').trans (AddEquiv.apply_symm_apply _ _).symm)
    exact hJ_bij.injective (hw.trans (hξ'_eq ▸ hv.symm))

end WeightedPeriodLift

end CategoryTheory.Functor
