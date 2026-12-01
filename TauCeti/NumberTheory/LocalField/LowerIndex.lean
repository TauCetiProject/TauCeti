/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.Monogenic
public import TauCeti.NumberTheory.LocalField.RamificationGroup
public import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.RingTheory.DiscreteValuationRing.LowerIndex

/-!
# Lower indices in a coset of a Galois group

Let `M/K` be a finite Galois extension of nonarchimedean local fields with group `G`, and let
`L` be an intermediate field, normal over `K`, so that restriction `G → Gal(L/K)` identifies
`Gal(L/K)` with the quotient `G / H` by `H = Gal(M/L)`. Serre's lower index
`i_G(σ) = min_{x ∈ 𝒪[M]} v_M(σ x - x)` (`TauCeti.IsLocalRing.lowerIndex`) encodes the lower
ramification filtration, since `σ ∈ G_i ↔ i + 1 ≤ i_G(σ)`. This file proves how it behaves
under passage to the quotient:

`e(M/L) · i_{G/H}(σ') = ∑_{σ ↦ σ'} i_G(σ)`,

where `e(M/L)` is the ramification index of `M/L`. The identity is stated in `ℕ∞`, where it
holds for every `σ'`: at `σ' = 1` both sides are `⊤`. It is the input from which Herbrand's
theorem, the compatibility of the upper numbering with quotients, is derived.

For an arbitrary intermediate field `L`, the coset sum measures the displacement in `𝒪[M]`
of a generator of `𝒪[L]` as an `𝒪[K]`-algebra.

## Main results

* `TauCeti.LocalFieldsRamification.addVal_smul_sub_eq_sum_lowerIndex`: the coset sum for an
  generator of `𝒪[L]` as an `𝒪[K]`-algebra in an arbitrary intermediate field.
* `TauCeti.LocalFieldsRamification.lowerIndex_mul_restrictScalars_of_forall_le` and
  `TauCeti.LocalFieldsRamification.sum_lowerIndex_mul_restrictScalars_eq_sum_card`: the
  lower indices in a coset and their sum in terms of a maximizing representative.
* `TauCeti.LocalFieldsRamification.exists_forall_lowerIndex_mul_restrictScalars_le`: there is a
  representative of largest lower index in each coset.
* `TauCeti.LocalFieldsRamification.ramificationIndex_mul_lowerIndex_restrictNormal_eq_sum`: for
  `σ : Gal(M/K)`, `e(M/L) · i(σ|_L) = ∑_{τ ∈ Gal(M/L)} i(σ τ)`, the sum over the coset `σ H`.
* `TauCeti.LocalFieldsRamification.ramificationIndex_mul_lowerIndex_eq_sum`: for
  `σ' : Gal(L/K)`, `e(M/L) · i(σ') = ∑_{σ|_L = σ'} i(σ)`, the sum over the fibre of restriction.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §1, Proposition 3.
-/

public section
noncomputable section

open ValuativeRel
open TauCeti.IsLocalRing (lowerIndex lowerIndex_eq_addVal_of_adjoin_singleton_eq_top)

namespace TauCeti.LocalFieldsRamification

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [Normal K L]
  [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
  [Algebra K M] [ValuativeExtension K M] [Module.Finite K M] [IsGalois K M]
  [IsScalarTower K L M]

omit [Module.Finite K L] [Normal K L] [Module.Finite L M] [IsGalois K M] in
/-- For `σ : Gal(M/K)` and a generator `y` of `𝒪[L]` as an `𝒪[K]`-algebra, the normalized additive
valuation on `M` of `σ y - y` is the sum of the lower indices in `σ Gal(M/L)`. -/
theorem addVal_smul_sub_eq_sum_lowerIndex [IsGalois L M] {y : 𝒪[L]}
    (hy : Algebra.adjoin 𝒪[K] {y} = ⊤) (σ : M ≃ₐ[K] M) :
    IsDiscreteValuationRing.addVal 𝒪[M]
        (σ • algebraMap 𝒪[L] 𝒪[M] y - algebraMap 𝒪[L] 𝒪[M] y) =
      letI : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
      ∑ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) := by
  let _ : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
  let _ := TauCeti.isScalarTower_integerRing K L M
  obtain ⟨x, hx⟩ := TauCeti.exists_integerRing_adjoin_eq_top K M
  rw [← finsum_eq_sum_of_fintype]
  exact TauCeti.IsLocalRing.addVal_smul_sub_eq_finsum_lowerIndex_of_adjoin_eq_top hx hy σ
    (AlgEquiv.restrictScalars_smul_integerRing (K := K))

omit [ValuativeExtension K L] [Module.Finite K L] [Normal K L] [IsGalois K M] in
/-- If `σ` has the largest lower index in its coset `σ H`, `H = Gal(M/L)`, then
`i_G(σ τ) = min (i_H(τ), i_G(σ))` for every `τ ∈ H`. -/
theorem lowerIndex_mul_restrictScalars_of_forall_le (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) ≤ lowerIndex 𝒪[M] σ)
    (τ : M ≃ₐ[L] M) :
    lowerIndex 𝒪[M] (σ * τ.restrictScalars K) =
      min (lowerIndex 𝒪[M] τ) (lowerIndex 𝒪[M] σ) := by
  rw [← lowerIndex_restrictScalars (K := K) τ]
  exact TauCeti.IsLocalRing.lowerIndex_mul_eq_min_of_le (hσ τ)

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [Module.Finite K L] [Normal K L] [ValuativeExtension L M] [Module.Finite L M] [IsGalois K M] in
/-- Every coset `σ H` contains an element of largest lower index. -/
theorem exists_forall_lowerIndex_mul_restrictScalars_le (σ : M ≃ₐ[K] M) :
    ∃ τ₀ : M ≃ₐ[L] M, ∀ τ : M ≃ₐ[L] M,
      lowerIndex 𝒪[M] (σ * τ₀.restrictScalars K * τ.restrictScalars K) ≤
        lowerIndex 𝒪[M] (σ * τ₀.restrictScalars K) := by
  obtain ⟨_, ⟨τ₀, rfl⟩, hτ₀⟩ := Subgroup.exists_mem_forall_lowerIndex_mul_le
    (S := 𝒪[M]) (AlgEquiv.restrictScalarsHom K : (M ≃ₐ[L] M) →* (M ≃ₐ[K] M)).range σ
  refine ⟨τ₀, fun τ ↦ ?_⟩
  simpa only [AlgEquiv.restrictScalarsHom_apply] using hτ₀ _ ⟨τ, rfl⟩

omit [ValuativeExtension K L] [Module.Finite K L] [Normal K L]
  [Module.Finite L M] [IsGalois K M] in
/-- If `σ` maximizes the lower index in its coset and its index is `j`, the coset sum is
the sum of the orders of the first `j` lower ramification groups of `M/L`. -/
theorem sum_lowerIndex_mul_restrictScalars_eq_sum_card (σ : M ≃ₐ[K] M) {j : ℕ}
    (hj : lowerIndex 𝒪[M] σ = j)
    (hσ : ∀ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) ≤ lowerIndex 𝒪[M] σ) :
    letI : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
    (∑ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K)) =
      ∑ k ∈ Finset.range j, (Nat.card (lowerRamificationGroup L M k) : ℕ∞) := by
  let _ : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
  simp_rw [lowerIndex_mul_restrictScalars_of_forall_le σ hσ, hj, lowerRamificationGroup_def]
  exact TauCeti.IsLocalRing.sum_min_lowerIndex_natCast (G := M ≃ₐ[L] M) (S := 𝒪[M]) j

omit [IsGalois K M] in
/-- **Serre's quotient formula for the lower index**, over a coset. For an intermediate field
`L` of `M/K` normal over `K` and `σ : Gal(M/K)`,
`e(M/L) · i_{L/K}(σ|_L) = ∑_{τ ∈ Gal(M/L)} i_{M/K}(σ τ)`. -/
theorem ramificationIndex_mul_lowerIndex_restrictNormal_eq_sum [IsGalois L M]
    (σ : M ≃ₐ[K] M) :
    (ramificationIndex L M : ℕ∞) * lowerIndex 𝒪[L] (σ.restrictNormal L) =
      ∑ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) := by
  obtain ⟨y, hy⟩ := TauCeti.exists_integerRing_adjoin_eq_top K L
  rw [lowerIndex_eq_addVal_of_adjoin_singleton_eq_top hy, ← nsmul_eq_mul, ← addVal_algebraMap,
    map_sub, ← AlgEquiv.smul_algebraMap_integerRing]
  exact addVal_smul_sub_eq_sum_lowerIndex hy σ

open scoped Classical in
/-- **Serre's quotient formula for the lower index**. For an intermediate field `L` of `M/K`
normal over `K` and `σ' : Gal(L/K)`, `e(M/L) · i_{L/K}(σ') = ∑_{σ|_L = σ'} i_{M/K}(σ)`, the sum
running over the automorphisms of `M/K` restricting to `σ'`. -/
theorem ramificationIndex_mul_lowerIndex_eq_sum (σ' : L ≃ₐ[K] L) :
    (ramificationIndex L M : ℕ∞) * lowerIndex 𝒪[L] σ' =
      ∑ σ : M ≃ₐ[K] M with σ.restrictNormal L = σ', lowerIndex 𝒪[M] σ := by
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨σ₀, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := M) σ'
  have hmul (ρ₁ ρ₂ : M ≃ₐ[K] M) :
      (ρ₁ * ρ₂).restrictNormal L = ρ₁.restrictNormal L * ρ₂.restrictNormal L :=
    map_mul (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L) ρ₁ ρ₂
  -- Rewrite only the left side to leave the fibre sum unchanged.
  conv_lhs => rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M,
    ramificationIndex_mul_lowerIndex_restrictNormal_eq_sum]
  refine Finset.sum_nbij (fun τ ↦ σ₀ * τ.restrictScalars K) (fun τ _ ↦ ?_) (fun τ₁ _ τ₂ _ h ↦ ?_)
    (fun σ hσ ↦ ?_) fun _ _ ↦ rfl
  · rw [Finset.mem_filter, hmul,
      (AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one K L M
        (τ.restrictScalars K)).1 ⟨τ, rfl⟩, mul_one]
    exact ⟨Finset.mem_univ _, rfl⟩
  · exact AlgEquiv.restrictScalars_injective K (mul_left_cancel h)
  · have hσ' : (σ₀⁻¹ * σ).restrictNormal L = 1 := by
      rw [hmul, (Finset.mem_filter.1 hσ).2,
        AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M, ← hmul, inv_mul_cancel]
      exact map_one (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)
    obtain ⟨τ, hτ⟩ :=
      (AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one K L M (σ₀⁻¹ * σ)).2 hσ'
    have hτ' : τ.restrictScalars K = σ₀⁻¹ * σ := by
      simpa only [AlgEquiv.restrictScalarsHom_apply] using hτ
    exact ⟨τ, Finset.mem_univ _, by
      -- Expose the function supplied to `sum_nbij` before rewriting its value.
      change σ₀ * τ.restrictScalars K = σ
      rw [hτ', mul_inv_cancel_left]⟩

end TauCeti.LocalFieldsRamification
