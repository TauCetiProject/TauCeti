/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaDictionary
import Mathlib.GroupTheory.IndexNSmul
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

/-!
# Sublattice indices and character orthogonality for the standard lattice

Let `E` be a CM field with CM type `Φ` and Weil data `W = (j, α, υ)`, and let `n` be a finite set.
In `ThetaDictionary.lean`, `𝔞₀ⁿ = W.idealLattice n` is the lattice of rational vectors whose finite
image `α⁻¹ γ` is integral, and `ψ₀((α⁻¹ γ)* (α⁻¹ y))` is a self-dual pairing on `Eⁿ` with dual
sublattices `star δ • 𝔞₀ⁿ` and `δ⁻¹ • 𝔞₀ⁿ` (`TauCeti.WeilData.mem_star_smul_idealLattice_iff`).

Let `δ ∈ E` be integral at every finite place with `δ * star δ = N ∈ ℕ` and set
`r = #(InfinitePlace E × n)`.

* **Sublattice inclusions and product of indices.** Multiplication by any finite-integral `δ` maps
  `𝔞₀ⁿ` into itself, giving `star δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ ≤ δ⁻¹ • 𝔞₀ⁿ` (for `δ ≠ 0`). Multiplication by `δ`
  carries `star δ • 𝔞₀ⁿ ≤ δ⁻¹ • 𝔞₀ⁿ` to `N • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`, whose index is `N ^ (2 r)` because the
  real image of `𝔞₀ⁿ` is a full lattice in `ℂ^{Φ × n}`.
* **Character orthogonality and quotient orders.** For any finite systems of representatives `y` of
  `δ⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ` and `γ` of `𝔞₀ⁿ / star δ • 𝔞₀ⁿ`, character orthogonality of `ψ₀` via
  `AddChar.quotientLift` equates their cardinalities, so `[𝔞₀ⁿ : star δ • 𝔞₀ⁿ] = N ^ r` and (for
  `N ≠ 0`) `[δ⁻¹ 𝔞₀ⁿ : 𝔞₀ⁿ] = N ^ r`.

## Main results

* `TauCeti.WeilData.smul_idealLattice_le`, `TauCeti.WeilData.star_smul_idealLattice_le`,
  `TauCeti.WeilData.idealLattice_le_inv_smul_idealLattice`: `δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`, `star δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`,
  and `𝔞₀ⁿ ≤ δ⁻¹ • 𝔞₀ⁿ`.
* `TauCeti.WeilData.relIndex_map_nsmul_idealLattice`: `[𝔞₀ⁿ : N • 𝔞₀ⁿ] = N ^ (2 r)`.
* `TauCeti.WeilData.relIndex_star_smul_mul_relIndex_inv_smul_idealLattice`:
  `[𝔞₀ⁿ : star δ • 𝔞₀ⁿ] * [δ⁻¹ 𝔞₀ⁿ : 𝔞₀ⁿ] = N ^ (2 r)`.
* `TauCeti.WeilData.sum_selfDualAddChar_inv_smul`,
  `TauCeti.WeilData.sum_selfDualAddChar_star_smul`: character orthogonality on the dual quotients.
* `TauCeti.WeilData.card_eq_card_of_bijective_quotient_idealLattice`: finite systems of
  representatives of `δ⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ` and `𝔞₀ⁿ / star δ • 𝔞₀ⁿ` have the same cardinality.
* `TauCeti.WeilData.relIndex_idealLattice_inv_smul`,
  `TauCeti.WeilData.relIndex_star_smul_idealLattice`: both quotients have order `N ^ r`.

## Provenance

Adapted from `New.star_smul_idealLattice_le`, `New.idealLattice_le_inv_smul`,
`New.relIndex_map_nsmul_idealLattice`, `New.relIndex_mul_relIndex_idealLattice`,
`New.sum_ratPhase_inv_smul`, `New.sum_ratPhase_star_smul`,
`New.card_representatives_inv_smul_eq_card_star_smul`, and `New.card_representatives_idealLattice`
in `grh/src/Lib/Weil/Construction/FourierInversion.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Systems of representatives are phrased directly as
bijections onto `QuotientAddGroup` and character orthogonality reuses `AddChar.quotientLift` and
`AddChar.sum_eq_ite`.

## References

* D. Mumford, *Tata Lectures on Theta I*, Progress in Mathematics 28, Birkhäuser, 1983.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Complex Module
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate Pointwise
open TauCeti.GlobalNumberFields

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Sublattice inclusions and indices -/

section Index

/-- For `δ ∈ E` integral at every finite place, `δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`. -/
theorem smul_idealLattice_le {δ : E}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) :
    δ • W.idealLattice n ≤ W.idealLattice n := by
  intro x hx
  obtain ⟨γ, hγ, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  rw [W.mem_idealLattice, W.finImage_smul, mem_piIntegralAdeles]
  intro i
  rw [Pi.smul_apply, smul_eq_mul]
  exact mul_mem hδ (mem_piIntegralAdeles.1 (W.mem_idealLattice.1 hγ) i)

/-- For `δ ∈ E` integral at every finite place, `star δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`. -/
theorem star_smul_idealLattice_le {δ : E}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) :
    star δ • W.idealLattice n ≤ W.idealLattice n :=
  W.smul_idealLattice_le <| by
    rwa [algebraMap_star_comm, NumberField.IsCMField.star_mem_integralAdeles_iff]

/-- For a nonzero `δ ∈ E` integral at every finite place, `𝔞₀ⁿ ≤ δ⁻¹ • 𝔞₀ⁿ`. -/
theorem idealLattice_le_inv_smul_idealLattice {δ : E}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hδ_ne : δ ≠ 0) :
    W.idealLattice n ≤ δ⁻¹ • W.idealLattice n := by
  intro γ hγ
  rw [← inv_smul_smul₀ hδ_ne γ]
  exact Submodule.smul_mem_pointwise_smul _ _ _
    (W.smul_idealLattice_le hδ (Submodule.smul_mem_pointwise_smul γ δ _ hγ))

/-- The index of `N • 𝔞₀ⁿ` in `𝔞₀ⁿ` is `N ^ (2 * #(InfinitePlace E × n))`. -/
theorem relIndex_map_nsmul_idealLattice (N : ℕ) :
    ((W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom N)).relIndex
      (W.idealLattice n).toAddSubgroup = N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  have h_rank : Module.finrank ℤ (W.realLattice n) = 2 * Fintype.card (InfinitePlace E × n) := by
    rw [ZLattice.rank ℝ (W.realLattice n), finrank_real_of_complex,
      Module.finrank_fintype_fun_eq_card]
  have h_lattice : (W.realLattice n).toAddSubgroup =
      (W.idealLattice n).toAddSubgroup.map W.realImage := by
    ext x; simp [W.mem_realLattice]
  have h_real : ((W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom N)).map W.realImage =
      (W.realLattice n).toAddSubgroup.map (nsmulAddMonoidHom N) := by
    ext x; simp [h_lattice, -nsmul_eq_mul, map_nsmul]
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ W.realImage_injective, h_real, ← h_lattice,
    AddSubgroup.relIndex, AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range]
  -- `(W.realLattice n).toAddSubgroup` and `W.realLattice n` have the same underlying subtype.
  change (nsmulAddMonoidHom (α := W.realLattice n) N).range.index = _
  rw [AddSubgroup.index_range_nsmul, h_rank]

/-- For `δ ∈ E` integral at every finite place with `δ * star δ = N`, the product of the
indices `[𝔞₀ⁿ : star δ • 𝔞₀ⁿ]` and `[δ⁻¹ • 𝔞₀ⁿ : 𝔞₀ⁿ]` is `N ^ (2 * #(InfinitePlace E × n))`. -/
theorem relIndex_star_smul_mul_relIndex_inv_smul_idealLattice {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N) :
    (star δ • W.idealLattice n).toAddSubgroup.relIndex (W.idealLattice n).toAddSubgroup *
      (W.idealLattice n).toAddSubgroup.relIndex (δ⁻¹ • W.idealLattice n).toAddSubgroup =
        N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  rcases eq_or_ne N 0 with rfl | hN_ne
  · have hδ0 : δ = 0 := by simpa using hN
    subst hδ0
    have hbot : (W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom 0) = ⊥ := by
      ext x
      simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, nsmulAddMonoidHom_apply,
        zero_nsmul, AddSubgroup.mem_bot]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, zero_mem _, h.symm⟩⟩
    rw [star_zero, _root_.inv_zero, zero_smul, Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup,
      AddSubgroup.relIndex_bot_right, mul_one, ← hbot, W.relIndex_map_nsmul_idealLattice 0]
  · have hδ_ne : δ ≠ 0 := fun h ↦ hN_ne (by simpa [h] using hN.symm)
    have h_small : (star δ • W.idealLattice n).toAddSubgroup.map
        (DistribSMul.toAddMonoidHom (n → E) δ) =
        (W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom N) := by
      ext x
      simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
        Submodule.mem_smul_pointwise_iff_exists, DistribSMul.toAddMonoidHom_apply,
        nsmulAddMonoidHom_apply]
      exact ⟨fun ⟨_, ⟨γ, hγ, rfl⟩, h⟩ ↦
          ⟨γ, hγ, by rw [← h, smul_smul, hN, Nat.cast_smul_eq_nsmul]⟩,
        fun ⟨γ, hγ, h⟩ ↦
          ⟨star δ • γ, ⟨γ, hγ, rfl⟩, by rw [← h, smul_smul, hN, Nat.cast_smul_eq_nsmul]⟩⟩
    have h_big : (δ⁻¹ • W.idealLattice n).toAddSubgroup.map
        (DistribSMul.toAddMonoidHom (n → E) δ) = (W.idealLattice n).toAddSubgroup := by
      ext x
      simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
        Submodule.mem_smul_pointwise_iff_exists, DistribSMul.toAddMonoidHom_apply]
      exact ⟨fun ⟨_, ⟨γ, hγ, rfl⟩, h⟩ ↦ by rwa [← h, smul_inv_smul₀ hδ_ne],
        fun hx ↦ ⟨δ⁻¹ • x, ⟨x, hx, rfl⟩, smul_inv_smul₀ hδ_ne x⟩⟩
    rw [AddSubgroup.relIndex_mul_relIndex _ _ _
        ((Submodule.toAddSubgroup_le _ _).2 (W.star_smul_idealLattice_le hδ))
        ((Submodule.toAddSubgroup_le _ _).2 (W.idealLattice_le_inv_smul_idealLattice hδ hδ_ne)),
      ← AddSubgroup.relIndex_map_map_of_injective (f := DistribSMul.toAddMonoidHom (n → E) δ)
        _ _ (smul_right_injective _ hδ_ne),
      h_small, h_big, W.relIndex_map_nsmul_idealLattice N]

/-! ### Character orthogonality on the dual quotients -/

/-- For `δ ≠ 0` and `x ∈ 𝔞₀ⁿ`, the sum of `ψ₀((α⁻¹ x)* (α⁻¹ y_i))` over any finite system of
representatives `y` of `δ⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ` is `#Y` if `x ∈ star δ • 𝔞₀ⁿ`, and `0` otherwise. -/
theorem sum_selfDualAddChar_inv_smul {δ : E} (hδ_ne : δ ≠ 0)
    {Y : Type*} [Fintype Y] {y : Y → (δ⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {x : n → E} (hx : x ∈ W.idealLattice n) [Decidable (x ∈ star δ • W.idealLattice n)] :
    ∑ i : Y, (W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage (y i : n → E)) : ℂ) =
      if x ∈ star δ • W.idealLattice n then (Fintype.card Y : ℂ) else 0 := by
  classical
  let H := (W.idealLattice n).toAddSubgroup.addSubgroupOf (δ⁻¹ • W.idealLattice n).toAddSubgroup
  let : Fintype ((δ⁻¹ • W.idealLattice n).toAddSubgroup ⧸ H) := Fintype.ofBijective _ hy
  let ψ₀ : AddChar (δ⁻¹ • W.idealLattice n).toAddSubgroup ℂ :=
    { toFun := fun v ↦ (W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage (v : n → E)) : ℂ)
      map_zero_eq_one' := by simp [W.finImage_zero]
      map_add_eq_mul' := fun u v ↦ by
        simp only [AddSubgroup.coe_add, W.finImage_add, dotProduct_add, AddChar.map_add_eq_mul,
          Circle.coe_mul] }
  have hψ₀ (v : (δ⁻¹ • W.idealLattice n).toAddSubgroup) :
      ψ₀ v = (W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage (v : n → E)) : ℂ) := rfl
  have hH : ∀ v ∈ H, ψ₀ v = 1 := fun v hv ↦ by
    rw [hψ₀, W.mem_idealLattice_iff_forall_selfDualAddChar.1 hx v hv, Circle.coe_one]
  have hsum : ∑ i : Y, ψ₀ (y i) = ∑ q, ψ₀.quotientLift H hH q :=
    Fintype.sum_bijective _ hy _ _ fun i ↦ (AddChar.quotientLift_mk ψ₀ H hH (y i)).symm
  have hiff : ψ₀ = 0 ↔ x ∈ star δ • W.idealLattice n := by
    rw [AddChar.eq_zero_iff, W.mem_star_smul_idealLattice_iff hδ_ne]
    exact ⟨fun hv u hu ↦ Circle.ext ((hψ₀ ⟨u, hu⟩).symm.trans (hv ⟨u, hu⟩)),
      fun hv ⟨u, hu⟩ ↦ by rw [hψ₀, hv u hu, Circle.coe_one]⟩
  simp only [← hψ₀, hsum, AddChar.sum_eq_ite, AddChar.quotientLift_eq_zero_iff, hiff]
  rw [Fintype.card_of_bijective hy]

/-- For `x ∈ δ⁻¹ • 𝔞₀ⁿ`, the sum of `ψ₀((α⁻¹ γ_j)* (α⁻¹ x))` over any finite system of
representatives `γ` of `𝔞₀ⁿ / star δ • 𝔞₀ⁿ` is `#Γ` if `x ∈ 𝔞₀ⁿ`, and `0` otherwise. -/
theorem sum_selfDualAddChar_star_smul {δ : E}
    {Γ : Type*} [Fintype Γ] {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ))
    {x : n → E} (hx : x ∈ δ⁻¹ • W.idealLattice n) [Decidable (x ∈ W.idealLattice n)] :
    ∑ j : Γ, (W.selfDualAddChar (star (W.finImage (γ j : n → E)) ⬝ᵥ W.finImage x) : ℂ) =
      if x ∈ W.idealLattice n then (Fintype.card Γ : ℂ) else 0 := by
  rcases eq_or_ne δ 0 with rfl | hδ_ne
  · obtain ⟨u, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    simp [W.finImage_zero]
  · classical
    let H :=
      (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf (W.idealLattice n).toAddSubgroup
    let : Fintype ((W.idealLattice n).toAddSubgroup ⧸ H) := Fintype.ofBijective _ hγ
    let ψ₀ : AddChar (W.idealLattice n).toAddSubgroup ℂ :=
      { toFun := fun v ↦ (W.selfDualAddChar (star (W.finImage (v : n → E)) ⬝ᵥ W.finImage x) : ℂ)
        map_zero_eq_one' := by simp [W.finImage_zero]
        map_add_eq_mul' := fun u v ↦ by
          simp only [AddSubgroup.coe_add, W.finImage_add, star_add, add_dotProduct,
            AddChar.map_add_eq_mul, Circle.coe_mul] }
    have hψ₀ (v : (W.idealLattice n).toAddSubgroup) :
        ψ₀ v = (W.selfDualAddChar (star (W.finImage (v : n → E)) ⬝ᵥ W.finImage x) : ℂ) := rfl
    have hH : ∀ v ∈ H, ψ₀ v = 1 := fun v hv ↦ by
      rw [hψ₀, (W.mem_star_smul_idealLattice_iff hδ_ne).1 (AddSubgroup.mem_addSubgroupOf.1 hv) x hx,
        Circle.coe_one]
    have hsum : ∑ j : Γ, ψ₀ (γ j) = ∑ q, ψ₀.quotientLift H hH q :=
      Fintype.sum_bijective _ hγ _ _ fun j ↦ (AddChar.quotientLift_mk ψ₀ H hH (γ j)).symm
    have hswap (v : n → E) : W.selfDualAddChar (star (W.finImage v) ⬝ᵥ W.finImage x) =
        (W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage v))⁻¹ := by
      rw [W.selfDualAddChar_star_finImage_dotProduct, W.selfDualAddChar_star_finImage_dotProduct,
        ← Circle.exp_neg, ContinuousLinearMap.riemannForm_swap _ (W.realImage v), mul_neg, neg_neg]
    have hiff : ψ₀ = 0 ↔ x ∈ W.idealLattice n := by
      rw [AddChar.eq_zero_iff, W.mem_idealLattice_iff_forall_selfDualAddChar]
      exact ⟨fun hv u hu ↦
          inv_eq_one.1 (hswap u ▸ Circle.ext ((hψ₀ ⟨u, hu⟩).symm.trans (hv ⟨u, hu⟩))),
        fun hv ⟨u, hu⟩ ↦ by rw [hψ₀, hswap, hv u hu, inv_one, Circle.coe_one]⟩
    simp only [← hψ₀, hsum, AddChar.sum_eq_ite, AddChar.quotientLift_eq_zero_iff, hiff]
    rw [Fintype.card_of_bijective hγ]

private theorem card_eq_card_of_bijective_quotient_idealLattice_zero
    {Y Γ : Type*} [Fintype Y] [Fintype Γ]
    {y : Y → ((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          ((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star (0 : E) • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ)) :
    Fintype.card Y = Fintype.card Γ := by
  have h0 : ((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup = ⊥ := by
    rw [_root_.inv_zero, zero_smul, Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup]
  have hstar0 : (star (0 : E) • W.idealLattice n).toAddSubgroup = ⊥ := by
    rw [star_zero, zero_smul, Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup]
  have : Subsingleton ((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup :=
    ⟨fun a b ↦ Subtype.ext <|
      (AddSubgroup.mem_bot.1 (h0 ▸ a.property)).trans
        (AddSubgroup.mem_bot.1 (h0 ▸ b.property)).symm⟩
  have : Subsingleton (((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup ⧸
      (W.idealLattice n).toAddSubgroup.addSubgroupOf
        ((0 : E)⁻¹ • W.idealLattice n).toAddSubgroup) :=
    QuotientAddGroup.mk_surjective.subsingleton
  have hsubY : Subsingleton Y := hy.injective.subsingleton
  have hfinL : Finite (W.idealLattice n).toAddSubgroup := by
    refine Finite.of_injective ((Equiv.ofBijective _ hγ).symm ∘ QuotientAddGroup.mk)
      ((Equiv.ofBijective _ hγ).symm.injective.comp fun a b hab ↦
        Subtype.ext (eq_of_sub_eq_zero ?_).symm)
    rw [sub_eq_neg_add]
    exact AddSubgroup.mem_bot.1
      (hstar0 ▸ AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 hab))
  have : Subsingleton (W.idealLattice n).toAddSubgroup := ⟨fun a b ↦ Subtype.ext <| by
    have htor (v : (W.idealLattice n).toAddSubgroup) : (v : n → E) = 0 := by
      obtain ⟨k, hk, hkv⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isOfFinAddOrder_of_finite v)
      have hkv' : (k : E) • (v : n → E) = 0 := by
        simpa [Nat.cast_smul_eq_nsmul] using congrArg Subtype.val hkv
      exact (smul_eq_zero.1 hkv').resolve_left (Nat.cast_ne_zero.2 hk.ne')
    rw [htor a, htor b]⟩
  have : Subsingleton ((W.idealLattice n).toAddSubgroup ⧸
      (star (0 : E) • W.idealLattice n).toAddSubgroup.addSubgroupOf
        (W.idealLattice n).toAddSubgroup) :=
    QuotientAddGroup.mk_surjective.subsingleton
  have hsubΓ : Subsingleton Γ := hγ.injective.subsingleton
  rw [Fintype.card_eq_one_iff.2 ⟨(hy.surjective 0).choose, fun _ ↦ Subsingleton.elim _ _⟩,
    Fintype.card_eq_one_iff.2 ⟨(hγ.surjective 0).choose, fun _ ↦ Subsingleton.elim _ _⟩]

/-- Any finite systems of representatives of `δ⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ` and `𝔞₀ⁿ / star δ • 𝔞₀ⁿ` have the
same cardinality. -/
theorem card_eq_card_of_bijective_quotient_idealLattice {δ : E}
    {Y Γ : Type*} [Fintype Y] [Fintype Γ]
    {y : Y → (δ⁻¹ • W.idealLattice n).toAddSubgroup}
    (hy : Function.Bijective
      (QuotientAddGroup.mk
        (s := (W.idealLattice n).toAddSubgroup.addSubgroupOf
          (δ⁻¹ • W.idealLattice n).toAddSubgroup) ∘ y))
    {γ : Γ → (W.idealLattice n).toAddSubgroup}
    (hγ : Function.Bijective
      (QuotientAddGroup.mk
        (s := (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf
          (W.idealLattice n).toAddSubgroup) ∘ γ)) :
    Fintype.card Y = Fintype.card Γ := by
  rcases eq_or_ne δ 0 with rfl | hδ_ne
  · exact W.card_eq_card_of_bijective_quotient_idealLattice_zero hy hγ
  · -- For `δ ≠ 0`, evaluate the double sum of `ψ₀((α⁻¹ γ_j)* (α⁻¹ y_i))` in both orders.
    classical
    obtain ⟨i₀, hi₀⟩ := hy.surjective 0
    obtain ⟨j₀, hj₀⟩ := hγ.surjective 0
    have hy_mem (i : Y) : (y i : n → E) ∈ W.idealLattice n ↔ i = i₀ := by
      rw [← Submodule.mem_toAddSubgroup, ← AddSubgroup.mem_addSubgroupOf
        (K := (δ⁻¹ • W.idealLattice n).toAddSubgroup), ← QuotientAddGroup.eq_zero_iff, ← hi₀]
      exact hy.injective.eq_iff
    have hγ_mem (j : Γ) : (γ j : n → E) ∈ star δ • W.idealLattice n ↔ j = j₀ := by
      rw [← Submodule.mem_toAddSubgroup, ← AddSubgroup.mem_addSubgroupOf
        (K := (W.idealLattice n).toAddSubgroup), ← QuotientAddGroup.eq_zero_iff, ← hj₀]
      exact hγ.injective.eq_iff
    have h_left : ∑ j : Γ, ∑ i : Y,
        (W.selfDualAddChar (star (W.finImage (γ j : n → E)) ⬝ᵥ W.finImage (y i : n → E)) : ℂ) =
        Fintype.card Y := by
      simp only [fun j ↦ W.sum_selfDualAddChar_inv_smul hδ_ne hy (γ j).property, hγ_mem,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h_right : ∑ i : Y, ∑ j : Γ,
        (W.selfDualAddChar (star (W.finImage (γ j : n → E)) ⬝ᵥ W.finImage (y i : n → E)) : ℂ) =
        Fintype.card Γ := by
      simp only [fun i ↦ W.sum_selfDualAddChar_star_smul hγ (y i).property, hy_mem,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact_mod_cast h_left.symm.trans (Finset.sum_comm.trans h_right)

/-- For `δ ∈ E` integral at every finite place with `δ * star δ = N ≠ 0`, the quotient
`δ⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ` has order `N ^ #(InfinitePlace E × n)`. -/
theorem relIndex_idealLattice_inv_smul {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) :
    (W.idealLattice n).toAddSubgroup.relIndex (δ⁻¹ • W.idealLattice n).toAddSubgroup =
      N ^ Fintype.card (InfinitePlace E × n) := by
  have h_prod := W.relIndex_star_smul_mul_relIndex_inv_smul_idealLattice (n := n) hδ hN
  have h_ne : _ * _ ≠ 0 := h_prod.trans_ne (pow_ne_zero _ hN_ne)
  let Q₁ := (δ⁻¹ • W.idealLattice n).toAddSubgroup ⧸
    (W.idealLattice n).toAddSubgroup.addSubgroupOf (δ⁻¹ • W.idealLattice n).toAddSubgroup
  let Q₂ := (W.idealLattice n).toAddSubgroup ⧸
    (star δ • W.idealLattice n).toAddSubgroup.addSubgroupOf (W.idealLattice n).toAddSubgroup
  let : Fintype Q₁ := AddSubgroup.fintypeOfIndexNeZero (right_ne_zero_of_mul h_ne)
  let : Fintype Q₂ := AddSubgroup.fintypeOfIndexNeZero (left_ne_zero_of_mul h_ne)
  have hbij (K H : AddSubgroup (n → E)) : Function.Bijective
      (QuotientAddGroup.mk (s := H.addSubgroupOf K) ∘
        (Quotient.out : K ⧸ H.addSubgroupOf K → K)) := by
    have hcomp : QuotientAddGroup.mk (s := H.addSubgroupOf K) ∘
        (Quotient.out : K ⧸ H.addSubgroupOf K → K) = id := funext QuotientAddGroup.out_eq'
    rw [hcomp]
    exact Function.bijective_id
  have h_eq : (W.idealLattice n).toAddSubgroup.relIndex (δ⁻¹ • W.idealLattice n).toAddSubgroup =
      (star δ • W.idealLattice n).toAddSubgroup.relIndex (W.idealLattice n).toAddSubgroup := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, AddSubgroup.relIndex, AddSubgroup.index,
      Nat.card_eq_fintype_card (α := Q₁), Nat.card_eq_fintype_card (α := Q₂)]
    exact W.card_eq_card_of_bijective_quotient_idealLattice (hbij _ _) (hbij _ _)
  exact Nat.mul_self_inj.1 (by rw [← pow_add, ← two_mul, ← h_prod, h_eq])

/-- For `δ ∈ E` integral at every finite place with `δ * star δ = N`, the quotient
`𝔞₀ⁿ / star δ • 𝔞₀ⁿ` has order `N ^ #(InfinitePlace E × n)`. -/
theorem relIndex_star_smul_idealLattice {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N) :
    (star δ • W.idealLattice n).toAddSubgroup.relIndex (W.idealLattice n).toAddSubgroup =
      N ^ Fintype.card (InfinitePlace E × n) := by
  have h_prod := W.relIndex_star_smul_mul_relIndex_inv_smul_idealLattice (n := n) hδ hN
  rcases eq_or_ne N 0 with rfl | hN_ne
  · have hδ0 : δ = 0 := by simpa using hN
    subst hδ0
    rw [_root_.inv_zero, zero_smul, Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup,
      AddSubgroup.relIndex_bot_right, mul_one] at h_prod
    rw [h_prod, zero_pow_eq, zero_pow_eq]
    simp [mul_eq_zero]
  · rw [W.relIndex_idealLattice_inv_smul hδ hN_ne hN, two_mul, pow_add] at h_prod
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (pow_ne_zero _ hN_ne)) h_prod

end Index

end TauCeti.WeilData
