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
import TauCeti.NumberTheory.NumberField.CMField.ThetaLatticeIndex

/-!
# Sublattice indices and character orthogonality for the standard lattice

Let `E` be a CM field with CM type `Φ` and Weil data `W = (j, α, υ)`, and let `n` be a finite set.
In `ThetaDictionary.lean`, `𝔞₀ⁿ = W.idealLattice n` is the lattice of rational vectors whose finite
image `α⁻¹ γ` is integral; `𝔞₀ⁿ` is self-dual under the character pairing
`ψ₀((α⁻¹ γ)* (α⁻¹ y))`, and for `δ ≠ 0` the two scaled lattices `star δ • 𝔞₀ⁿ` and `δ⁻¹ • 𝔞₀ⁿ` are
mutual annihilators (`TauCeti.WeilData.mem_star_smul_idealLattice_iff`).

Let `δ ∈ E` be integral at every finite place with `δ * star δ = N ∈ ℕ` and set
`r = #(InfinitePlace E × n)`.

* **Sublattice inclusions and product of indices.** Multiplication by any finite-integral `δ` maps
  `𝔞₀ⁿ` into itself, giving `star δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ ≤ δ⁻¹ • 𝔞₀ⁿ` (for `δ ≠ 0`). Multiplication by `δ`
  carries `star δ • 𝔞₀ⁿ ≤ δ⁻¹ • 𝔞₀ⁿ` to `N • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`, whose index is `N ^ (2 r)` because the
  real image of `𝔞₀ⁿ` is a full lattice in `ℂ^{Φ × n}`.
* **Character orthogonality and quotient orders.** For any finite systems of representatives `y` of
  `δ⁻¹ 𝔞₀ⁿ / (δ⁻¹ 𝔞₀ⁿ ∩ 𝔞₀ⁿ)` and `γ` of `𝔞₀ⁿ / (𝔞₀ⁿ ∩ star δ • 𝔞₀ⁿ)`, character orthogonality of
  `ψ₀` via `AddChar.sum_eq_ite_of_bijective_quotient` equates their cardinalities. Identifying
  `𝔞₀ⁿ` with the Cartesian power of `toFractionalIdeal W.α` transports the fractional-ideal
  quotient orders from `ThetaLatticeIndex.lean` to `[δ⁻¹ 𝔞₀ⁿ : 𝔞₀ⁿ] = N ^ r` (for `N ≠ 0`) and
  `[𝔞₀ⁿ : star δ • 𝔞₀ⁿ] = N ^ r` (unconditionally under Mathlib's relative-index convention, `0`
  for infinite quotients).

## Main results

* `TauCeti.WeilData.selfDualAddCharFinImage`: the additive character
  `v ↦ ψ₀((α⁻¹ x)* (α⁻¹ v))` on `Eⁿ`.
* `TauCeti.WeilData.smul_idealLattice_le`, `TauCeti.WeilData.star_smul_idealLattice_le`,
  `TauCeti.WeilData.idealLattice_le_inv_smul_idealLattice`: `δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`, `star δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`,
  and (for `δ ≠ 0`) `𝔞₀ⁿ ≤ δ⁻¹ • 𝔞₀ⁿ`.
* `TauCeti.WeilData.relIndex_map_nsmul_idealLattice`: `[𝔞₀ⁿ : N • 𝔞₀ⁿ] = N ^ (2 r)`.
* `TauCeti.WeilData.relIndex_star_smul_mul_relIndex_idealLattice_inv_smul`:
  `[𝔞₀ⁿ : star δ • 𝔞₀ⁿ] * [δ⁻¹ 𝔞₀ⁿ : 𝔞₀ⁿ] = N ^ (2 r)`.
* `TauCeti.WeilData.sum_selfDualAddChar_inv_smul`,
  `TauCeti.WeilData.sum_selfDualAddChar_star_smul`: character orthogonality on the dual quotients.
* `TauCeti.WeilData.card_eq_card_of_bijective_quotient_idealLattice`: finite systems of
  representatives of `δ⁻¹ 𝔞₀ⁿ / (δ⁻¹ 𝔞₀ⁿ ∩ 𝔞₀ⁿ)` and `𝔞₀ⁿ / (𝔞₀ⁿ ∩ star δ • 𝔞₀ⁿ)` have the same
  cardinality.
* `TauCeti.WeilData.relIndex_idealLattice_inv_smul`,
  `TauCeti.WeilData.relIndex_star_smul_idealLattice`: for `N ≠ 0`, both quotients have order
  `N ^ r`, and `[𝔞₀ⁿ : star δ • 𝔞₀ⁿ] = N ^ r` holds unconditionally under the relative-index
  convention.

## Provenance

Adapted from `New.star_smul_idealLattice_le`, `New.idealLattice_le_inv_smul`,
`New.relIndex_map_nsmul_idealLattice`, `New.relIndex_mul_relIndex_idealLattice`,
`New.sum_ratPhase_inv_smul`, `New.sum_ratPhase_star_smul`,
`New.card_representatives_inv_smul_eq_card_star_smul`, and `New.card_representatives_idealLattice`
in `grh/src/Lib/Weil/Construction/FourierInversion.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). Systems of representatives are phrased directly as
bijections onto `QuotientAddGroup` and character orthogonality reuses
`AddChar.sum_eq_ite_of_bijective_quotient`.

## References

* D. Mumford, *Tata Lectures on Theta I*, Progress in Mathematics 28, Birkhäuser, 1983.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Complex Module
open scoped NumberField NumberField.AdeleRing Real ComplexConjugate Pointwise nonZeroDivisors
open TauCeti.GlobalNumberFields

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n]

/-- For `x ∈ Eⁿ`, the additive character `v ↦ ψ₀((α⁻¹ x)* (α⁻¹ v))` on `Eⁿ`. -/
def selfDualAddCharFinImage (x : n → E) : AddChar (n → E) ℂ :=
  (Circle.coeHom.compAddChar W.selfDualAddChar).compAddMonoidHom <|
    (dotProductBilin (R := 𝔸ᶠ[E]) (S := 𝔸ᶠ[E]) (star (W.finImage x))).toAddMonoidHom.comp
      { toFun := W.finImage
        map_zero' := W.finImage_zero
        map_add' := W.finImage_add }

/-- The additive character `selfDualAddCharFinImage x` evaluates at `v` to
`ψ₀((α⁻¹ x)* (α⁻¹ v))`. -/
@[simp]
theorem selfDualAddCharFinImage_apply (x v : n → E) :
    W.selfDualAddCharFinImage x v =
      (W.selfDualAddChar (star (W.finImage x) ⬝ᵥ W.finImage v) : ℂ) := by
  rfl

/-! ### Sublattice inclusions and indices -/

section Index

variable [DecidableEq n]

/-- For `δ ∈ E` integral at every finite place, `δ • 𝔞₀ⁿ ≤ 𝔞₀ⁿ`. -/
theorem smul_idealLattice_le {δ : E}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) :
    δ • W.idealLattice n ≤ W.idealLattice n := by
  obtain ⟨a, rfl⟩ := (algebraMap_mem_integralAdeles_iff δ).1 hδ
  have hle := SetLike.coe_subset_coe.2 ((W.idealLattice n).smul_le_self_of_tower a)
  rw [Submodule.coe_pointwise_smul] at hle
  rwa [← SetLike.coe_subset_coe, Submodule.coe_pointwise_smul, IsScalarTower.algebraMap_smul E]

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
  rw [← SetLike.coe_subset_coe, Submodule.coe_pointwise_smul, ← Set.smul_set_subset_iff₀ hδ_ne]
  exact W.smul_idealLattice_le hδ

/-- The index of `N • 𝔞₀ⁿ` in `𝔞₀ⁿ` is `N ^ (2 * #(InfinitePlace E × n))`. -/
theorem relIndex_map_nsmul_idealLattice (N : ℕ) :
    ((W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom N)).relIndex
      (W.idealLattice n).toAddSubgroup = N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  have hfree : Module.Free ℤ (W.idealLattice n).toAddSubgroup.toIntSubmodule := by
    rw [Submodule.toIntSubmodule_toAddSubgroup]
    exact Module.Free.of_equiv (W.realLatticeEquiv n).symm
  have hfin : Module.Finite ℤ (W.idealLattice n).toAddSubgroup.toIntSubmodule := by
    rw [Submodule.toIntSubmodule_toAddSubgroup]
    exact Module.Finite.equiv (W.realLatticeEquiv n).symm
  rw [AddSubgroup.relIndex_map_nsmul]
  congr 1
  exact (W.realLatticeEquiv n).finrank_eq.trans <| by
    rw [ZLattice.rank ℝ (W.realLattice n), finrank_real_of_complex,
      Module.finrank_fintype_fun_eq_card]

/-- For `δ ∈ E` integral at every finite place with `δ * star δ = N`, the product of the
indices `[𝔞₀ⁿ : star δ • 𝔞₀ⁿ]` and `[δ⁻¹ • 𝔞₀ⁿ : 𝔞₀ⁿ]` is `N ^ (2 * #(InfinitePlace E × n))`. -/
theorem relIndex_star_smul_mul_relIndex_idealLattice_inv_smul {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N) :
    (star δ • W.idealLattice n).toAddSubgroup.relIndex (W.idealLattice n).toAddSubgroup *
      (W.idealLattice n).toAddSubgroup.relIndex (δ⁻¹ • W.idealLattice n).toAddSubgroup =
        N ^ (2 * Fintype.card (InfinitePlace E × n)) := by
  rcases eq_or_ne N 0 with rfl | hN_ne
  · have hδ0 : δ = 0 := by simpa using hN
    subst hδ0
    have hbot : (W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom 0) = ⊥ := by
      have h0 : (nsmulAddMonoidHom 0 : (n → E) →+ (n → E)) = 0 := by ext; simp
      rw [h0, AddSubgroup.map_zero_eq_bot]
    rw [star_zero, _root_.inv_zero, zero_smul, Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup,
      AddSubgroup.relIndex_bot_right, mul_one, ← hbot, W.relIndex_map_nsmul_idealLattice 0]
  · have hδ_ne : δ ≠ 0 := fun h ↦ hN_ne (by simpa [h] using hN.symm)
    have h_small : (star δ • W.idealLattice n).toAddSubgroup.map
        (DistribMulAction.toAddMonoidEnd E (n → E) δ) =
        (W.idealLattice n).toAddSubgroup.map (nsmulAddMonoidHom N) := by
      rw [← AddSubgroup.pointwise_smul_def, Submodule.pointwise_smul_toAddSubgroup, smul_smul, hN,
        AddSubgroup.pointwise_smul_def]
      congr 1
      ext v i
      simp
    have h_big : (δ⁻¹ • W.idealLattice n).toAddSubgroup.map
        (DistribMulAction.toAddMonoidEnd E (n → E) δ) = (W.idealLattice n).toAddSubgroup := by
      rw [← AddSubgroup.pointwise_smul_def, Submodule.pointwise_smul_toAddSubgroup,
        smul_inv_smul₀ hδ_ne]
    rw [AddSubgroup.relIndex_mul_relIndex _ _ _
        ((Submodule.toAddSubgroup_le _ _).2 (W.star_smul_idealLattice_le hδ))
        ((Submodule.toAddSubgroup_le _ _).2 (W.idealLattice_le_inv_smul_idealLattice hδ hδ_ne)),
      ← AddSubgroup.relIndex_map_map_of_injective
        (f := DistribMulAction.toAddMonoidEnd E (n → E) δ) _ _ (smul_right_injective _ hδ_ne),
      h_small, h_big, W.relIndex_map_nsmul_idealLattice N]

/-! ### Character orthogonality on the dual quotients -/

/-- For `δ ≠ 0` and `x ∈ 𝔞₀ⁿ`, the sum of `ψ₀((α⁻¹ x)* (α⁻¹ y_i))` over any finite system of
representatives `y` of `δ⁻¹ 𝔞₀ⁿ / (δ⁻¹ 𝔞₀ⁿ ∩ 𝔞₀ⁿ)` (which equals `δ⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ` when `δ` is
finite-integral) is `#Y` if `x ∈ star δ • 𝔞₀ⁿ`, and `0` otherwise. -/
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
  let ψ₀ := (W.selfDualAddCharFinImage x).compAddMonoidHom
    (δ⁻¹ • W.idealLattice n).toAddSubgroup.subtype
  have hH : ∀ v ∈ H, ψ₀ v = 1 := fun v hv ↦ by
    rw [AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype, selfDualAddCharFinImage_apply,
      W.mem_idealLattice_iff_forall_selfDualAddChar.1 hx v hv, Circle.coe_one]
  have hiff : ψ₀ = 0 ↔ x ∈ star δ • W.idealLattice n := by
    rw [AddChar.eq_zero_iff, W.mem_star_smul_idealLattice_iff hδ_ne, Subtype.forall]
    simp only [ψ₀, AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype,
      selfDualAddCharFinImage_apply, Circle.coe_eq_one, Submodule.mem_toAddSubgroup]
  simpa only [ψ₀, AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype,
    selfDualAddCharFinImage_apply, hiff] using
    AddChar.sum_eq_ite_of_bijective_quotient ψ₀ H hH hy

/-- For `x ∈ δ⁻¹ • 𝔞₀ⁿ`, the sum of `ψ₀((α⁻¹ γ_j)* (α⁻¹ x))` over any finite system of
representatives `γ` of `𝔞₀ⁿ / (𝔞₀ⁿ ∩ star δ • 𝔞₀ⁿ)` (which equals `𝔞₀ⁿ / star δ • 𝔞₀ⁿ` when `δ`
is finite-integral) is `#Γ` if `x ∈ 𝔞₀ⁿ`, and `0` otherwise. -/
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
    let ψ₀ := (W.selfDualAddCharFinImage x).compAddMonoidHom
      (-(W.idealLattice n).toAddSubgroup.subtype)
    have hswap (u v : n → E) :
        W.selfDualAddChar (star (W.finImage v) ⬝ᵥ W.finImage u) =
          (W.selfDualAddChar (star (W.finImage u) ⬝ᵥ W.finImage v))⁻¹ := by
      rw [← AddChar.map_neg_eq_inv, ← W.selfDualAddChar_star, Matrix.star_dotProduct]
    have hψ₀ (v : (W.idealLattice n).toAddSubgroup) :
        ψ₀ v = (W.selfDualAddChar (star (W.finImage (v : n → E)) ⬝ᵥ W.finImage x) : ℂ) := by
      simp only [ψ₀, AddChar.compAddMonoidHom_apply, AddMonoidHom.neg_apply,
        AddSubgroup.coe_subtype, AddChar.map_neg_eq_inv, selfDualAddCharFinImage_apply,
        ← Circle.coe_inv, ← hswap]
    have hH : ∀ v ∈ H, ψ₀ v = 1 := fun v hv ↦ by
      rw [hψ₀, (W.mem_star_smul_idealLattice_iff hδ_ne).1 (AddSubgroup.mem_addSubgroupOf.1 hv) x hx,
        Circle.coe_one]
    have hiff : ψ₀ = 0 ↔ x ∈ W.idealLattice n := by
      rw [AddChar.eq_zero_iff, W.mem_idealLattice_iff_forall_selfDualAddChar, Subtype.forall]
      simp only [hψ₀, Circle.coe_eq_one, hswap x, inv_eq_one, Submodule.mem_toAddSubgroup]
    simpa only [← hψ₀, hiff] using AddChar.sum_eq_ite_of_bijective_quotient ψ₀ H hH hγ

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
  have hY : Fintype.card Y = 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_eq_of_bijective _ hy, ← AddSubgroup.index_eq_card,
      ← AddSubgroup.relIndex, _root_.inv_zero, zero_smul, Submodule.zero_eq_bot,
      Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_right]
  have hΓ : Fintype.card Γ = Nat.card (W.idealLattice n).toAddSubgroup := by
    rw [← Nat.card_eq_fintype_card, Nat.card_eq_of_bijective _ hγ, ← AddSubgroup.index_eq_card,
      ← AddSubgroup.relIndex, star_zero, zero_smul, Submodule.zero_eq_bot,
      Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  have hcard_ne : Nat.card (W.idealLattice n).toAddSubgroup ≠ 0 := by
    have : Nonempty Γ := ⟨(hγ.surjective 0).choose⟩
    rw [← hΓ]
    exact Fintype.card_ne_zero
  have : Finite (W.idealLattice n).toAddSubgroup := Nat.finite_of_card_ne_zero hcard_ne
  have : Subsingleton (W.idealLattice n).toAddSubgroup :=
    subsingleton_of_forall_eq 0 fun v ↦
      (isOfFinAddOrder_iff_eq_zero v).1 (isOfFinAddOrder_of_finite v)
  rw [hY, hΓ, Nat.card_unique]

/-- Any finite systems of representatives of `δ⁻¹ 𝔞₀ⁿ / (δ⁻¹ 𝔞₀ⁿ ∩ 𝔞₀ⁿ)` and
`𝔞₀ⁿ / (𝔞₀ⁿ ∩ star δ • 𝔞₀ⁿ)` (which reduce to `δ⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ` and `𝔞₀ⁿ / star δ • 𝔞₀ⁿ` for
nonzero finite-integral `δ`) have the same cardinality. -/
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

private theorem idealLattice_eq_pi :
    W.idealLattice n =
      Submodule.pi Set.univ fun _ : n ↦ (toFractionalIdeal W.α : Submodule (𝓞 E) E) := by
  ext γ
  simp only [W.mem_idealLattice, mem_piIntegralAdeles, W.finImage_def, Submodule.mem_pi,
    Set.mem_univ, forall_const, FractionalIdeal.mem_coeToSubmodule, mem_toFractionalIdeal_iff,
    Units.smul_def, Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mem_integralAdeles]
  rfl

private theorem smul_idealLattice_eq_pi (c : E) :
    c • W.idealLattice n =
      Submodule.pi Set.univ fun _ : n ↦
        ((FractionalIdeal.spanSingleton (𝓞 E)⁰ c * toFractionalIdeal W.α :
          FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) := by
  rw [W.idealLattice_eq_pi, ← SetLike.coe_set_eq, Submodule.coe_pointwise_smul,
    Submodule.coe_pi, Submodule.coe_pi, Set.smul_set_univ_pi]
  ext γ
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Pi.smul_apply, Set.mem_smul_set,
    SetLike.mem_coe, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.mem_singleton_mul,
    smul_eq_mul, eq_comm]

/-- For `δ ∈ E` integral at every finite place with `δ * star δ = N ≠ 0`, the quotient
`δ⁻¹ 𝔞₀ⁿ / 𝔞₀ⁿ` has order `N ^ #(InfinitePlace E × n)`. -/
theorem relIndex_idealLattice_inv_smul {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN_ne : N ≠ 0) (hN : δ * star δ = N) :
    (W.idealLattice n).toAddSubgroup.relIndex (δ⁻¹ • W.idealLattice n).toAddSubgroup =
      N ^ Fintype.card (InfinitePlace E × n) := by
  obtain ⟨a, rfl⟩ := (algebraMap_mem_integralAdeles_iff δ).1 hδ
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, W.smul_idealLattice_eq_pi,
    W.idealLattice_eq_pi, Fintype.card_prod]
  exact natCard_quotient_pi_spanSingleton_inv_mul n (toFractionalIdeal W.α) hN_ne hN

/-- For `δ ∈ E` integral at every finite place with `δ * star δ = N`, the relative index
`[𝔞₀ⁿ : star δ • 𝔞₀ⁿ]` equals `N ^ #(InfinitePlace E × n)` (giving the finite quotient order when
`N ≠ 0`, and `0` under the relative-index convention when `N = 0` and `n` is nonempty). -/
theorem relIndex_star_smul_idealLattice {δ : E} {N : ℕ}
    (hδ : algebraMap E 𝔸ᶠ[E] δ ∈ integralAdeles (𝓞 E) E) (hN : δ * star δ = N) :
    (star δ • W.idealLattice n).toAddSubgroup.relIndex (W.idealLattice n).toAddSubgroup =
      N ^ Fintype.card (InfinitePlace E × n) := by
  rcases eq_or_ne N 0 with rfl | hN_ne
  · have h_prod := W.relIndex_star_smul_mul_relIndex_idealLattice_inv_smul (n := n) hδ hN
    have hδ0 : δ = 0 := by simpa using hN
    subst hδ0
    rw [_root_.inv_zero, zero_smul, Submodule.zero_eq_bot, Submodule.bot_toAddSubgroup,
      AddSubgroup.relIndex_bot_right, mul_one] at h_prod
    rw [h_prod, zero_pow_eq, zero_pow_eq]
    simp [mul_eq_zero]
  · obtain ⟨a, rfl⟩ := (algebraMap_mem_integralAdeles_iff δ).1 hδ
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, W.smul_idealLattice_eq_pi,
      W.idealLattice_eq_pi, Fintype.card_prod]
    exact natCard_quotient_pi_spanSingleton_complexConj_mul n (toFractionalIdeal W.α) hN_ne hN

end Index

end TauCeti.WeilData
