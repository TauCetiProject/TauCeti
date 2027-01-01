/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.LocalField.UnitFiltration.GaloisAction
public import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup
import TauCeti.NumberTheory.LocalField.RamificationGroup

/-!
# Inertia acting on the graded pieces of the unit filtration

Let `L/K` be a finite extension of nonarchimedean local fields. Every `K`-automorphism `σ` of `L`
preserves each step `U(L,i)` of the unit filtration (`AlgEquiv.smul_unitFiltration`), hence acts on
the graded pieces `U(L,i) / U(L,i+1)`. When `σ` lies in the inertia group `G_0`, this action is
determined by the tame character `θ_0(σ) ∈ 𝓀[L]ˣ`
(`TauCeti.IsLocalRing.tameCharacter`):

* on `U(L,0) / U(L,1) ≃ 𝓀[L]ˣ` it is trivial, since `σ` acts trivially on the residue field;
* on `U(L,i) / U(L,i+1) ≃ 𝓀[L]` for `i ≥ 1`, read in the residue coordinate of a uniformizer `π`,
  it is multiplication by `θ_0(σ) ^ i`.

Indeed, if `σ π = π c` and `x = 1 + y π ^ i`, then `σ x = 1 + (σ y) c ^ i π ^ i`, where `σ y ≡ y`
and `c ≡ θ_0(σ)` modulo `𝓂[L]`. This is the unit-group counterpart of the conjugation formula
`TauCeti.ramificationGroupGradedToResidueField_conj` on the ramification quotients `G_i / G_{i+1}`.

When `θ_0(σ)` is the image of an integer `m`, the action can be stated without coordinates:
`σ x ≡ x ^ (m ^ i)` modulo `U(L,i+1)`. The main case is an involution `σ` in inertia, whose tame
character is `-1` (`TauCeti.coe_tameCharacter_eq_neg_one_of_sq_eq_one`): it acts on
`U(L,i) / U(L,i+1)` as `x ↦ x ^ ((-1) ^ i)`. In particular, the nontrivial automorphism of a
ramified quadratic extension acts on the graded pieces of the unit filtration by the signs
`(-1) ^ i`, in every residue characteristic. Through local reciprocity, which is equivariant for
field automorphisms, this sign constrains the images of the graded pieces of a ramified quadratic
extension in the Galois groups of its abelian extensions.

## Main results

* `TauCeti.mk_smul_unitFiltration_zero`: inertia acts trivially on `U(L,0) / U(L,1)`.
* `TauCeti.unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_smul`: on
  `U(L,i) / U(L,i+1)`, `i ≥ 1`, an element `σ` of inertia multiplies the residue coordinate by
  `θ_0(σ) ^ i`.
* `TauCeti.mk_smul_unitFiltration_eq_zpow_of_coe_tameCharacter_eq_intCast`: if `θ_0(σ) = m` for an
  integer `m`, then `σ x ≡ x ^ (m ^ i)` modulo `U(L,i+1)`.
* `TauCeti.mk_smul_unitFiltration_eq_zpow_neg_one_pow`: an involution in inertia acts on
  `U(L,i) / U(L,i+1)` as `x ↦ x ^ ((-1) ^ i)`.
* `TauCeti.mk_smul_unitFiltration_eq_zpow_neg_one_pow_of_finrank_eq_two`: the same for the
  nontrivial automorphism of a totally ramified quadratic extension.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2, Propositions 6 and 9.
* I. B. Fesenko and S. V. Vostokov, *Local Fields and Their Extensions*, second edition,
  Chapter I, §5.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti.IsLocalRing

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- **Inertia acts trivially on `U(L,0) / U(L,1)`.** This graded piece is the multiplicative group
of the residue field, on which an element of `G_0` acts trivially. -/
@[simp]
theorem mk_smul_unitFiltration_zero (σ : ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0)
    (x : unitFiltration L 0) :
    (((σ : L ≃ₐ[K] L) • x : unitFiltration L 0) : UnitFiltrationGraded L 0) = x := by
  apply unitFiltrationGradedZeroEquivResidueFieldUnits.injective
  apply Units.ext
  rw [coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk,
    coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk,
    AlgEquiv.coe_unitFiltrationToIntegerUnits_smul]
  exact residue_smul_eq_of_mem_ramificationGroup_zero _ _ σ.property _

/-- **The action of inertia on a positive graded piece of the unit filtration.** In the residue
coordinate of a uniformizer `π`, an element `σ ∈ G_0` acts on `U(L,n+1) / U(L,n+2)` as
multiplication by `θ_0(σ) ^ (n + 1)`, where `θ_0` is the tame character. -/
@[simp]
theorem unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_smul (n : ℕ) {π : 𝒪[L]}
    (hπ : Irreducible π) (σ : ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0)
    (x : unitFiltration L (n + 1)) :
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ
        (Additive.ofMul (((σ : L ≃ₐ[K] L) • x : unitFiltration L (n + 1)) :
          UnitFiltrationGraded L (n + 1))) =
      (tameCharacter (L ≃ₐ[K] L) 𝒪[L] σ : 𝓀[L]) ^ (n + 1) *
        unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ
          (Additive.ofMul (x : UnitFiltrationGraded L (n + 1))) := by
  set g : L ≃ₐ[K] L := (σ : L ≃ₐ[K] L)
  -- Write `x = 1 + y π ^ (n + 1)` in `𝒪[L]` and `σ π = π c`.
  have hx : ((unitFiltrationToIntegerUnits (n + 1) x : 𝒪[L]ˣ) : 𝒪[L]) - 1 ∈
      𝓂[L] ^ (n + 1) := by
    have h := (unitFiltrationEquivInteger (n + 1) x).property
    rwa [TauCeti.IsLocalRing.mem_unitFiltration_iff, coe_unitFiltrationEquivInteger] at h
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
  obtain ⟨y, hy⟩ := hx
  have hgπ : Irreducible (g • π) := hπ.map (MulSemiringAction.toRingAut (L ≃ₐ[K] L) 𝒪[L] g)
  set c : 𝒪[L] := (uniformizerChangeUnit π (g • π) hπ hgπ : 𝒪[L])
  have hc : π * c = g • π := mul_uniformizerChangeUnit π _ hπ hgπ
  -- Then `σ x = 1 + (σ y) c ^ (n + 1) π ^ (n + 1)`, and `σ y ≡ y`, `c ≡ θ_0(σ)` modulo `𝓂[L]`.
  have hgx : ((unitFiltrationToIntegerUnits (n + 1) (g • x) : 𝒪[L]ˣ) : 𝒪[L]) - 1 =
      (g • y * c ^ (n + 1)) * π ^ (n + 1) := by
    rw [AlgEquiv.coe_unitFiltrationToIntegerUnits_smul]
    calc g • ((unitFiltrationToIntegerUnits (n + 1) x : 𝒪[L]ˣ) : 𝒪[L]) - 1
        = g • (((unitFiltrationToIntegerUnits (n + 1) x : 𝒪[L]ˣ) : 𝒪[L]) - 1) := by
          -- `smul_sub` does not unify with the action of `L ≃ₐ[K] L` on the subring `𝒪[L]`, so
          -- we pass through the ring endomorphism `x ↦ g • x`.
          rw [← MulSemiringAction.toRingHom_apply, ← MulSemiringAction.toRingHom_apply, map_sub,
            map_one]
      _ = (g • y * c ^ (n + 1)) * π ^ (n + 1) := by
          rw [← hy, smul_mul', smul_pow', ← hc]
          ring
  rw [unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_eq_residue n π hπ _ _ hgx,
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_eq_residue n π hπ _ _ hy.symm,
    map_mul, map_pow, residue_smul_eq_of_mem_ramificationGroup_zero _ _ σ.property,
    coe_tameCharacter_of_smul_eq_mul hπ hc.symm, mul_comm]

/-- **Inertia with an integral tame character acts on the graded pieces by a power map.** If the
tame character of `σ ∈ G_0` is the image of an integer `m`, then `σ x ≡ x ^ (m ^ i)` modulo
`U(L,i+1)` for every `x ∈ U(L,i)`. At `i = 0` this is the triviality of the action on
`U(L,0) / U(L,1)`. -/
theorem mk_smul_unitFiltration_eq_zpow_of_coe_tameCharacter_eq_intCast
    {σ : ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0} {m : ℤ}
    (hm : (tameCharacter (L ≃ₐ[K] L) 𝒪[L] σ : 𝓀[L]) = m) (i : ℕ) (x : unitFiltration L i) :
    (((σ : L ≃ₐ[K] L) • x : unitFiltration L i) : UnitFiltrationGraded L i) =
      (x : UnitFiltrationGraded L i) ^ (m ^ i) := by
  cases i with
  | zero => rw [pow_zero, zpow_one, mk_smul_unitFiltration_zero]
  | succ n =>
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (R := 𝒪[L])
    apply Additive.ofMul.injective
    apply (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ).injective
    rw [unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_smul, ofMul_zpow,
      map_zsmul (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer n π hπ), zsmul_eq_mul, hm,
      Int.cast_pow]

/-- **An involution in inertia acts on `U(L,i) / U(L,i+1)` by the sign `(-1) ^ i`**: if `σ ∈ G_0`
satisfies `σ ^ 2 = 1` and `σ ≠ 1`, then `σ x ≡ x ^ ((-1) ^ i)` modulo `U(L,i+1)` for every
`x ∈ U(L,i)`. -/
theorem mk_smul_unitFiltration_eq_zpow_neg_one_pow {σ : ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0}
    (hσ2 : σ ^ 2 = 1) (hσ1 : σ ≠ 1) (i : ℕ) (x : unitFiltration L i) :
    (((σ : L ≃ₐ[K] L) • x : unitFiltration L i) : UnitFiltrationGraded L i) =
      (x : UnitFiltrationGraded L i) ^ ((-1 : ℤ) ^ i) :=
  mk_smul_unitFiltration_eq_zpow_of_coe_tameCharacter_eq_intCast
    (by rw [coe_tameCharacter_eq_neg_one_of_sq_eq_one hσ2 hσ1, Int.cast_neg, Int.cast_one]) i x

/-- **The nontrivial automorphism of a ramified quadratic extension acts on `U(L,i) / U(L,i+1)` by
the sign `(-1) ^ i`.** If `L/K` is totally ramified of degree two and `σ ≠ 1` is a
`K`-automorphism of `L`, then `σ x ≡ x ^ ((-1) ^ i)` modulo `U(L,i+1)` for every `x ∈ U(L,i)`. The
residue characteristic is arbitrary. -/
theorem mk_smul_unitFiltration_eq_zpow_neg_one_pow_of_finrank_eq_two
    (hd : Module.finrank K L = 2) (hram : IsTotallyRamified K L) {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1)
    (i : ℕ) (x : unitFiltration L i) :
    ((σ • x : unitFiltration L i) : UnitFiltrationGraded L i) =
      (x : UnitFiltrationGraded L i) ^ ((-1 : ℤ) ^ i) := by
  -- The automorphism group has at most two elements and contains `σ ≠ 1`, so it has exactly
  -- two: `L/K` is Galois and `σ ^ 2 = 1`.
  have hcard : Nat.card (L ≃ₐ[K] L) = 2 := by
    have hle : Nat.card (L ≃ₐ[K] L) ≤ 2 := by
      rw [Nat.card_eq_fintype_card, ← hd]
      exact AlgEquiv.card_le
    have : Nontrivial (L ≃ₐ[K] L) := nontrivial_of_ne σ 1 hσ
    have hlt : 1 < Nat.card (L ≃ₐ[K] L) := Finite.one_lt_card
    omega
  have : IsGalois K L := IsGalois.of_card_aut_eq_finrank K L (hcard.trans hd.symm)
  have hσ2 : σ ^ 2 = 1 := hcard ▸ pow_card_eq_one'
  -- Since `L/K` is totally ramified, every automorphism lies in the inertia group.
  have hmem : σ ∈ ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0 := by
    rw [← LocalFieldsRamification.lowerRamificationGroup_def,
      (LocalFieldsRamification.lowerRamificationGroup_zero_eq_top_iff K L).mpr hram]
    exact Subgroup.mem_top σ
  exact mk_smul_unitFiltration_eq_zpow_neg_one_pow (σ := ⟨σ, hmem⟩)
    (Subtype.ext (by rw [Subgroup.coe_pow, hσ2, Subgroup.coe_one]))
    (fun h ↦ hσ (congrArg Subtype.val h)) i x

end TauCeti
