/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.Topology.Algebra.ContinuousMulEquiv
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicUnits

import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# The cyclotomic tower character and principal units

The absolute cyclotomic character identifies the Galois group of the full cyclotomic tower
with its image as a topological group. When the character is surjective, this gives a
topological group equivalence with the p-adic units. For any subgroup of the character image,
restriction of the image equivalence identifies its preimage in the tower Galois group with
that subgroup, with the subspace topologies. In particular, a chosen principal unit of exact
depth parameterizes the preimage of the principal units by the additive p-adic integers.
-/

public section

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L]
  [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

local notation "F" => cyclotomicTower p K L
local notation "χ" => cyclotomicTowerCharacter p K L

/-- The Galois group of the full cyclotomic tower is topologically isomorphic to the image of
the absolute cyclotomic character. -/
noncomputable def cyclotomicTowerCharacterEquivRange :
    (F ≃ₐ[K] F) ≃ₜ* (localCyclotomicCharacter p K).range :=
  (ContinuousMulEquiv.ofBijectiveOfCompact (χ).rangeRestrict
    ((continuous_cyclotomicTowerCharacter p K L).subtype_mk _)
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (cyclotomicTowerCharacter_injective p K L),
      MonoidHom.rangeRestrict_surjective χ⟩).trans
    ((ContinuousMulEquiv.refl ℤ_[p]ˣ).ofSubgroups (χ).range
      (localCyclotomicCharacter p K).range (by
        -- The identity equivalence induces the identity homomorphism on the ambient units.
        change (χ).range.map (MonoidHom.id _) = _
        rw [Subgroup.map_id, range_cyclotomicTowerCharacter]))

/-- The range equivalence acts by the tower character. -/
@[simp]
theorem cyclotomicTowerCharacterEquivRange_apply (σ : F ≃ₐ[K] F) :
    (cyclotomicTowerCharacterEquivRange p K L σ : ℤ_[p]ˣ) = χ σ := by
  simp only [cyclotomicTowerCharacterEquivRange, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_ofSubgroups_apply, ContinuousMulEquiv.refl_apply]
  exact (congrArg Subtype.val
    (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact _ _ _) σ)).trans
      (MonoidHom.coe_rangeRestrict χ σ)

/-- The inverse range equivalence gives the unique automorphism with the prescribed image
character. -/
@[simp high] -- Simplify the inverse before expanding `cyclotomicTowerCharacter_apply`.
theorem cyclotomicTowerCharacter_cyclotomicTowerCharacterEquivRange_symm
    (u : (localCyclotomicCharacter p K).range) :
    χ ((cyclotomicTowerCharacterEquivRange p K L).symm u) = u := by
  rw [← cyclotomicTowerCharacterEquivRange_apply p K L, ContinuousMulEquiv.apply_symm_apply]

/-- A surjective absolute cyclotomic character identifies the Galois group of the full
cyclotomic tower with the p-adic units as a topological group. -/
noncomputable def cyclotomicTowerCharacterEquiv
    (hK : Function.Surjective (localCyclotomicCharacter p K)) : (F ≃ₐ[K] F) ≃ₜ* ℤ_[p]ˣ :=
  (cyclotomicTowerCharacterEquivRange p K L).trans
    (((ContinuousMulEquiv.refl ℤ_[p]ˣ).ofSubgroups (localCyclotomicCharacter p K).range ⊤ (by
      -- The identity equivalence induces the identity homomorphism on the ambient units.
      change (localCyclotomicCharacter p K).range.map (MonoidHom.id _) = ⊤
      rw [Subgroup.map_id, MonoidHom.range_eq_top]
      exact hK)).trans Subgroup.topContinuousMulEquiv)

/-- In the surjective case the equivalence acts by the cyclotomic character. -/
@[simp]
theorem cyclotomicTowerCharacterEquiv_apply
    (hK : Function.Surjective (localCyclotomicCharacter p K)) (σ : F ≃ₐ[K] F) :
    cyclotomicTowerCharacterEquiv p K L hK σ = χ σ := by
  simp only [cyclotomicTowerCharacterEquiv, ContinuousMulEquiv.trans_apply,
    Subgroup.topContinuousMulEquiv_apply, ContinuousMulEquiv.coe_ofSubgroups_apply,
    ContinuousMulEquiv.refl_apply, cyclotomicTowerCharacterEquivRange_apply]

/-- The inverse equivalence gives the automorphism with the prescribed character. -/
@[simp high] -- Simplify the inverse before expanding `cyclotomicTowerCharacter_apply`.
theorem cyclotomicTowerCharacter_cyclotomicTowerCharacterEquiv_symm
    (hK : Function.Surjective (localCyclotomicCharacter p K)) (u : ℤ_[p]ˣ) :
    χ ((cyclotomicTowerCharacterEquiv p K L hK).symm u) = u := by
  rw [← cyclotomicTowerCharacterEquiv_apply _ _ _ hK, ContinuousMulEquiv.apply_symm_apply]

section Subgroup

variable {S : Subgroup ℤ_[p]ˣ} (hS : S ≤ (localCyclotomicCharacter p K).range)

local notation "H" => S.comap (cyclotomicTowerCharacter p K L)

private theorem map_characterComap :
    (H).map (cyclotomicTowerCharacterEquivRange p K L).toMulEquiv.toMonoidHom =
      S.subgroupOf (localCyclotomicCharacter p K).range := by
  ext u
  rw [Subgroup.mem_map_equiv, Subgroup.mem_comap, Subgroup.mem_subgroupOf]
  -- The multiplicative and continuous inverse equivalences have the same underlying map.
  change χ ((cyclotomicTowerCharacterEquivRange p K L).symm u) ∈ S ↔
    (u : ℤ_[p]ˣ) ∈ S
  rw [cyclotomicTowerCharacter_cyclotomicTowerCharacterEquivRange_symm]

include hS

/-- A subgroup of the absolute character image is topologically isomorphic to its preimage
under the cyclotomic tower character, with the subspace topologies. -/
noncomputable def cyclotomicTowerComapCharacterEquiv : H ≃ₜ* S :=
  ((cyclotomicTowerCharacterEquivRange p K L).ofSubgroups H
    (S.subgroupOf (localCyclotomicCharacter p K).range)
    (map_characterComap p K L)).trans (Subgroup.subgroupOfContinuousMulEquivOfLe hS)

/-- The subgroup-preimage equivalence acts by the tower character. -/
@[simp]
theorem cyclotomicTowerComapCharacterEquiv_apply (σ : H) :
    (cyclotomicTowerComapCharacterEquiv p K L hS σ : ℤ_[p]ˣ) = χ σ := by
  simp only [cyclotomicTowerComapCharacterEquiv, ContinuousMulEquiv.trans_apply,
    Subgroup.subgroupOfContinuousMulEquivOfLe_apply]
  -- The subgroup-of equivalence preserves the underlying unit, removing one subtype layer.
  change (((cyclotomicTowerCharacterEquivRange p K L).ofSubgroups H
    (S.subgroupOf (localCyclotomicCharacter p K).range)
    (map_characterComap p K L) σ : (localCyclotomicCharacter p K).range) : ℤ_[p]ˣ) = χ σ
  rw [ContinuousMulEquiv.coe_ofSubgroups_apply, cyclotomicTowerCharacterEquivRange_apply]

/-- The inverse subgroup-preimage equivalence has the prescribed character. -/
@[simp high] -- Simplify the inverse before expanding `cyclotomicTowerCharacter_apply`.
theorem cyclotomicTowerCharacter_cyclotomicTowerComapCharacterEquiv_symm
    (u : S) :
    χ ((cyclotomicTowerComapCharacterEquiv p K L hS).symm u : H) = u := by
  rw [← cyclotomicTowerComapCharacterEquiv_apply _ _ _ hS,
    ContinuousMulEquiv.apply_symm_apply]

end Subgroup

variable {f : ℕ} (hK : unitsPrincipal p f ≤ (localCyclotomicCharacter p K).range)

local notation "H" => Subgroup.comap (cyclotomicTowerCharacter p K L) (unitsPrincipal p f)

include hK

/-- A principal unit of exact depth gives a continuous embedding of the additive p-adic
integers into the tower Galois group as soon as the principal subgroup lies in the
character image. -/
noncomputable def cyclotomicTowerPrincipalParameterization (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) : Multiplicative ℤ_[p] →ₜ* (F ≃ₐ[K] F) :=
  (ContinuousMonoidHom.subgroupSubtype H).comp
    ((cyclotomicTowerComapCharacterEquiv p K L hK).symm.toContinuousMonoidHom.comp
      (principalUnitsEquiv hf hf₂ hw hw').toContinuousMonoidHom)

/-- Evaluation of the parameterization through the subgroup-preimage character equivalence. -/
@[simp]
theorem cyclotomicTowerPrincipalParameterization_apply (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) (z : Multiplicative ℤ_[p]) :
    cyclotomicTowerPrincipalParameterization p K L hK hf hf₂ hw hw' z =
      ((cyclotomicTowerComapCharacterEquiv p K L hK).symm
        (principalUnitsEquiv hf hf₂ hw hw' z) : H) := by
  simp only [cyclotomicTowerPrincipalParameterization, ContinuousMonoidHom.coe_comp,
    Function.comp_apply, ContinuousMulEquiv.coe_toContinuousMonoidHom,
    ContinuousMonoidHom.subgroupSubtype_apply]

/-- The parameterized automorphism has the prescribed principal-unit character. -/
theorem cyclotomicTowerCharacter_cyclotomicTowerPrincipalParameterization (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) (z : Multiplicative ℤ_[p]) :
    χ (cyclotomicTowerPrincipalParameterization p K L hK hf hf₂ hw hw' z) =
      (principalUnitsEquiv hf hf₂ hw hw' z : ℤ_[p]ˣ) := by
  rw [cyclotomicTowerPrincipalParameterization_apply,
    cyclotomicTowerCharacter_cyclotomicTowerComapCharacterEquiv_symm]

/-- The principal-unit parameterization is injective. -/
theorem cyclotomicTowerPrincipalParameterization_injective (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    Function.Injective (cyclotomicTowerPrincipalParameterization p K L hK hf hf₂ hw hw') := by
  intro x y h
  apply (principalUnitsEquiv hf hf₂ hw hw').injective
  apply Subtype.ext
  rw [← cyclotomicTowerCharacter_cyclotomicTowerPrincipalParameterization p K L hK hf hf₂ hw hw',
    ← cyclotomicTowerCharacter_cyclotomicTowerPrincipalParameterization p K L hK hf hf₂ hw hw', h]

/-- The parameterization has precisely the Galois subgroup of principal depth at least `f`
as its image. -/
theorem range_cyclotomicTowerPrincipalParameterization (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    (cyclotomicTowerPrincipalParameterization p K L hK hf hf₂ hw hw').toMonoidHom.range =
      H := by
  ext σ
  constructor
  · rintro ⟨z, rfl⟩
    apply Subgroup.mem_comap.mpr
    rw [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      cyclotomicTowerCharacter_cyclotomicTowerPrincipalParameterization]
    exact (principalUnitsEquiv hf hf₂ hw hw' z).property
  · intro hs
    refine ⟨(principalUnitsEquiv hf hf₂ hw hw').symm ⟨χ σ, Subgroup.mem_comap.mp hs⟩, ?_⟩
    apply cyclotomicTowerCharacter_injective p K L
    rw [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass,
      cyclotomicTowerCharacter_cyclotomicTowerPrincipalParameterization,
      ContinuousMulEquiv.apply_symm_apply, Subgroup.coe_mk]

/-- The additive generator one is sent to the automorphism with character `w`. -/
theorem cyclotomicTowerCharacter_cyclotomicTowerPrincipalParameterization_ofAdd_one (hf : 0 < f)
    (hf₂ : p = 2 → 2 ≤ f) {w : ℤ_[p]ˣ} (hw : w ∈ unitsPrincipal p f)
    (hw' : w ∉ unitsPrincipal p (f + 1)) :
    χ (cyclotomicTowerPrincipalParameterization p K L hK hf hf₂ hw hw'
      (Multiplicative.ofAdd 1)) = w := by
  rw [cyclotomicTowerCharacter_cyclotomicTowerPrincipalParameterization,
    principalUnitsEquiv_ofAdd_one]

end TauCeti
