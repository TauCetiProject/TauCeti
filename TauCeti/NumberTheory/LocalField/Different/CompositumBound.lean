/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.LocalField.Different.Herbrand
public import TauCeti.NumberTheory.LocalField.Herbrand.UpperQuotient
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex

/-!
# A relative different bound from upper ramification

For a finite Galois compositum M of two subextensions L and N of K, the subgroup
fixing L and N is trivial. If the upper filtration of N/K is trivial at an
integer n, then the upper filtration of M/L is trivial at the inverse Herbrand
depth of n in L/K. Hilbert's formula gives a bound for the relative different.

Dividing by the absolute ramification degree cancels the relative ramification
index. These estimates are inputs to the asymptotic different bound in a ramified tower.

## References

* J.-P. Serre, *Local Fields*, Chapter IV, §1, Proposition 4 (Hilbert’s formula),
  and Chapter IV, §3 (upper numbering of quotients).
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*,
  §13.1 (Lemmas 13.1.6, 13.1.8 and 13.1.10, Proposition 13.1.9).
-/

public section

open ValuativeRel IsLocalRing TauCeti.LocalFieldsRamification IntermediateField

namespace TauCeti

section Compositum

variable (K L M N : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Field N] [ValuativeRel N] [TopologicalSpace N]
  [IsNonarchimedeanLocalField N]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [Algebra L M] [ValuativeExtension L M] [Module.Finite L M]
  [Algebra K M] [IsScalarTower K L M]
  [Algebra K N] [ValuativeExtension K N] [Module.Finite K N]
  [Algebra N M] [IsScalarTower K N M]
  [IsGalois K L] [IsGalois K N] [IsGalois K M]

/-- If the two subextensions generate the compositum, an upper ramification cutoff
of the second subextension gives a relative upper cutoff over the first. -/
theorem upperRamificationGroup_compositum_eq_bot_of_upper_eq_bot
    (hsup : (IsScalarTower.toAlgHom K L M).fieldRange ⊔
      (IsScalarTower.toAlgHom K N M).fieldRange = ⊤)
    (n : ℕ) (hN : upperRamificationGroup K N ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    haveI : Module.Finite K M := Module.Finite.trans L M
    haveI := IsGalois.tower_top_of_isGalois K L M
    upperRamificationGroup L M ⟨psiNat K L n,
      Nat.cast_mem_ramificationIndexDomain (psiNat K L n)⟩ = ⊥ := by
  have : Module.Finite K M := Module.Finite.trans L M
  have : Module.Finite N M := Module.Finite.of_restrictScalars_finite K N M
  have : ValuativeExtension K M := ValuativeExtension.trans K L M
  have := IsGalois.tower_top_of_isGalois K L M
  let v : RamificationIndexDomain := ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩
  have hv : inverseHerbrand K L v =
      ⟨psiNat K L n, Nat.cast_mem_ramificationIndexDomain (psiNat K L n)⟩ :=
    Subtype.ext (coe_psiNat K L n).symm
  rw [← hv, ← comap_restrictScalarsHom_upperRamificationGroup K L M]
  apply eq_bot_iff.mpr
  intro τ hτ
  let γ := (AlgEquiv.restrictScalarsHom (S := L) K) τ
  have hNfix : γ ∈ (IsScalarTower.toAlgHom K N M).fieldRange.fixingSubgroup := by
    rw [← AlgEquiv.ker_restrictNormalHom N]
    have hmem : AlgEquiv.restrictNormalHom N γ ∈
        (upperRamificationGroup K M v).map (AlgEquiv.restrictNormalHom N) :=
      Subgroup.mem_map_of_mem _ hτ
    rw [map_restrictNormalHom_upperRamificationGroup K N M, hN] at hmem
    exact hmem
  have hLfix : γ ∈ (IsScalarTower.toAlgHom K L M).fieldRange.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro z ⟨l, rfl⟩
    exact τ.commutes l
  have hfix : γ ∈ ((IsScalarTower.toAlgHom K L M).fieldRange ⊔
      (IsScalarTower.toAlgHom K N M).fieldRange).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    exact ⟨hLfix, hNfix⟩
  rw [hsup, IntermediateField.fixingSubgroup_top] at hfix
  apply Subgroup.mem_bot.mpr
  apply AlgEquiv.restrictScalarsHom_injective K
  rw [map_one]
  exact hfix

/-- A relative different in a compositum is bounded by the relative ramification
index times the inverse Herbrand value of an upper cutoff of the fixed auxiliary extension. -/
theorem differentExponent_compositum_le_of_upper_eq_bot
    (hsup : (IsScalarTower.toAlgHom K L M).fieldRange ⊔
      (IsScalarTower.toAlgHom K N M).fieldRange = ⊤)
    (n : ℕ) (hN : upperRamificationGroup K N ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    differentExponent L M ≤ ramificationIndex L M * (psiNat K L n + 1) := by
  have : Module.Finite K M := Module.Finite.trans L M
  have := IsGalois.tower_top_of_isGalois K L M
  exact differentExponent_le_ramificationIndex_mul_succ_of_upperRamificationGroup_eq_bot
    (upperRamificationGroup_compositum_eq_bot_of_upper_eq_bot K L M N hsup n hN)

variable (p : ℕ) [Fact p.Prime] [FinitePadicExtension L p] [FinitePadicExtension M p]
  [IsScalarTower ℚ_[p] L M]

/-- With valuations normalized by the residue prime, the relative different in a
compositum is controlled by the upper cutoff divided by the absolute ramification degree
of the base. The relative ramification degree cancels from the bound. -/
theorem differentExponent_div_absoluteRamificationIndex_le_of_upper_eq_bot
    (hsup : (IsScalarTower.toAlgHom K L M).fieldRange ⊔
      (IsScalarTower.toAlgHom K N M).fieldRange = ⊤)
    (n : ℕ) (hN : upperRamificationGroup K N ⟨n, Nat.cast_mem_ramificationIndexDomain n⟩ = ⊥) :
    (differentExponent L M : ℝ) / (absoluteRamificationIndex M p : ℝ) ≤
      ((psiNat K L n : ℝ) + 1) / (absoluteRamificationIndex L p : ℝ) := by
  have he : 0 < (ramificationIndex L M : ℝ) := by
    exact_mod_cast (ramificationIndex_pos (K := L) (L := M))
  have ha : 0 < (absoluteRamificationIndex L p : ℝ) := by
    exact_mod_cast absoluteRamificationIndex_pos L p
  have hd : (differentExponent L M : ℝ) ≤
      (ramificationIndex L M : ℝ) * ((psiNat K L n : ℝ) + 1) := by
    exact_mod_cast differentExponent_compositum_le_of_upper_eq_bot K L M N hsup n hN
  rw [absoluteRamificationIndex_tower L p M, Nat.cast_mul]
  calc
    _ ≤ ((ramificationIndex L M : ℝ) * ((psiNat K L n : ℝ) + 1)) /
        ((ramificationIndex L M : ℝ) * (absoluteRamificationIndex L p : ℝ)) :=
      div_le_div_of_nonneg_right hd (mul_nonneg he.le ha.le)
    _ = _ := by field_simp

end Compositum

end TauCeti
