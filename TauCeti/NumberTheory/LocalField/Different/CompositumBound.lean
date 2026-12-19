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
depth of n in L/K. Hilbert's formula gives the relative different exponent bound
`e(M/L) * (ψ(L/K, n) + 1)`, where `ψ` is the inverse Herbrand function.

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

/-- If the upper filtration of the auxiliary extension `N/K` is trivial at `n`, the relative
different exponent of `M/L` is at most `e(M/L) * (ψ(L/K, n) + 1)`, where `ψ(L/K, n)` is the
integral inverse Herbrand value of `L/K` at `n`. -/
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

/-- With valuations normalized by the residue prime, the relative different exponent divided by
the absolute ramification index of `M` is at most `(ψ(L/K, n) + 1)` divided by the absolute
ramification index of `L`, where `ψ(L/K, n)` is the integral inverse Herbrand value of `L/K`.
The relative ramification index cancels from the bound. -/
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
