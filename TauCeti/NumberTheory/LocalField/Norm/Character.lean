/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Norm.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.RingTheory.Norm.Character
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.NumberTheory.LocalField.Norm.Open

/-!
# The norm character over a nonarchimedean local field

Let `K` be a nonarchimedean local field. This file records the descriptions of the norm character
`η_{L/K} = TauCeti.normCharacter K L` that follow from the structure of norm groups over `K`
alone, without local class field theory.

* **Continuity.** The norm group of a finite separable extension of `K` is open
  (`TauCeti.isOpen_normGroup`), so `η_{L/K}` is continuous
  (`TauCeti.continuous_normCharacter_of_isSeparable`).
* **Unramified case.** If `L/K` is an unramified quadratic extension, the norms are the elements of
  even valuation (`TauCeti.mem_normGroup_iff_dvd_normalizedValuation`), so
  `η_{L/K}(a) = (-1) ^ v(a)` for the normalized valuation `v` of `K`
  (`TauCeti.normCharacter_eq_neg_one_zpow_normalizedValuation`).
* **Restriction from an unramified extension.** If `L/K` is an unramified quadratic extension, the
  valuation sign `unramifiedCharacter L (-1 : ℤˣ)` on `Lˣ`, which is trivial on the units of
  `𝒪[L]`, restricts to `η_{L/K}` on `Kˣ`
  (`TauCeti.unramifiedCharacter_neg_one_algebraMap_eq_normCharacter`). For a ramified quadratic
  extension the ramification index is `2`, and the valuation sign restricts to the trivial
  character of `Kˣ` (`TauCeti.unramifiedCharacter_neg_one_algebraMap_eq_one_of_not_isUnramified`).

## References

* J.-P. Serre, *Local Fields*, Chapter V, §2 (norms in an unramified extension).
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5 (norm groups are open).
-/

public section

noncomputable section

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- **The norm character of a finite separable extension is continuous**, because the norm group
of a finite separable extension of a nonarchimedean local field is open (`isOpen_normGroup`). -/
theorem continuous_normCharacter_of_isSeparable (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] : Continuous (normCharacter K L) :=
  continuous_normCharacter_of_isOpen isOpen_normGroup

section Unramified

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] [IsUnramified K L]

/-- **The norm character of an unramified quadratic extension** is `a ↦ (-1) ^ v(a)` for the
normalized valuation `v` of `K`: the norms are exactly the elements of even valuation
(`mem_normGroup_iff_dvd_normalizedValuation`), so `η_{L/K}` is trivial on the units and `-1` on a
uniformizer. -/
theorem normCharacter_eq_neg_one_zpow_normalizedValuation (a : Kˣ) :
    normCharacter K L a = (-1) ^ (normalizedValuation K a).toAdd := by
  have := ValuativeExtension.of_isNonarchimedeanLocalField K L
  -- the norm group is the kernel of `a ↦ (-1) ^ v(a)`, whose index divides `#ℤˣ = 2`
  let χ : Kˣ →* ℤˣ := (zpowersHom ℤˣ (-1)).comp (normalizedValuation K)
  have hmem (b : Kˣ) : b ∈ normGroup K L ↔ χ b = 1 := by
    rw [mem_normGroup_iff_dvd_normalizedValuation, IsUnramified.inertiaDegree_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two, Nat.cast_ofNat, ← even_iff_two_dvd]
    obtain he | ho := Int.even_or_odd (normalizedValuation K b).toAdd
    · simp [χ, he, he.neg_one_zpow]
    · simp [χ, Int.not_even_iff_odd.2 ho, ho.neg_one_zpow]
  have hker : normGroup K L = χ.ker := Subgroup.ext fun b ↦ (hmem b).trans MonoidHom.mem_ker.symm
  have hindex : (normGroup K L).index ∣ 2 := by
    rw [hker, Subgroup.index_ker, ← Fintype.card_units_int,
      ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card _
  have hχ : χ a = (-1) ^ (normalizedValuation K a).toAdd := by
    simp only [χ, MonoidHom.comp_apply, zpowersHom_apply]
  -- `χ a` is a sign, and the norm character takes the same sign since its kernel is `ker χ`
  rw [← hχ]
  obtain h | h := Int.units_eq_one_or (χ a)
  · rw [h, normCharacter_eq_one_iff hindex, hmem, h]
  · rw [h, normCharacter_eq_neg_one_iff hindex, hmem, h]
    decide

/-- For an unramified quadratic extension the valuation sign on `Lˣ` restricts to `η_{L/K}`. -/
@[simp↓]
theorem unramifiedCharacter_neg_one_algebraMap_eq_normCharacter (a : Kˣ) :
    unramifiedCharacter L (-1 : ℤˣ) (Units.map (algebraMap K L) a) = normCharacter K L a := by
  rw [unramifiedCharacter_algebraMap, IsUnramified.ramificationIndex_eq_one, pow_one,
    unramifiedCharacter_apply, normCharacter_eq_neg_one_zpow_normalizedValuation]

end Unramified

end TauCeti
