/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.LocalField.Unramified.Character
import TauCeti.NumberTheory.LocalField.DiscreteValuation
/-! # Restricting unramified characters

For nonarchimedean local fields with compatible valuations, restriction raises the parameter
to the ramification index. In a ramified quadratic extension valuation parity upstairs
is trivial on the multiplicative group of the base, even without a chosen valuation on the base. -/
public section
open ValuativeRel
namespace TauCeti
variable (K : Type*) [Field K] (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] {G : Type*} [Group G] [TopologicalSpace G]
/-- Restriction to the base raises the unramified parameter to the ramification index. -/
theorem unramifiedCharacter_algebraMap [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [ValuativeExtension K L] (a : G) (x : Kˣ) :
    unramifiedCharacter L a (Units.map (algebraMap K L : K →* L) x) =
      unramifiedCharacter K (a ^ ramificationIndex K L) x := by
  rw [unramifiedCharacter_apply, unramifiedCharacter_apply,
    toAdd_normalizedValuation_algebraMap, zpow_mul, zpow_natCast]
/-- An unramified character restricts trivially if its parameter has order dividing the
ramification index. No valuation on the base field is required. -/
theorem unramifiedCharacter_algebraMap_eq_one_of_orderOf_dvd_ramificationIndex
    (a : G) (ha : orderOf a ∣ ramificationIndex K L) (x : Kˣ) :
    unramifiedCharacter L a (Units.map (algebraMap K L : K →* L) x) = 1 := by
  have h : ((normalizedValuation L).comp (Units.map (algebraMap K L : K →* L))).range ≤
      (zpowersHom G a).ker := by
    rwa [IsCyclic.subgroup_le_iff_index_dvd, Subgroup.index_ker, Subgroup.range_zpowersHom,
      Nat.card_zpowers, ← ramificationIndex_def]
  rw [unramifiedCharacter_apply, ← zpowersHom_apply, ← MonoidHom.mem_ker]
  exact h (MonoidHom.mem_range.mpr ⟨x, MonoidHom.comp_apply _ _ x⟩)
/-- In a ramified quadratic extension valuation parity is trivial on base field elements. -/
theorem unramifiedCharacter_neg_one_algebraMap_eq_one_of_not_isUnramified_of_isQuadraticExtension
    [Algebra.IsQuadraticExtension K L] (hr : ¬ IsUnramified K L) (x : Kˣ) :
    unramifiedCharacter L (-1 : ℤˣ) (Units.map (algebraMap K L : K →* L) x) = 1 := by
  have hp := (valuation L).ramificationIdx_pos (K := K)
  have he := (valuation L).ramificationIdx_le_finrank (K := K)
  rw [ramificationIdx_valuation_eq_ramificationIndex] at hp he
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at he
  rw [isUnramified_iff_ramificationIndex_eq_one] at hr
  apply unramifiedCharacter_algebraMap_eq_one_of_orderOf_dvd_ramificationIndex
  simp [show ramificationIndex K L = 2 by omega, ringChar.eq_zero]
end TauCeti
