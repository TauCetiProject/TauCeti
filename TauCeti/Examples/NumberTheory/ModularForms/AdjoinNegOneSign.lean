/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Checks for the central character on `±Γ`

* At level `N ≥ 3`, `-I ∉ Γ₁(N)`, so the sign indicator of `Γ₁(N)` is a character of `±Γ₁(N)`
  with kernel `Γ₁(N)` and value `-1` at `-I`. Its `k`-th power takes the value `(-1)ᵏ` at `-I`,
  the value forced by the slash action of `-I` in weight `k`.
* At level `2`, `-I ∈ Γ₁(2)`, so `±Γ₁(2) = Γ₁(2)` and the character is trivial.
* A modular form of weight `1` on `Γ₁(N)` transforms under `±Γ₁(N)` by that character. For
  instance `-T` acts on a weight-one form on `Γ₁(3)` by `-1`: the form has skew-period `1` in the
  sense of Diamond–Shurman, §3.2.
-/

public section

open ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.Examples.AdjoinNegOneSign

/-- For `N ≥ 3`, the sign indicator of `Γ₁(N)` is a character of `±Γ₁(N)` with kernel `Γ₁(N)`,
whose `k`-th power is `(-1)ᵏ` at `-I`. -/
example {N : ℕ} (hN : 3 ≤ N) (k : ℤ) :
    (((Gamma1 N).subgroupOf (Gamma1 N).adjoinNegOne).signIndicatorHom
        (Gamma1 N).index_subgroupOf_adjoinNegOne_dvd_two).ker =
        (Gamma1 N).subgroupOf (Gamma1 N).adjoinNegOne ∧
      ((((Gamma1 N).subgroupOf (Gamma1 N).adjoinNegOne).signIndicatorHom
        (Gamma1 N).index_subgroupOf_adjoinNegOne_dvd_two
          ⟨-1, (Gamma1 N).neg_one_mem_adjoinNegOne⟩ : ℤ) : ℂ) ^ k = (-1) ^ k := by
  have h : (⟨-1, (Gamma1 N).neg_one_mem_adjoinNegOne⟩ : (Gamma1 N).adjoinNegOne) ∉
      (Gamma1 N).subgroupOf (Gamma1 N).adjoinNegOne :=
    fun h ↦ neg_one_notMem_Gamma1 hN (Subgroup.mem_subgroupOf.mp h)
  exact ⟨Subgroup.ker_signIndicatorHom _ _, by simp [Subgroup.signIndicator_of_notMem _ h]⟩

/-- At level `2` the character is trivial, since `-I ∈ Γ₁(2)`. -/
example (γ : (Gamma1 2).adjoinNegOne) :
    ((Gamma1 2).subgroupOf (Gamma1 2).adjoinNegOne).signIndicatorHom
      (Gamma1 2).index_subgroupOf_adjoinNegOne_dvd_two γ = 1 := by
  have h1 : (-1 : SL(2, ℤ)) ∈ Gamma1 2 := neg_one_mem_Gamma1_iff.mpr dvd_rfl
  have h : (γ : SL(2, ℤ)) ∈ Gamma1 2 := by
    rcases Subgroup.mem_adjoinNegOne_iff.mp γ.property with h | h
    · exact h
    · simpa using mul_mem h1 h
  simp [Subgroup.signIndicator_of_mem _ (Subgroup.mem_subgroupOf.mpr h)]

/-- A modular form of weight `1` on `Γ₁(N)` transforms under `±Γ₁(N)` by the sign indicator. -/
example {N : ℕ} (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) {γ : SL(2, ℤ)}
    (hγ : γ ∈ (Gamma1 N).adjoinNegOne) :
    ⇑f ∣[(1 : ℤ)] γ = (((Gamma1 N).signIndicator γ : ℤ) : ℂ) • ⇑f := by
  simpa using TauCeti.ModularForm.slash_eq_zpow_signIndicator_smul
    (SlashInvariantFormClass.SL_slash_eq f) hγ

/-- On a weight-one form on `Γ₁(3)`, the element `-T ∈ ±Γ₁(3)` acts by `-1`. -/
example (f : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) :
    ⇑f ∣[(1 : ℤ)] (-ModularGroup.T) = -⇑f := by
  have hT : -ModularGroup.T ∉ Gamma1 3 := fun h ↦
    neg_one_notMem_Gamma1 le_rfl (by simpa using mul_mem h (inv_mem (T_zpow_mem_Gamma1 3 1)))
  have hmem : -ModularGroup.T ∈ (Gamma1 3).adjoinNegOne :=
    Subgroup.mem_adjoinNegOne_iff.mpr (Or.inr (by simp))
  have h := TauCeti.ModularForm.slash_eq_zpow_signIndicator_smul (k := 1)
    (SlashInvariantFormClass.SL_slash_eq f) hmem
  rw [Subgroup.signIndicator_of_notMem _ hT] at h
  simpa using h

end TauCeti.Examples.AdjoinNegOneSign
