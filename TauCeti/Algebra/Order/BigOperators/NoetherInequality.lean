/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Noether’s inequality for multiplicities

The two numerical equalities of a homaloidal net force a strict lower bound on the sum
of the largest three multiplicities. This bound is used in chamber reduction for both
plane markings and Enriques lattices.
-/

public section

namespace TauCeti

/-- Noether’s inequality for the multiplicities of a homaloidal net. For a nonnegative
nonincreasing sequence satisfying the two numerical equalities in degree `c ≥ 2`, the
three largest multiplicities sum to more than the degree. -/
theorem noether_inequality {r : ℕ} (hr : 3 ≤ r) {c : ℤ} (hc : 2 ≤ c) {m : Fin r → ℤ}
    (hm_nonneg : ∀ i, 0 ≤ m i) (hm_anti : Antitone m)
    (hsum : ∑ i, m i = 3 * c - 3) (hsq : ∑ i, m i ^ 2 = c ^ 2 - 1) :
    c < m ⟨0, by omega⟩ + m ⟨1, by omega⟩ + m ⟨2, by omega⟩ := by
  let i0 : Fin r := ⟨0, by omega⟩; let i1 : Fin r := ⟨1, by omega⟩; let i2 : Fin r := ⟨2, by omega⟩
  let S : Finset (Fin r) := {i0, i1, i2}
  have hS_sum : ∑ i ∈ S, m i = m i0 + m i1 + m i2 := by simp [S, i0, i1, i2, add_assoc]
  have hS_sq : ∑ i ∈ S, m i ^ 2 = m i0 ^ 2 + m i1 ^ 2 + m i2 ^ 2 := by
    simp [S, i0, i1, i2, add_assoc]
  have hrem_sum : ∑ i ∈ Sᶜ, m i = 3 * c - 3 - (m i0 + m i1 + m i2) := by
    linarith [Finset.sum_add_sum_compl S m]
  have hrem_sq : ∑ i ∈ Sᶜ, m i ^ 2 = c ^ 2 - 1 - (m i0 ^ 2 + m i1 ^ 2 + m i2 ^ 2) := by
    linarith [Finset.sum_add_sum_compl S (fun i ↦ m i ^ 2)]
  have hle_i2 : ∀ i ∈ Sᶜ, m i ≤ m i2 := fun i hi ↦ hm_anti <| Fin.le_def.mpr <| by
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or, S, i0, i1, i2,
      Fin.ext_iff] at hi; dsimp [i2]; omega
  have hbound : ∑ i ∈ Sᶜ, m i ^ 2 ≤ m i2 * ∑ i ∈ Sᶜ, m i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hle_i2 i hi) (hm_nonneg i)
  rw [hrem_sq, hrem_sum] at hbound
  by_contra hnot
  have hm01 : m i2 ≤ m i1 := hm_anti (Fin.le_def.mpr (by dsimp [i1, i2]; omega))
  have hm10 : m i1 ≤ m i0 := hm_anti (Fin.le_def.mpr (by dsimp [i0, i1]; omega))
  have hm2_nonneg : 0 ≤ m i2 := hm_nonneg i2
  have hprod : 0 ≤ (m i0 - m i2) * (m i1 - m i2) := mul_nonneg (by linarith) (by linarith)
  have hm2_zero : m i2 = 0 := by
    by_contra hm2_ne; nlinarith [hprod, show 1 ≤ m i2 by omega]
  have hrem_zero : ∑ i ∈ Sᶜ, m i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ le_antisymm (hm2_zero ▸ hle_i2 i hi) (hm_nonneg i)
  linarith

end TauCeti
