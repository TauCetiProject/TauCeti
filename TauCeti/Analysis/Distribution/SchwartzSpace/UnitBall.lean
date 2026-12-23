/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# The Schwartz unit ball

This file defines the unit ball `𝔉_N` of Schwartz functions, used to normalize test functions in
the grand maximal function.

## Main declarations

* `TauCeti.schwartzUnitBall`: the unit ball `𝔉_N` of Schwartz functions with
  `SchwartzMap.seminorm ℝ k m φ ≤ 1` for `k, m ≤ N`, with membership, antitonicity, and
  two-sided comparison with the `(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖` normalization.
-/

public section

namespace TauCeti

open scoped SchwartzMap


variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The unit ball `𝔉_N` of `𝓢(E, G)` with `SchwartzMap.seminorm ℝ k m φ ≤ 1` for `k, m ≤ N`. -/
def schwartzUnitBall (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (N : ℕ) : Set 𝓢(E, G) :=
  {φ | ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1}

/-- Membership in `schwartzUnitBall`. -/
@[simp]
theorem mem_schwartzUnitBall {N : ℕ} {φ : 𝓢(E, G)} :
    φ ∈ schwartzUnitBall E G N ↔
      ∀ k ≤ N, ∀ m ≤ N, SchwartzMap.seminorm ℝ k m φ ≤ 1 := Iff.rfl

/-- `schwartzUnitBall` is antitone in the order `N`. -/
@[gcongr]
theorem schwartzUnitBall_anti {M N : ℕ} (hMN : M ≤ N) :
    schwartzUnitBall E G N ⊆ schwartzUnitBall E G M :=
  fun _ hφ k hk m hm => hφ k (hk.trans hMN) m (hm.trans hMN)

/-- Every `φ ∈ schwartzUnitBall E G N` satisfies the `(1 + ‖x‖) ^ N` derivative bound
`(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ 2 ^ N` for all `m ≤ N` and `x : E`. -/
theorem one_add_norm_pow_mul_norm_iteratedFDeriv_le_of_mem_schwartzUnitBall
    {N : ℕ} {φ : 𝓢(E, G)} (hφ : φ ∈ schwartzUnitBall E G N) {m : ℕ} (hm : m ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ (2 : ℝ) ^ N := by
  have hsup : (Finset.Iic (N, m)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) φ ≤ 1 := by
    refine Seminorm.finset_sup_apply_le zero_le_one fun p hp => ?_
    rw [Finset.mem_Iic, Prod.le_def] at hp
    exact hφ p.1 hp.1 p.2 (hp.2.trans hm)
  calc (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖
      ≤ (2 : ℝ) ^ N * (Finset.Iic (N, m)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) φ :=
        φ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, m)) le_rfl le_rfl x
    _ ≤ (2 : ℝ) ^ N * 1 := by gcongr
    _ = (2 : ℝ) ^ N := mul_one _

/-- Every Schwartz function satisfying `(1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ 1` for all
`m ≤ N` and `x : E` belongs to `schwartzUnitBall E G N`. -/
theorem mem_schwartzUnitBall_of_one_add_norm_pow_mul_norm_iteratedFDeriv_le
    {N : ℕ} {φ : 𝓢(E, G)}
    (hφ : ∀ m ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ ≤ 1) :
    φ ∈ schwartzUnitBall E G N := by
  intro k hk m hm
  refine SchwartzMap.seminorm_le_bound ℝ k m φ zero_le_one fun x => ?_
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m φ x‖
      ≤ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m φ x‖ := by
        gcongr
        exact le_add_of_nonneg_left zero_le_one
    _ ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m φ x‖ := by
        gcongr
        exact le_add_of_nonneg_right (norm_nonneg x)
    _ ≤ 1 := hφ m hm x

end TauCeti
