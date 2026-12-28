/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Bimatrix.Approximate
public import TauCeti.GameTheory.KUniform
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# Small-support equilibria near a given bimatrix equilibrium

At an exact equilibrium, every action in a player's support is a best response. Redistributing
weight within that support leaves the player's payoff unchanged against the original opponent.
In a finite bimatrix game, we use `TauCeti.exists_isKUniform_abs_sub_le` to sample each
opponent's strategy while controlling the payoffs of all pure responses at once. Each player's
payoffs need only lie in `[0, 1]` against actions in the opponent's original support.
An error of at most `ε / 2` in those payoffs changes their average by at most `ε / 2` and the
gap between any two by at most `ε`.

## Main results

* `Matrix.exists_isKUniform_near_isApproxNash_zero_of_mem_Icc_on_support` gives a `k`-uniform
  `ε`-well-supported equilibrium inside the supports of a given exact equilibrium, with each
  payoff within `ε / 2` of its original value, under the support bounds above, `ε ≥ 0` and
  `k * ε ^ 2 > 2 * log (2 * max m n)` in an `m` by `n` game.
* `Matrix.exists_isKUniform_near_isApproxNash_zero` specializes this to games with all payoffs
  in `[0, 1]` and `ε > 0`.

## References

* R. J. Lipton, E. Markakis and A. Mehta, *Playing large games using simple strategies*,
  Proceedings of the 4th ACM Conference on Electronic Commerce (2003), 36–41, for approximate
  equilibria with supports of logarithmic size. Here we bound the loss of each played action
  against a best response and the change in each player's payoff.
-/

public section

open TauCeti

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Let `(xs, ys)` be an exact equilibrium of an `m` by `n` game. Suppose each player's payoffs
lie in `[0, 1]` against every action in the opponent's equilibrium support.
If `ε ≥ 0` and `2 * log (2 * max m n) < k * ε ^ 2`, there is a `k`-uniform `ε`-well-supported
equilibrium inside its supports, with both expected payoffs within `ε / 2` of the originals. -/
theorem exists_isKUniform_near_isApproxNash_zero_of_mem_Icc_on_support
    [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix ι κ ℝ} {xs : ι → ℝ} {ys : κ → ℝ}
    (hA : ∀ a b, ys b ≠ 0 → A a b ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ a b, xs a ≠ 0 → B a b ∈ Set.Icc (0 : ℝ) 1)
    (hne : IsApproxNash A B 0 xs ys) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hk : 2 * Real.log (2 * max (Fintype.card ι) (Fintype.card κ)) < k * ε ^ 2) :
    ∃ x y, IsKUniform k x ∧ IsKUniform k y ∧ (∀ a, x a ≠ 0 → xs a ≠ 0) ∧
      (∀ b, y b ≠ 0 → ys b ≠ 0) ∧ IsWellSupportedNash A B ε x y ∧
      |x ⬝ᵥ (A *ᵥ y) - xs ⬝ᵥ (A *ᵥ ys)| ≤ ε / 2 ∧
      |x ⬝ᵥ (B *ᵥ y) - xs ⬝ᵥ (B *ᵥ ys)| ≤ ε / 2 := by
  obtain ⟨hxs, hys, hr, hc⟩ :=
    isWellSupportedNash_iff.1 (isApproxNash_zero_iff_isWellSupportedNash.1 hne)
  have hlog {n : ℕ} (hn : n ≤ max (Fintype.card ι) (Fintype.card κ)) :
      Real.log (2 * n : ℕ) < 2 * k * (ε / 2) ^ 2 := by
    refine (Real.log_natCast_le_log_natCast (Nat.mul_le_mul_left 2 hn)).trans_lt ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hk]
  have hhalf := div_nonneg hε zero_le_two
  obtain ⟨y, huy, hy, hsy, hAy⟩ := exists_isKUniform_abs_sub_le A.row
    (fun a b hb ↦ by simpa only [row_apply] using hA a b hb) hys hhalf (hlog (le_max_left ..))
  obtain ⟨x, hux, hx, hsx, hxB⟩ := exists_isKUniform_abs_sub_le B.col
    (fun b a ha ↦ by simpa only [col_apply] using hB a b ha) hxs hhalf (hlog (le_max_right ..))
  have hrow (a : ι) : |(A *ᵥ y) a - (A *ᵥ ys) a| ≤ ε / 2 := by
    simpa only [mulVec_apply, dotProduct_comm (A.row a)] using hAy a
  have hcol (b : κ) : |(x ᵥ* B) b - (xs ᵥ* B) b| ≤ ε / 2 := by
    simpa only [vecMul_apply] using hxB b
  -- The samples still play only best responses against the original opponents.
  simp only [add_zero] at hr hc
  have hr' (a : ι) (ha : 0 < x a) :=
    hr a (lt_of_le_of_ne ((mem_simplex_iff.1 hxs).1 a) (hsx a ha.ne').symm)
  have hc' (b : κ) (hb : 0 < y b) :=
    hc b (lt_of_le_of_ne ((mem_simplex_iff.1 hys).1 b) (hsy b hb.ne').symm)
  refine ⟨x, y, hux, huy, hsx, hsy, isWellSupportedNash_iff.2 ⟨hx, hy,
    le_add_of_forall_pos_of_abs_sub_le hr' hrow, le_add_of_forall_pos_of_abs_sub_le hc' hcol⟩,
    ?_, ?_⟩
  · rw [dotProduct_eq_of_forall_pos hxs hx hr hr']
    exact abs_dotProduct_sub_dotProduct_le_of_mem_simplex hx fun a _ ↦ hrow a
  · simp only [dotProduct_mulVec, dotProduct_comm (x ᵥ* B), dotProduct_comm (xs ᵥ* B)]
    rw [dotProduct_eq_of_forall_pos hys hy hc hc']
    exact abs_dotProduct_sub_dotProduct_le_of_mem_simplex hy fun b _ ↦ hcol b

/-- In an `m` by `n` game with payoffs in `[0, 1]`, let `(xs, ys)` be an exact equilibrium.
If `ε > 0` and `2 * log (2 * max m n) < k * ε ^ 2`, there is a `k`-uniform `ε`-well-supported
equilibrium inside its supports, with both expected payoffs within `ε / 2` of the originals. -/
theorem exists_isKUniform_near_isApproxNash_zero [DecidableEq ι] [DecidableEq κ]
    {A B : Matrix ι κ ℝ}
    (hA : ∀ a b, A a b ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ a b, B a b ∈ Set.Icc (0 : ℝ) 1)
    {xs : ι → ℝ} {ys : κ → ℝ} (hne : IsApproxNash A B 0 xs ys) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : 2 * Real.log (2 * max (Fintype.card ι) (Fintype.card κ)) < k * ε ^ 2) :
    ∃ x y, IsKUniform k x ∧ IsKUniform k y ∧ (∀ a, x a ≠ 0 → xs a ≠ 0) ∧
      (∀ b, y b ≠ 0 → ys b ≠ 0) ∧ IsWellSupportedNash A B ε x y ∧
      |x ⬝ᵥ (A *ᵥ y) - xs ⬝ᵥ (A *ᵥ ys)| ≤ ε / 2 ∧
      |x ⬝ᵥ (B *ᵥ y) - xs ⬝ᵥ (B *ᵥ ys)| ≤ ε / 2 :=
  exists_isKUniform_near_isApproxNash_zero_of_mem_Icc_on_support
    (fun a b _ ↦ hA a b) (fun a b _ ↦ hB a b) hne hε.le hk

end Matrix
