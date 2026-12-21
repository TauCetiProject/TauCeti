/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Vanishing of weighted bilateral sequences

The theorem `TauCeti.eq_zero_of_summable_norm_mul_zpow_of_backward_recurrence` shows that a
bilateral sequence `a : ℤ → E` vanishes if its weights `‖a j‖ * r ^ j` are summable for all
sufficiently large radii `r` and it satisfies `a k = q ^ (k + d) • T (a (k + d))` for a continuous
linear map `T`, a positive step `d`, and `‖q‖ ≤ 1`. The theorem
`eqOn_zero_of_differentiableOn_rescale_mul_eq_pow_smul` applies this result to Laurent coefficients
of holomorphic solutions of `X(qz)B = z^d A X(z)` on `ℂˣ`.
-/

public section

open Filter

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]
  {q : 𝕜ˣ} {T : E →L[𝕜] E} {d : ℕ} {a : ℤ → E}

private theorem norm_le_opNorm_pow_mul_of_zpow_mul_rec (hq : ‖(q : 𝕜)‖ ≤ 1)
    (hrec : ∀ k : ℤ, a k = (q : 𝕜) ^ (k + d) • T (a (k + d)))
    (k : ℤ) (hk : 0 ≤ k) (N : ℕ) : ‖a k‖ ≤ ‖T‖ ^ N * ‖a (k + N * d)‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hqp : ‖(q : 𝕜)‖ ^ (k + N * d + d) ≤ 1 := by
      exact zpow_le_one₀ (norm_pos_iff.mpr (Units.ne_zero q)) hq (by positivity)
    calc ‖a k‖ ≤ ‖T‖ ^ N * ‖a (k + N * d)‖ := ih
      _ = ‖T‖ ^ N * (‖(q : 𝕜)‖ ^ (k + N * d + d) * ‖T (a (k + N * d + d))‖) := by
        rw [hrec (k + N * d), norm_smul, norm_zpow]
      _ ≤ ‖T‖ ^ N * (1 * (‖T‖ * ‖a (k + N * d + d)‖)) := by gcongr; exact T.le_opNorm _
      _ = ‖T‖ ^ (N + 1) * ‖a (k + (N + 1 : ℕ) * d)‖ := by push_cast; ring_nf

private theorem eq_zero_of_summable_norm_mul_zpow_of_nonneg (hd : 0 < d)
    (hsum : ∀ᶠ r : ℝ in atTop, Summable fun j : ℤ ↦ ‖a j‖ * r ^ j)
    (k : ℤ) (hk : 0 ≤ k) (hbound : ∀ N : ℕ, ‖a k‖ ≤ ‖T‖ ^ N * ‖a (k + N * d)‖) :
    a k = 0 := by
  obtain ⟨r, hr, hsum_r⟩ := ((eventually_ge_atTop (max 1 ‖T‖)).and hsum).exists
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hTr : ‖T‖ ≤ r := (le_max_right _ _).trans hr
  let i (N : ℕ) : ℤ := k + N * d
  have hi : Function.Injective i := by
    intro N M h
    have he := add_left_cancel (show k + (N : ℤ) * d = k + (M : ℤ) * d from h)
    exact_mod_cast mul_right_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne') he
  have hle (N : ℕ) : ‖a k‖ ≤ ‖a (i N)‖ * r ^ (i N) := by
    have hpow : ‖T‖ ^ N ≤ r ^ (i N) := calc
      _ ≤ r ^ N := pow_le_pow_left₀ (norm_nonneg T) hTr N
      _ = r ^ (N : ℤ) := (zpow_natCast r N).symm
      _ ≤ r ^ (i N) := zpow_le_zpow_right₀ hr1 (by
        have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
        dsimp [i]
        nlinarith [hd'])
    rw [mul_comm]
    exact (hbound N).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
  exact norm_le_zero_iff.mp (ge_of_tendsto' (hsum_r.comp_injective hi).tendsto_atTop_zero hle)

/-- A bilateral sequence with summable weights `‖a j‖ * r ^ j` for all sufficiently large `r`
vanishes if it satisfies a backward recurrence of positive step `d` with a continuous linear map
and powers of `q` with `‖q‖ ≤ 1`. -/
theorem eq_zero_of_summable_norm_mul_zpow_of_backward_recurrence (hq : ‖(q : 𝕜)‖ ≤ 1) (hd : 0 < d)
    (hsum : ∀ᶠ r : ℝ in atTop, Summable fun j : ℤ ↦ ‖a j‖ * r ^ j)
    (hrec : ∀ k : ℤ, a k = (q : 𝕜) ^ (k + d) • T (a (k + d))) : ∀ k : ℤ, a k = 0 := by
  have hshift (N : ℕ) : ∀ m : ℤ, 0 ≤ m + N * d → a m = 0 := by
    induction N with
    | zero =>
      intro m hm
      have hm' : 0 ≤ m := by simpa using hm
      exact eq_zero_of_summable_norm_mul_zpow_of_nonneg hd hsum m hm'
        (norm_le_opNorm_pow_mul_of_zpow_mul_rec hq hrec m hm')
    | succ N ih =>
      intro m hm; rw [hrec m, ih (m + d) (by push_cast at hm; linarith), map_zero, smul_zero]
  intro k
  exact hshift (-k).toNat k
    (by nlinarith [Int.self_le_toNat (-k), show (1 : ℤ) ≤ d by exact_mod_cast hd])

end TauCeti
