/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Modular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Growth along translate-and-invert steps in the upper half-plane

A point `τ` of the upper half-plane with `Im τ ≤ 1/2` can be translated by an integer so that
`|Re τ| ≤ 1/2`, and then `|τ|² ≤ 1/4 + (Im τ)² ≤ 1/2`, so the inversion `S` at least doubles its
height. Repeating this reaches height `1/2` after at most `log₂ (1 / Im τ)` steps. A function `u`
on `ℍ` that grows by at most a factor `2 ^ A` in each step therefore satisfies
`u(τ) ≤ (Im τ)^(-A) u(τ')` for a point `τ'` of height between `1/2` and `1 / Im τ`.

This gives polynomial bounds at the real line for functions that are not invariant under
`SL₂(ℤ)` but distort under its generators in a controlled way, such as the norm of a vector-valued
modular form for a representation that need not be unitary.

## Main results

* `TauCeti.ModularGroup.exists_two_mul_im_le_im_S_smul_T_zpow_smul`: one translate-and-invert step
  at least doubles a height `Im τ ≤ 1/2`, and the new height is at most `1 / Im τ`.
* `TauCeti.ModularGroup.exists_half_le_im_and_le_rpow_mul`: the growth estimate.
-/

public section

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

namespace TauCeti.ModularGroup

/-- **One step of the reduction doubles the height.** If `Im τ ≤ 1/2`, then for some integer `n`
the point `S • T ^ n • τ` has height at least `2 Im τ` and at most `1 / Im τ`. -/
theorem exists_two_mul_im_le_im_S_smul_T_zpow_smul {τ : ℍ} (hτ : τ.im ≤ 1 / 2) :
    ∃ n : ℤ, 2 * τ.im ≤ (S • T ^ n • τ).im ∧ (S • T ^ n • τ).im ≤ τ.im⁻¹ := by
  refine ⟨-round τ.re, ?_⟩
  have hy := τ.im_pos
  have hre : (T ^ (-round τ.re) • τ).re ^ 2 ≤ 1 / 4 := by
    rw [re_T_zpow_smul, Int.cast_neg, ← sub_eq_add_neg, ← sq_abs]
    nlinarith [abs_sub_round τ.re, abs_nonneg (τ.re - round τ.re)]
  have him := im_T_zpow_smul τ (-round τ.re)
  have hnorm : Complex.normSq (T ^ (-round τ.re) • τ : ℍ) =
      (T ^ (-round τ.re) • τ).re ^ 2 + τ.im ^ 2 := by
    rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, him]
    ring
  rw [ModularGroup.im_smul_eq_div_normSq, denom_S, him, hnorm]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hy]
    nlinarith [sq_nonneg (T ^ (-round τ.re) • τ).re]

/-- **Polynomial growth along the reduction.** Let `u : ℍ → ℝ` be nonnegative with
`u (T ^ n • S • τ) ≤ 2 ^ A * u τ` for all integers `n` and all `τ`, where `A ≥ 0`. If
`Im τ ≤ 1/2`, then `u τ ≤ (Im τ)^(-A) * u τ'` for some `τ'` with `1/2 ≤ Im τ' ≤ 1 / Im τ`. -/
theorem exists_half_le_im_and_le_rpow_mul {u : ℍ → ℝ} {A : ℝ} (hA : 0 ≤ A) (hu₀ : ∀ τ, 0 ≤ u τ)
    (hu : ∀ (n : ℤ) τ, u (T ^ n • S • τ) ≤ 2 ^ A * u τ) {τ : ℍ} (hτ : τ.im ≤ 1 / 2) :
    ∃ τ' : ℍ, 1 / 2 ≤ τ'.im ∧ τ'.im ≤ τ.im⁻¹ ∧ u τ ≤ τ.im ^ (-A) * u τ' := by
  have step {τ : ℍ} (hτ : τ.im ≤ 1 / 2) :
      ∃ σ : ℍ, 2 * τ.im ≤ σ.im ∧ σ.im ≤ τ.im⁻¹ ∧ u τ ≤ 2 ^ A * u σ := by
    obtain ⟨n, hn, hn'⟩ := exists_two_mul_im_le_im_S_smul_T_zpow_smul hτ
    refine ⟨_, hn, hn', ?_⟩
    have h := hu (-n) (S • T ^ n • τ)
    rwa [← mul_smul S S, S_mul_S_eq, SL_neg_smul, one_smul, ← mul_smul, ← zpow_add,
      neg_add_cancel, zpow_zero, one_smul] at h
  -- induct on the number `m` of doublings needed to reach height `1/2`
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / 2 ≤ 2 ^ m * τ.im := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / 2 / τ.im) one_lt_two
    exact ⟨m, ((div_lt_iff₀ τ.im_pos).mp hm).le⟩
  induction m generalizing τ with
  | zero =>
    obtain ⟨σ, hσ, hσ', huσ⟩ := step hτ
    have hy : τ.im = 1 / 2 := le_antisymm hτ (by simpa using hm)
    refine ⟨σ, by linarith, hσ', ?_⟩
    rwa [hy, one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
  | succ m ih =>
    have hy := τ.im_pos
    obtain ⟨σ, hσ, hσ', huσ⟩ := step hτ
    rcases le_total (1 / 2) σ.im with h | h
    · refine ⟨σ, h, hσ', huσ.trans (mul_le_mul_of_nonneg_right ?_ (hu₀ σ))⟩
      rw [Real.rpow_neg hy.le, ← Real.inv_rpow hy.le]
      refine Real.rpow_le_rpow two_pos.le ?_ hA
      simpa using inv_anti₀ hy hτ
    · obtain ⟨τ', h1, h2, h3⟩ := ih h (by
        rw [pow_succ] at hm
        nlinarith [pow_pos (two_pos (α := ℝ)) m])
      refine ⟨τ', h1, h2.trans (inv_anti₀ hy (by linarith)), huσ.trans ?_⟩
      calc 2 ^ A * u σ ≤ 2 ^ A * ((2 * τ.im) ^ (-A) * u τ') := by
            refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by positivity) hσ (by linarith)) (hu₀ τ')
        _ = τ.im ^ (-A) * u τ' := by
            rw [Real.mul_rpow two_pos.le hy.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add two_pos,
              add_neg_cancel, Real.rpow_zero, one_mul]

end TauCeti.ModularGroup
