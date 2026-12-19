/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# A factorial cutoff for the small-height determinant method

For an affine unit equation in `n` variables, the determinant method uses square
matrices of augmented solution rows. For matrices of size `m`, the generic
determinant has degree `m`, with at most `m!` monomials and coefficient length
at most `m!`. A factorial cutoff `N` serves all sizes through `n + 1`: it
allows the power-vanishing argument at the height threshold of Evertse,
Schlickewei and Schmidt, and the product of the ensuing ratio-cover bounds
`(m!)² N!` fits their cardinal bound.

The height threshold and cardinal bound are those of *Linear equations in
variables which lie in a multiplicative group*, Proposition 11.1. The use of
determinants for small points follows Bombieri and Zannier, *Algebraic points
on subvarieties of G_m^n*, Theorem 1.
-/

public section

open Finset Real

namespace TauCeti

private theorem two_mul_factorial_succ_le_four_mul_pow {n : ℕ} (hn : 0 < n) :
    2 * (n + 1).factorial ≤ (4 * n) ^ n := by
  have hsucc : n + 1 ≤ 2 ^ n := n.lt_two_pow_self
  calc
    2 * (n + 1).factorial = 2 * (n + 1) * n.factorial := by
      rw [Nat.factorial_succ, mul_assoc]
    _ ≤ 2 ^ n * 2 ^ n * n ^ n := by
      gcongr
      · exact (by omega : 2 ≤ n + 1).trans hsucc
      · exact Nat.factorial_le_pow n
    _ = (4 * n) ^ n := by norm_num [← mul_pow]

private theorem log_factorial_add_height_lt {m N : ℕ} {Q : ℝ}
    (hm : 2 * m.factorial ≤ N) (hQ : (N.factorial : ℝ) * (N : ℝ) ^ 3 ≤ Q) :
    log (m.factorial : ℝ) +
      (N.factorial * m.factorial + 1 : ℕ) * (m : ℝ) ^ 2 * Q⁻¹ < log (N + 1 : ℝ) := by
  have hm' : 2 * (m.factorial : ℝ) ≤ N := by exact_mod_cast hm
  have hmf : (m : ℝ) ≤ m.factorial := by exact_mod_cast m.self_le_factorial
  have hf : 0 < (m.factorial : ℝ) := by positivity
  have hprod : 1 ≤ (N.factorial : ℝ) * m.factorial := by
    exact_mod_cast (by positivity : 0 < N.factorial * m.factorial)
  have herror : 2 * ((N.factorial * m.factorial + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 ≤ Q := by
    calc
      _ ≤ 2 * (2 * ((N.factorial : ℝ) * m.factorial)) * (m.factorial : ℝ) ^ 2 := by
        push_cast
        gcongr
        linarith
      _ = 4 * ((N.factorial : ℝ) * (m.factorial : ℝ) ^ 3) := by ring
      _ ≤ 8 * ((N.factorial : ℝ) * (m.factorial : ℝ) ^ 3) := by
        gcongr
        norm_num
      _ = (N.factorial : ℝ) * (2 * (m.factorial : ℝ)) ^ 3 := by ring
      _ ≤ _ := (by gcongr : (N.factorial : ℝ) * (2 * (m.factorial : ℝ)) ^ 3 ≤
        (N.factorial : ℝ) * (N : ℝ) ^ 3).trans hQ
  have hNpos : 0 < (N : ℝ) := (mul_pos two_pos hf).trans_le hm'
  have hQpos : 0 < Q := (by positivity : 0 < (N.factorial : ℝ) * (N : ℝ) ^ 3).trans_le hQ
  have hheight : ((N.factorial * m.factorial + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 * Q⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hQpos]
    linarith
  have hlog := log_le_log (mul_pos two_pos hf) (hm'.trans (le_add_of_nonneg_right zero_le_one))
  rw [log_mul two_ne_zero hf.ne'] at hlog
  linarith [log_two_gt_d9]

/-- A common positive factorial cutoff for the small-height determinant method in
all matrix sizes up to `n + 1`. The first bound allows power-vanishing for `m`
augmented rows of height at most `exp ((4n)^(3n))⁻¹` each. The second bounds the
product of the coordinate-ratio cover sizes over the arities of the induction. -/
theorem exists_factorial_cutoff_for_small_height_determinant {n : ℕ} (hn : 0 < n) :
    ∃ N : ℕ, 0 < N ∧
      (∀ m ≤ n + 1, log (m.factorial : ℝ) +
        (N.factorial * m.factorial + 1 : ℕ) * (m : ℝ) ^ 2 *
          (exp ((4 * n : ℝ) ^ (3 * n)))⁻¹ < log (N + 1 : ℝ)) ∧
      ((∏ m ∈ Ico 3 (n + 2), m.factorial ^ 2 * N.factorial : ℕ) : ℝ) ≤
        exp ((4 * n : ℝ) ^ (3 * n)) := by
  let N := (4 * n) ^ n
  let B := N.factorial * N ^ 3
  have hN : 4 * n ≤ N := le_self_pow (by omega) (by omega : n ≠ 0)
  have hNpos : 0 < N := by omega
  have hBpos : 0 < B := by positivity
  have hm (m : ℕ) (hm : m ≤ n + 1) : 2 * m.factorial ≤ N :=
    (Nat.mul_le_mul_left 2 (Nat.factorial_le hm)).trans
      (two_mul_factorial_succ_le_four_mul_pow hn)
  -- One bound controls both the height amplification and every ratio-cover factor.
  have hBpow : ((B ^ n : ℕ) : ℝ) ≤ exp ((4 * n : ℝ) ^ (3 * n)) := by
    have hB : B ≤ N ^ (N + 3) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
    have hN' : (4 : ℝ) * n ≤ N := by exact_mod_cast hN
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    calc
      _ ≤ ((N : ℝ) ^ (N + 3)) ^ n := by
        gcongr
        exact_mod_cast hB
      _ = (N : ℝ) ^ ((N + 3) * n) := by rw [pow_mul]
      _ ≤ exp (((N + 3) * n : ℕ) * (N : ℝ)) := pow_le_exp_mul (by positivity) _
      _ ≤ _ := by
        rw [exp_le_exp, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        calc
          _ ≤ (2 * (N : ℝ)) * ((N : ℝ) / 2) * N := by
            gcongr <;> linarith
          _ = (N : ℝ) ^ 3 := by ring
          _ = _ := by simp only [N, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, ← pow_mul,
            mul_comm n 3]
  refine ⟨N, hNpos, fun m h ↦ log_factorial_add_height_lt (hm m h) ?_, ?_⟩
  · exact (by exact_mod_cast (le_self_pow (by omega : 1 ≤ B) (by omega : n ≠ 0)) :
      (N.factorial : ℝ) * (N : ℝ) ^ 3 ≤ ((B ^ n : ℕ) : ℝ)).trans hBpow
  refine (Nat.cast_le.mpr ?_).trans hBpow
  calc
    _ ≤ B ^ (Ico 3 (n + 2)).card := Finset.prod_le_pow_card _ _ _ fun m hmI ↦ by
      have hfac := hm m (Nat.le_of_lt_succ (mem_Ico.mp hmI).2)
      have hfac' : m.factorial ≤ N := by omega
      calc
        _ ≤ N ^ 2 * N.factorial := by gcongr
        _ ≤ B := by
          rw [mul_comm (N ^ 2)]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hNpos (by decide))
    _ ≤ B ^ n := Nat.pow_le_pow_right hBpos (by rw [Nat.card_Ico]; omega)

end TauCeti
