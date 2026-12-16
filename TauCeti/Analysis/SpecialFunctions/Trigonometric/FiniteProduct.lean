/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm

/-!
# The finite product of `sin(πk/m)`

This file proves `∏_{k=1}^{m-1} sin(π k / m) = m / 2^{m-1}`, from the product of `1 − μ` over
the nontrivial `m`-th roots of unity `μ`.

## Main results

* `Complex.prod_one_sub_exp_two_pi_mul_I_div_pow`: `∏_{k=1}^{m-1} (1 − e^{2πik/m}) = m`.
* `Real.prod_sin_pi_mul_div`: `∏_{k=1}^{m-1} sin(π k / m) = m / 2^{m-1}`.
* `Real.prod_two_sub_two_mul_cos_pi_mul_div`: `∏_{k=1}^{n-1} (2 - 2 cos(π k / n)) = n`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, proof of Theorem 1.5.2.

The proofs of the first two results are adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Gamma/Multiplication.lean`.
-/

@[expose] public section

open Finset

open scoped Real

namespace Complex

/-- The product of `1 − μ` over the nontrivial `m`-th roots of unity `μ = e^{2πik/m}`,
`1 ≤ k ≤ m − 1`, is `m`. -/
theorem prod_one_sub_exp_two_pi_mul_I_div_pow {m : ℕ} (hm : 0 < m) :
    ∏ k ∈ range (m - 1), (1 - exp (2 * π * I / m) ^ (k + 1)) = m := by
  have hμ : IsPrimitiveRoot (exp (2 * π * I / m)) (m - 1 + 1) := by
    simpa [Nat.sub_one_add_one_eq_of_pos hm] using isPrimitiveRoot_exp m hm.ne'
  have h := hμ.prod_one_sub_pow_eq_order
  have heq : (↑(m - 1) + 1 : ℂ) = m := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_one_add_one_eq_of_pos hm]
  exact h.trans heq

/-- `exp(∑_{k<m-1} iπ(k + 1)/m) = i^(m-1)` for `m > 0`. -/
private theorem exp_sum_pi_div {m : ℕ} (hm : 0 < m) :
    exp (∑ k ∈ range (m - 1), I * π * (k + 1) / m) = I ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hm0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  have hgauss : (∑ k ∈ range n, ((k : ℂ) + 1)) * 2 = n * (n + 1) := by
    have h := sum_range_id_mul_two (n + 1)
    rw [sum_range_succ', Nat.add_sub_cancel, add_zero] at h
    have hc : ((∑ k ∈ range n, (k + 1) : ℕ) : ℂ) * 2 = ((n + 1) * n : ℕ) := by
      exact_mod_cast h
    push_cast at hc
    linear_combination hc
  have hsum : ∑ k ∈ range n, I * π * (k + 1) / ((n + 1 : ℕ) : ℂ) = n * (π / 2 * I) := by
    rw [← Finset.sum_div, ← mul_sum, div_eq_iff hm0]
    push_cast
    linear_combination (I * π / 2) * hgauss
  rw [Nat.add_sub_cancel, hsum, exp_natCast_mul, exp_pi_div_two_mul_I]

/-- With `ω = e^(2πi/m)`: `1 - ω^(k+1) = -2i e^(iπ(k+1)/m) sin(π(k + 1)/m)`. -/
private theorem one_sub_root_eq_sin {m k : ℕ} (hm : 0 < m) :
    (1 : ℂ) - exp (2 * π * I / m) ^ (k + 1) =
      -2 * I * exp (I * π * (k + 1) / m) * (Real.sin (π * (k + 1 : ℝ) / m) : ℂ) := by
  have hpow : exp (2 * π * I / m) ^ (k + 1) = exp (I * (2 * π * (k + 1) / m)) := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hid := one_sub_exp_mul_I (2 * π * (k + 1 : ℂ) / m)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : (2 * π * (k + 1 : ℂ) / m) / 2 = π * (k + 1 : ℂ) / m := by field
  have hcast : (π * (k + 1 : ℂ) / m) = ↑(π * (k + 1 : ℝ) / m) := by
    push_cast
    ring
  rw [hpow, hid, harg, hcast, ofReal_sin]
  congr 2
  ring_nf

/-- `(-2i)ⁿ iⁿ = 2ⁿ`. -/
private theorem pow_neg_two_I_mul_I (n : ℕ) : (-2 * I : ℂ) ^ n * I ^ n = (2 : ℂ) ^ n := by
  rw [mul_pow, mul_assoc, ← pow_add, ← two_mul, pow_mul, I_sq, ← mul_pow]
  norm_num

end Complex

namespace Real

/-- `∏_{k=1}^{m-1} sin(π k / m) = m / 2^{m-1}`. Empty product when `m = 1`. -/
theorem prod_sin_pi_mul_div {m : ℕ} (hm : 0 < m) :
    ∏ k ∈ Ico 1 m, sin (π * k / m) = m / (2 : ℝ) ^ (m - 1) := by
  have hrange :
      ∏ k ∈ range (m - 1), sin (π * (k + 1 : ℝ) / m) =
        ∏ k ∈ Ico 1 m, sin (π * k / m) := by
    simpa [add_comm] using
      (prod_Ico_eq_prod_range (fun k : ℕ => sin (π * k / m)) 1 m).symm
  have hμ := Complex.prod_one_sub_exp_two_pi_mul_I_div_pow hm
  have hprod :
      ∏ k ∈ range (m - 1),
          ((1 : ℂ) - Complex.exp (2 * π * Complex.I / m) ^ (k + 1)) =
        (-2 * Complex.I) ^ (m - 1) * Complex.I ^ (m - 1) *
          ∏ k ∈ range (m - 1), (sin (π * (k + 1 : ℝ) / m) : ℂ) := by
    simp_rw [Complex.one_sub_root_eq_sin hm]
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
      ← Complex.exp_sum, Complex.exp_sum_pi_div hm]
  have hmain : (m : ℂ) =
      (2 : ℂ) ^ (m - 1) *
        ↑(∏ k ∈ range (m - 1), sin (π * (k + 1 : ℝ) / m)) := by
    calc
      (m : ℂ) = ∏ k ∈ range (m - 1),
          (1 - Complex.exp (2 * π * Complex.I / m) ^ (k + 1)) := hμ.symm
      _ = (-2 * Complex.I) ^ (m - 1) * Complex.I ^ (m - 1) *
            ∏ k ∈ range (m - 1), (sin (π * (k + 1 : ℝ) / m) : ℂ) := hprod
      _ = (2 : ℂ) ^ (m - 1) *
            ↑(∏ k ∈ range (m - 1), sin (π * (k + 1 : ℝ) / m)) := by
          rw [Complex.pow_neg_two_I_mul_I, Complex.ofReal_prod]
  have hreal : (m : ℝ) =
      (2 : ℝ) ^ (m - 1) *
        ∏ k ∈ range (m - 1), sin (π * (k + 1 : ℝ) / m) := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using hmain
  have hne : ((2 : ℝ) ^ (m - 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  calc
    ∏ k ∈ Ico 1 m, sin (π * k / m)
      = ∏ k ∈ range (m - 1), sin (π * (k + 1 : ℝ) / m) := hrange.symm
    _ = m / (2 : ℝ) ^ (m - 1) :=
        (eq_div_iff_mul_eq hne).2 (by rw [mul_comm]; exact hreal.symm)

/-- **The product of the nonzero eigenvalues of the Laplacian of a path**:
`∏_{k=1}^{n-1} (2 - 2 cos(π k / n)) = n`. Each factor is `(2 sin(π k / (2n)))²`, and
`∏_{k=1}^{2n-1} 2 sin(π k / (2n)) = 2n`, whose factors for `k` and `2n - k` are equal. -/
theorem prod_two_sub_two_mul_cos_pi_mul_div {n : ℕ} (hn : 0 < n) :
    ∏ k ∈ Ico 1 n, (2 - 2 * cos (π * k / n)) = n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set s : ℕ → ℝ := fun k ↦ 2 * sin (π * k / (2 * n : ℕ)) with hs
  have hfull : ∏ k ∈ Ico 1 (2 * n), s k = 2 * n := by
    rw [hs, prod_mul_distrib, prod_sin_pi_mul_div (by omega), prod_const, Nat.card_Ico]
    push_cast
    field_simp
  have hmid : s n = 2 := by
    simp only [hs]
    rw [show π * n / (2 * n : ℕ) = π / 2 by push_cast; field_simp, sin_pi_div_two, mul_one]
  have hrefl : ∏ k ∈ Ico (n + 1) (2 * n), s k = ∏ k ∈ Ico 1 n, s k := by
    refine prod_nbij' (2 * n - ·) (2 * n - ·) ?_ ?_ ?_ ?_ ?_
    any_goals intro k hk; simp only [mem_Ico] at hk ⊢; omega
    intro k hk
    have hk2 : k ≤ 2 * n := (mem_Ico.1 hk).2.le
    simp only [hs]
    rw [Nat.cast_sub hk2, ← sin_pi_sub]
    congr 2
    push_cast
    field_simp
  have hsq : (∏ k ∈ Ico 1 n, s k) ^ 2 = n := by
    rw [← prod_Ico_consecutive s (m := 1) (n := n) (k := 2 * n) hn (by omega),
      prod_eq_prod_Ico_succ_bot (a := n) (by omega), hmid, hrefl] at hfull
    linarith
  refine Eq.trans ?_ ((prod_pow _ _ _).trans hsq)
  refine prod_congr rfl fun k _ ↦ ?_
  have h := cos_sq_add_sin_sq (π * k / (2 * n : ℕ))
  simp only [hs]
  rw [show π * k / n = 2 * (π * k / (2 * n : ℕ)) by push_cast; field_simp, cos_two_mul]
  linarith

end Real
