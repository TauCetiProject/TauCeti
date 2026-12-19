/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Moments of power series with real coefficients

A convergent power series with real coefficients is real on the real axis, where it sums to the
real part of its complex sum (`HasSum.re_mul_pow_ofReal`, `HasSum.ofReal_re_eq_of_mul_pow`).

For nonnegative coefficients `aₙ`, at least two of them nonzero, the ratio
`(∑ n aₙ rⁿ) / (∑ aₙ rⁿ)` of the first moment to the zeroth is strictly increasing in `r`, for
positive real `r` at which the first moment converges.
`TauCeti.tsum_natCast_mul_mul_pow_mul_tsum_lt` states this after cross multiplication.

For nonnegative coefficients each `aₙ` is at most `(∑ aⱼ rʲ) / rⁿ`, at every `r > 0` at which the
series converges (`TauCeti.le_div_pow_of_hasSum`); in the saddle-point method this is the
saddle-point bound.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: Corollary VIII.1, p. 549, and Note VIII.4, p. 550.
-/

public section

namespace TauCeti

variable {a : ℕ → ℝ}

/-- The real series sums to the real part of its complex sum. -/
theorem _root_.HasSum.re_mul_pow_ofReal {r : ℝ} {w : ℂ}
    (h : HasSum (fun n ↦ (a n : ℂ) * (r : ℂ) ^ n) w) :
    HasSum (fun n ↦ a n * r ^ n) w.re := by
  simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using
    Complex.hasSum_re h

/-- A convergent power series with real coefficients is real on the real axis. -/
theorem _root_.HasSum.ofReal_re_eq_of_mul_pow {r : ℝ} {w : ℂ}
    (h : HasSum (fun n ↦ (a n : ℂ) * (r : ℂ) ^ n) w) : (w.re : ℂ) = w := by
  apply HasSum.unique _ h
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using
    Complex.hasSum_ofReal.mpr h.re_mul_pow_ofReal

/-- For `0 ≤ r ≤ s`, `(m - n)(sᵐ rⁿ - rᵐ sⁿ) ≥ 0`. -/
theorem sub_mul_sub_pow_nonneg {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (m n : ℕ) :
    0 ≤ ((m : ℝ) - n) * (s ^ m * r ^ n - r ^ m * s ^ n) := by
  wlog h : n ≤ m generalizing m n
  · convert this n m (le_of_not_ge h) using 1; ring
  refine mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hfactor : s ^ (n + k) * r ^ n - r ^ (n + k) * s ^ n =
      r ^ n * s ^ n * (s ^ k - r ^ k) := by ring
  rw [hfactor]
  exact mul_nonneg (mul_nonneg (pow_nonneg hr _) (pow_nonneg (hr.trans hrs) _))
    (sub_nonneg.mpr (pow_le_pow_left₀ hr hrs k))

/-- For `0 < r < s` and `m ≠ n`, `(m - n)(sᵐ rⁿ - rᵐ sⁿ) > 0`. -/
theorem sub_mul_sub_pow_pos {r s : ℝ} (hr : 0 < r) (hrs : r < s) {m n : ℕ} (hmn : m ≠ n) :
    0 < ((m : ℝ) - n) * (s ^ m * r ^ n - r ^ m * s ^ n) := by
  wlog h : n ≤ m generalizing m n
  · convert this hmn.symm (le_of_not_ge h) using 1; ring
  have hlt : n < m := h.lt_of_ne hmn.symm
  refine mul_pos (sub_pos.mpr (by exact_mod_cast hlt)) ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hfactor : s ^ (n + k + 1) * r ^ n - r ^ (n + k + 1) * s ^ n =
      r ^ n * s ^ n * (s ^ (k + 1) - r ^ (k + 1)) := by ring
  rw [hfactor]
  exact mul_pos (mul_pos (pow_pos hr _) (pow_pos (hr.trans hrs) _))
    (sub_pos.mpr (pow_lt_pow_left₀ hrs hr.le (Nat.succ_ne_zero k)))

/-- **The Boltzmann mean increases.** For `aₙ ≥ 0` with two nonzero coefficients and
`0 < r < s` such that `∑ n aₙ sⁿ` converges,
`(∑ n aₙ rⁿ)(∑ aₙ sⁿ) < (∑ n aₙ sⁿ)(∑ aₙ rⁿ)`. -/
theorem tsum_natCast_mul_mul_pow_mul_tsum_lt (ha : ∀ n, 0 ≤ a n) {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) (h1 : Summable fun n : ℕ ↦ (n : ℝ) * a n * s ^ n)
    {m₀ n₀ : ℕ} (hmn : m₀ ≠ n₀) (hm : a m₀ ≠ 0) (hn : a n₀ ≠ 0) :
    (∑' n : ℕ, (n : ℝ) * a n * r ^ n) * ∑' n : ℕ, a n * s ^ n <
      (∑' n : ℕ, (n : ℝ) * a n * s ^ n) * ∑' n : ℕ, a n * r ^ n := by
  have hs := hr.trans hrs
  have h0 : Summable fun n : ℕ ↦ a n * s ^ n := by
    refine (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr h1).of_nonneg_of_le
      (fun n ↦ mul_nonneg (ha _) (pow_nonneg hs.le _)) fun n ↦ ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (ha _) (by simp)) (pow_nonneg hs.le _)
  have hle (n : ℕ) : r ^ n ≤ s ^ n := pow_le_pow_left₀ hr.le hrs.le n
  have h0r : Summable fun n : ℕ ↦ a n * r ^ n :=
    h0.of_nonneg_of_le (fun n ↦ by have := ha n; positivity) fun n ↦
      mul_le_mul_of_nonneg_left (hle n) (ha n)
  have h1r : Summable fun n : ℕ ↦ (n : ℝ) * a n * r ^ n :=
    h1.of_nonneg_of_le (fun n ↦ by have := ha n; positivity) fun n ↦
      mul_le_mul_of_nonneg_left (hle n) (by have := ha n; positivity)
  rw [tsum_mul_tsum_of_summable_norm h1r.norm h0.norm,
    tsum_mul_tsum_of_summable_norm h1.norm h0r.norm]
  have sA := summable_mul_of_summable_norm h1r.norm h0.norm
  have sB := summable_mul_of_summable_norm h1.norm h0r.norm
  rw [← sub_pos, ← sB.tsum_sub sA]
  set F : ℕ × ℕ → ℝ := fun z ↦ (z.1 : ℝ) * a z.1 * s ^ z.1 * (a z.2 * r ^ z.2) -
    (z.1 : ℝ) * a z.1 * r ^ z.1 * (a z.2 * s ^ z.2)
  have hF : Summable F := sB.sub sA
  have hswap : ∑' z : ℕ × ℕ, F z = ∑' z : ℕ × ℕ, F z.swap := ((Equiv.prodComm ℕ ℕ).tsum_eq F).symm
  have hFF (z : ℕ × ℕ) : F z + F z.swap =
      a z.1 * a z.2 * (((z.1 : ℝ) - z.2) * (s ^ z.1 * r ^ z.2 - r ^ z.1 * s ^ z.2)) := by
    simp only [F, Prod.fst_swap, Prod.snd_swap]; ring
  have hterm (z : ℕ × ℕ) : 0 ≤ F z + F z.swap := by
    rw [hFF]
    exact mul_nonneg (mul_nonneg (ha _) (ha _)) (sub_mul_sub_pow_nonneg hr.le hrs.le _ _)
  have hpos : 0 < F (m₀, n₀) + F (m₀, n₀).swap := by
    rw [hFF]
    exact mul_pos (mul_pos ((ha _).lt_of_ne' hm) ((ha _).lt_of_ne' hn))
      (sub_mul_sub_pow_pos hr hrs hmn)
  have hFs : Summable fun z : ℕ × ℕ ↦ F z.swap := (Equiv.prodComm ℕ ℕ).summable_iff.2 hF
  have h2 : 0 < ∑' z : ℕ × ℕ, (F z + F z.swap) := (hF.add hFs).tsum_pos hterm (m₀, n₀) hpos
  rw [hF.tsum_add hFs, ← hswap] at h2
  linarith

/-- **The saddle-point bound** (Flajolet–Sedgewick, Corollary VIII.1). If `aₙ ≥ 0` and
`∑ aⱼ rʲ = S` for one `r > 0`, then `aₙ ≤ S/rⁿ` for every `n`. For the real coefficients of a
complex power series `G z = ∑ aₙ zⁿ` that converges at `r`, `HasSum.re_mul_pow_ofReal` gives the
hypothesis with `S = Re G(r)`. -/
theorem le_div_pow_of_hasSum (ha : ∀ n, 0 ≤ a n) {r S : ℝ} (hr : 0 < r)
    (h : HasSum (fun j ↦ a j * r ^ j) S) (n : ℕ) : a n ≤ S / r ^ n := by
  rw [le_div_iff₀ (pow_pos hr n)]
  exact le_hasSum h n fun j _ ↦ mul_nonneg (ha j) (pow_nonneg hr.le j)

end TauCeti
