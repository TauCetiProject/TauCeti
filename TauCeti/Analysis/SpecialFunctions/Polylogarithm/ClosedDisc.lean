/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.DiscSeries
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Nonpositive

/-!
# Polylogarithms on the closed unit disc and their zeta values

For every integer weight `n ≥ 2`, the principal polylogarithm `Liₙ` is continuous on the closed
unit disc `‖z‖ ≤ 1`, and its disc series `∑_{k ≥ 0} z ^ (k + 1) / (k + 1) ^ n` converges to it
absolutely and uniformly there, boundary circle included. At `z = 1` this gives the zeta value
`Liₙ(1) = ζ(n)`, in particular `Li₂(1) = π² / 6`, and on the unit circle it identifies
`Liₙ(e^{2πia})` with Mathlib's exponential zeta function `HurwitzZeta.expZeta a n`. The
duplication relation `Liₙ(z²) = 2 ^ (n - 1) (Liₙ(z) + Liₙ(-z))` holds on the whole closed disc;
at `z = 1` it gives `Liₙ(-1) = (2 ^ (1 - n) - 1) ζ(n)`, in particular `Li₂(-1) = -π² / 12`.

Continuity comes from unrestricted continuity off the open cut `(1, ∞)`
(`TauCeti.Polylog.continuousAt_polylog`), since every point `z` of the
closed unit disc satisfies `re z ≤ ‖z‖ ≤ 1`. The disc series converges uniformly on the closed
disc by comparison with `∑ (k + 1) ^ (-n)`, so its sum is continuous there too. The two
continuous functions agree on the open disc, hence on its closure.

The hypothesis `2 ≤ n` cannot be dropped: in weights `n ≤ 1` the point `1` is a pole or a
logarithmic singularity of `Liₙ`.

## Main results

* `TauCeti.Polylog.hasSum_polylog_of_norm_le_one` and
  `TauCeti.Polylog.hasSum_norm_polylog_of_norm_le_one`: the disc series converges, absolutely,
  to `polylog n z` for `‖z‖ ≤ 1`; `TauCeti.Polylog.polylog_eq_tsum_of_norm_le_one` is its `tsum`
  form.
* `TauCeti.Polylog.polylog_ofReal_re_nonneg`: `0 ≤ Re Liₙ(r)` for real `0 ≤ r ≤ 1` and every
  weight `n`, through the totalised value `0` at the pole `r = 1` of the weights `n ≤ 1`.
* `TauCeti.Polylog.tendstoUniformlyOn_polylog_closedBall_one`: its partial sums converge
  uniformly on `Metric.closedBall 0 1`.
* `TauCeti.Polylog.polylog_one_eq_riemannZeta` and `TauCeti.Polylog.polylog_two_one`:
  `polylog n 1 = riemannZeta n` and `polylog 2 1 = π ^ 2 / 6`.
* `TauCeti.Polylog.polylog_exp_eq_expZeta`: `polylog n (exp (2 π i a)) = expZeta a n`.
* `TauCeti.Polylog.polylog_sq_of_norm_le_one`:
  `polylog n (z ^ 2) = 2 ^ (n - 1) * (polylog n z + polylog n (-z))` for `‖z‖ ≤ 1`.
* `TauCeti.Polylog.polylog_neg_one_eq_mul_riemannZeta` and `TauCeti.Polylog.polylog_two_neg_one`:
  `polylog n (-1) = (2 ^ (1 - n) - 1) * riemannZeta n` and `polylog 2 (-1) = -(π ^ 2 / 12)`.

## References

* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §1.4, p. 51.
* Don Zagier, *The dilogarithm function*, in Frontiers in Number Theory, Physics, and Geometry II
  (2007), Part I, §1, p. 6.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology Real

namespace TauCeti.Polylog

/-- **Closed-disc series of the polylogarithm.** For every integer weight `n ≥ 2` and every `z`
in the closed unit disc `‖z‖ ≤ 1`, the series `∑_{k ≥ 0} z ^ (k + 1) / (k + 1) ^ n` converges to
`polylog n z`. -/
theorem hasSum_polylog_of_norm_le_one {n : ℤ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / (k + 1 : ℂ) ^ n) (polylog n z) := by
  have hsum := summable_norm_inv_natCast_add_one_zpow ℂ hn
  have heq : EqOn (polylog n) (fun w ↦ ∑' k : ℕ, w ^ (k + 1) / (k + 1 : ℂ) ^ n)
      (closedBall 0 1) :=
    EqOn.of_subset_closure (fun w hw ↦ polylog_eq_tsum n (mem_ball_zero_iff.mp hw))
      (continuousOn_polylog_closedBall hn)
      (continuousOn_tsum (fun k ↦ (continuous_pow (k + 1)).continuousOn.div_const _) hsum
        fun k _ hw ↦ norm_pow_div_le_norm_inv (mem_closedBall_zero_iff.mp hw) _ _)
      ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
  have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hz
  rw [heq hz']
  exact (Summable.of_norm_bounded hsum fun k ↦ norm_pow_div_le_norm_inv hz _ _).hasSum

/-- For every integer weight `n ≥ 2`, on the closed unit disc `‖z‖ ≤ 1`, `polylog n z` equals the
sum of its power series. -/
theorem polylog_eq_tsum_of_norm_le_one {n : ℤ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    polylog n z = ∑' k : ℕ, z ^ (k + 1) / (k + 1 : ℂ) ^ n :=
  (hasSum_polylog_of_norm_le_one hn hz).tsum_eq.symm

/-- For every integer weight `n ≥ 2`, the polylogarithm disc series converges absolutely on the
closed unit disc `‖z‖ ≤ 1`, and the sum of the norms of its terms equals `(polylog n ‖z‖).re`. -/
theorem hasSum_norm_polylog_of_norm_le_one {n : ℤ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ ‖z ^ (k + 1) / (k + 1 : ℂ) ^ n‖) (polylog n ‖z‖).re := by
  have hz' : ‖(‖z‖ : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_norm] using hz
  refine (Complex.reCLM.hasSum (hasSum_polylog_of_norm_le_one hn hz')).congr_fun fun k ↦ ?_
  have hreal : ((‖z‖ ^ (k + 1) / (k + 1 : ℝ) ^ n : ℝ) : ℂ) =
      (‖z‖ : ℂ) ^ (k + 1) / (k + 1 : ℂ) ^ n := by simp
  have hnorm_k : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by exact_mod_cast Complex.norm_natCast (k + 1)
  rw [Complex.reCLM_apply, ← hreal, Complex.ofReal_re]
  simp [norm_zpow, hnorm_k]

/-- **Nonnegativity on `[0, 1]`.** For real `0 ≤ r ≤ 1` the real part of every integer-weight
polylogarithm is nonnegative: it is the sum of the nonnegative terms `r ^ (k + 1) / (k + 1) ^ n`
when `r < 1` or `n ≥ 2`, and at the pole `r = 1` of the weights `n ≤ 1` the totalised value is
`0`. -/
theorem polylog_ofReal_re_nonneg (n : ℤ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ (polylog n r).re := by
  have hr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg h0]
  rcases h1.lt_or_eq with h1 | rfl
  · simpa only [hr] using (hasSum_norm_polylog n (hr.trans_lt h1)).nonneg fun _ ↦ norm_nonneg _
  rcases le_or_gt 2 n with hn | hn
  · simpa only [hr] using
      (hasSum_norm_polylog_of_norm_le_one hn hr.le).nonneg fun _ ↦ norm_nonneg _
  obtain rfl | hn1 : n = 1 ∨ n ≤ 0 := by omega
  · simp
  · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn1
    simp [polylog_neg_nat_eq_div]

/-- For every integer weight `n ≥ 2`, the partial sums of the polylogarithm power series converge
uniformly to `polylog n` on the closed unit disc `Metric.closedBall 0 1`. -/
theorem tendstoUniformlyOn_polylog_closedBall_one {n : ℤ} (hn : 2 ≤ n) :
    TendstoUniformlyOn
      (fun N (z : ℂ) ↦ ∑ k ∈ Finset.range N, z ^ (k + 1) / (k + 1 : ℂ) ^ n)
      (polylog n) atTop (closedBall 0 1) :=
  (tendstoUniformlyOn_tsum_nat (summable_norm_inv_natCast_add_one_zpow ℂ hn)
    fun _ _ hz ↦ norm_pow_div_le_norm_inv (mem_closedBall_zero_iff.mp hz) _ _).congr_right
      fun _ hz ↦ (hasSum_polylog_of_norm_le_one hn (mem_closedBall_zero_iff.mp hz)).tsum_eq

/-- **Zeta values of polylogarithms.** For every integer weight `n ≥ 2`, `Liₙ(1) = ζ(n)`. -/
theorem polylog_one_eq_riemannZeta {n : ℤ} (hn : 2 ≤ n) : polylog n 1 = riemannZeta n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m := ⟨n.toNat, by omega⟩
  have h := (hasSum_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℂ) ^ m) 1).mp
    (by simpa using hasSum_polylog_of_norm_le_one hn (z := 1) (by simp))
  rw [Int.cast_natCast, zeta_nat_eq_tsum_of_gt_one (by omega), h.tsum_eq]
  simp [zero_pow (by omega : m ≠ 0)]

/-- Euler's value of the dilogarithm at `1`: `Li₂(1) = ζ(2) = π ^ 2 / 6`. -/
theorem polylog_two_one : polylog 2 1 = (π : ℂ) ^ 2 / 6 := by
  rw [polylog_one_eq_riemannZeta le_rfl]
  exact_mod_cast riemannZeta_two

/-- **Polylogarithms on the unit circle.** For every integer weight `n ≥ 2` and every real `a`,
`Liₙ(e^{2πia})` is Mathlib's exponential zeta function `expZeta a n`, whose series is
`∑_{k ≥ 1} e^{2πiak} / k ^ n`. -/
theorem polylog_exp_eq_expZeta {n : ℤ} (hn : 2 ≤ n) (a : ℝ) :
    polylog n (Complex.exp (2 * π * Complex.I * a)) = HurwitzZeta.expZeta a n := by
  have hre : 1 < (n : ℂ).re := by
    rw [Complex.intCast_re]
    exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h := (hasSum_nat_add_iff' 1).mpr (HurwitzZeta.hasSum_expZeta_of_one_lt_re a hre)
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, Complex.exp_zero,
    Complex.zero_cpow hn0, div_zero, sub_zero] at h
  refine (hasSum_polylog_of_norm_le_one hn (by simp [Complex.norm_exp])).unique
    (h.congr_fun fun k ↦ ?_)
  rw [Complex.cpow_intCast, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

/-- **Duplication on the closed disc.** For every integer weight `n ≥ 2` and `‖z‖ ≤ 1`,
`Liₙ(z²) = 2 ^ (n - 1) (Liₙ(z) + Liₙ(-z))`, boundary circle included. -/
theorem polylog_sq_of_norm_le_one {n : ℤ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    polylog n (z ^ 2) = (2 : ℂ) ^ (n - 1) * (polylog n z + polylog n (-z)) := by
  have hz2 : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
  -- In `Liₙ(z) + Liₙ(-z)` the even-indexed terms cancel and the odd-indexed terms double.
  have h : HasSum (fun k : ℕ ↦ z ^ (k + 1) / (k + 1 : ℂ) ^ n + (-z) ^ (k + 1) / (k + 1 : ℂ) ^ n)
      (2 ^ (1 - n) * polylog n (z ^ 2)) := by
    have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
    refine (zero_add (2 ^ (1 - n) * polylog n (z ^ 2))) ▸ HasSum.even_add_odd ?_ ?_
    · convert hasSum_zero with k
      simp [neg_pow z, pow_succ, pow_mul]
      ring
    · convert (hasSum_polylog_of_norm_le_one hn hz2).mul_left (2 ^ (1 - n)) using 2 with j
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul, pow_mul, neg_sq]
      push_cast
      rw [show (2 * j + 1 + 1 : ℂ) = 2 * (j + 1) by ring, mul_zpow, zpow_sub₀ h20, zpow_one]
      field_simp
      ring
  rw [((hasSum_polylog_of_norm_le_one hn hz).add
    (hasSum_polylog_of_norm_le_one hn (z := -z) (by rwa [norm_neg]))).unique h, ← mul_assoc,
    ← zpow_add₀ two_ne_zero]
  simp

/-- **The value at `-1`.** For every integer weight `n ≥ 2`, `Liₙ(-1) = (2 ^ (1 - n) - 1) ζ(n)`,
minus the alternating zeta value `∑_{k ≥ 1} (-1) ^ (k + 1) / k ^ n` expressed through `ζ(n)`. -/
theorem polylog_neg_one_eq_mul_riemannZeta {n : ℤ} (hn : 2 ≤ n) :
    polylog n (-1) = (2 ^ (1 - n) - 1) * riemannZeta n := by
  have h := polylog_sq_of_norm_le_one hn (z := 1) (by simp)
  rw [one_pow, polylog_one_eq_riemannZeta hn] at h
  have h2 : (2 : ℂ) ^ (1 - n) * 2 ^ (n - 1) = 1 := by
    rw [← zpow_add₀ two_ne_zero]; simp
  linear_combination -(2 : ℂ) ^ (1 - n) * h - (polylog n (-1) + riemannZeta n) * h2

/-- **The dilogarithm at `-1`.** `Li₂(-1) = -π² / 12`. -/
theorem polylog_two_neg_one : polylog 2 (-1) = -((π : ℂ) ^ 2 / 12) := by
  rw [polylog_neg_one_eq_mul_riemannZeta le_rfl]
  push_cast [riemannZeta_two]
  ring

end TauCeti.Polylog
