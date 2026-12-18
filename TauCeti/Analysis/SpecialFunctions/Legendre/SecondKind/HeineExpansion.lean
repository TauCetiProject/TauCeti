/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Legendre.SchlafliLaplace
import TauCeti.Analysis.SpecialFunctions.Legendre.SecondKind.Nat

/-!
# Heine's expansion of `1 / (t − z)` in Legendre functions

For real `t > 1` and complex `z` inside the ellipse with foci `±1` through `t`, that is
`|z − 1| + |z + 1| < 2t`, **Heine's expansion** (DLMF 14.28.2)
`1 / (t − z) = Σₙ (2n + 1) Qₙ(t) Pₙ(z)`
holds, with absolute convergence. Here `Qₙ(t)` is `Complex.legendreQ n t` (Heine's integral) and
`Pₙ(z)` is the Legendre polynomial, Mathlib's shifted Legendre polynomial evaluated at
`(1 − z)/2`.

## Main results

* `Complex.hasSum_heine_ofReal`: Heine's expansion for real `t > 1`.

## Proof

Christoffel's second formula (`Complex.sub_mul_sum_legP_mul_legendreQ`) writes the partial sum
up to `N` as `1 / (t − z)` plus `(N + 1) (Pₙ₊₁(z) Qₙ(t) − Pₙ(z) Qₙ₊₁(t)) / (z − t)` at `n = N`.
Choose `w` with `w² = z² − 1` and `m = |z + w| ≥ 1`; then `|z − 1| + |z + 1| = m + m⁻¹`, and
`|Pₙ(z)| ≤ mⁿ` (`Complex.norm_legP_le_norm_add_pow`). With `ρ = t + √(t² − 1)`, so that
`ρ + ρ⁻¹ = 2t`, Heine's integral gives `|Qₙ(t)| ≤ ρ⁻ⁿ Q₀(t)`
(`Complex.norm_legendreQ_le_rpow_mul_norm_legendreQ_zero`). The hypothesis gives `m < ρ`, so the
terms are `O(n (m/ρ)ⁿ)` and the remainder tends to `0`.

## Implementation notes

This file treats a real first argument `t > 1`. The expansion also holds for a first argument in
the complex plane cut along `(−∞, 1]`; that case needs the Legendre function of the second kind
off the real axis.

## Attribution

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Legendre/Sums.lean` (`legendre_heine_series` and its helpers `heine_root` and
`heine_ellipse`); here the bound on `Qₙ` comes directly from Heine's integral.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge
  University Press, 1927, §15·4, p. 321.
* *NIST Digital Library of Mathematical Functions*, 14.28.2.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Complex

/-- Every `z` has a square root `w` of `z² − 1` with `1 ≤ ‖z + w‖`: of the two roots `±w`, the
products `(z + w)(z − w) = 1` force one of `‖z ± w‖` to be at least `1`. -/
private lemma exists_sq_eq_sq_sub_one_one_le_norm_add (z : ℂ) :
    ∃ w : ℂ, w ^ 2 = z ^ 2 - 1 ∧ 1 ≤ ‖z + w‖ := by
  set s := (z ^ 2 - 1) ^ ((2 : ℕ)⁻¹ : ℂ)
  have hs : s ^ 2 = z ^ 2 - 1 := cpow_nat_inv_pow _ two_ne_zero
  have h : ‖z + s‖ * ‖z + -s‖ = 1 := by
    rw [← norm_mul, show (z + s) * (z + -s) = 1 by linear_combination -hs, norm_one]
  rcases le_total 1 ‖z + s‖ with h₁ | h₁
  · exact ⟨s, hs, h₁⟩
  · refine ⟨-s, by rw [neg_sq, hs], ?_⟩
    nlinarith [norm_nonneg (z + s), norm_nonneg (z + -s)]

/-- The ellipse coordinate: if `w² = z² − 1`, then `‖z − 1‖ + ‖z + 1‖ = ‖z + w‖ + ‖z + w‖⁻¹`. -/
private lemma norm_sub_one_add_norm_add_one_eq {z w : ℂ} (hw : w ^ 2 = z ^ 2 - 1) :
    ‖z - 1‖ + ‖z + 1‖ = ‖z + w‖ + ‖z + w‖⁻¹ := by
  set p := z + w
  have hp : p * (z - w) = 1 := by linear_combination -hw
  have hp₀ : p ≠ 0 := left_ne_zero_of_mul_eq_one hp
  have hz : z = (p + p⁻¹) / 2 := by
    rw [← eq_inv_of_mul_eq_one_right hp]
    ring
  have h₁ : z - 1 = (p - 1) ^ 2 / (2 * p) := by
    rw [hz]
    field_simp
    ring
  have h₂ : z + 1 = (p + 1) ^ 2 / (2 * p) := by
    rw [hz]
    field_simp
    ring
  have hpar : ‖p - 1‖ ^ 2 + ‖p + 1‖ ^ 2 = 2 * ‖p‖ ^ 2 + 2 := by
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im]
    ring
  rw [h₁, h₂, norm_div, norm_div, norm_pow, norm_pow, norm_mul, norm_ofNat]
  field_simp
  linear_combination hpar

/-- The geometric bound behind Heine's expansion: for `1 < t` and `‖z − 1‖ + ‖z + 1‖ < 2t`
there are `0 ≤ r < 1` and `A` with `‖Pₙ₊ᵢ(z)‖ ‖Qₙ₊ⱼ(t)‖ ≤ A rⁿ` whenever `i + j ≤ 1`. -/
private lemma exists_norm_legP_mul_norm_legendreQ_le {t : ℝ} (ht : 1 < t) {z : ℂ}
    (h : ‖z - 1‖ + ‖z + 1‖ < 2 * t) :
    ∃ r A : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n : ℕ, ∀ i j : ℕ, i + j ≤ 1 →
      ‖((shiftedLegendre (n + i)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)‖ *
        ‖legendreQ ((n + j : ℕ) : ℂ) t‖ ≤ A * r ^ n := by
  obtain ⟨w, hw, hm⟩ := exists_sq_eq_sq_sub_one_one_le_norm_add z
  set m := ‖z + w‖
  set ρ := t + √(t ^ 2 - 1)
  have hs : √(t ^ 2 - 1) ^ 2 = t ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hρ : 1 < ρ := by have := Real.sqrt_pos.2 (show 0 < t ^ 2 - 1 by nlinarith); linarith
  have hρ' : ρ * (t - √(t ^ 2 - 1)) = 1 := by linear_combination -hs
  -- `m + m⁻¹ < ρ + ρ⁻¹` with `1 ≤ m` and `1 < ρ` force `m < ρ`
  have hmρ : m < ρ := by
    rw [norm_sub_one_add_norm_add_one_eq hw] at h
    have hm' : m * m⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_left hc (inv_nonneg.2 (zero_le_one.trans hm))]
  refine ⟨m / ρ, m * ‖legendreQ 0 t‖, by positivity, (div_lt_one (by linarith)).2 hmρ,
    fun n i j hij => ?_⟩
  have hQ := norm_legendreQ_le_rpow_mul_norm_legendreQ_zero (ν := (n + j : ℕ))
    (by rw [natCast_re]; positivity) ht
  rw [natCast_re, Real.rpow_neg (by linarith), Real.rpow_natCast, ← inv_pow] at hQ
  have hρi : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ.le
  calc _ ≤ m ^ (n + i) * (ρ⁻¹ ^ (n + j) * ‖legendreQ 0 t‖) :=
        mul_le_mul (norm_legP_le_norm_add_pow _ hw hm) hQ (norm_nonneg _) (by positivity)
    _ = m ^ i * ρ⁻¹ ^ j * ‖legendreQ 0 t‖ * (m / ρ) ^ n := by
        rw [div_eq_mul_inv, mul_pow]
        ring
    _ ≤ m * 1 * ‖legendreQ 0 t‖ * (m / ρ) ^ n := by
        gcongr
        · simpa using pow_le_pow_right₀ hm (show i ≤ 1 by omega)
        · exact pow_le_one₀ (by positivity) hρi
    _ = _ := by ring

/-- Christoffel's second formula as the remainder of the partial sums of Heine's expansion. -/
private lemma sum_range_sub_one_div_sub {t : ℝ} (ht : 1 < t) {z : ℂ} (hzt : z - t ≠ 0)
    (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (2 * (n : ℂ) + 1) * legendreQ n t *
        ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) - 1 / (t - z) =
      (N + 1) * (((shiftedLegendre (N + 1)).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) *
          legendreQ N t - ((shiftedLegendre N).map (Int.castRingHom ℂ)).eval ((1 - z) / 2) *
          legendreQ ((N + 1 : ℕ) : ℂ) t) / (z - t) := by
  have hinv : 1 / (t - z) * (z - t) = -1 := by
    rw [← neg_sub (t : ℂ) z, mul_neg, one_div_mul_cancel fun h₀ => hzt (by
      linear_combination -h₀)]
  rw [eq_div_iff hzt, sub_mul, hinv,
    Finset.sum_congr rfl fun (n : ℕ) _ => mul_right_comm (2 * (n : ℂ) + 1) (legendreQ n t) _]
  linear_combination sub_mul_sum_legP_mul_legendreQ N z ht

/-- **Heine's expansion** (DLMF 14.28.2) for real first argument: for `z` inside the ellipse with
foci `±1` through the real point `t`, that is `‖z − 1‖ + ‖z + 1‖ < 2t` (which forces `1 < t`),
`1 / (t − z) = Σₙ (2n + 1) Qₙ(t) Pₙ(z)`, where `Pₙ(z)` is the evaluation
`((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)`. -/
theorem hasSum_heine_ofReal {t : ℝ} {z : ℂ} (h : ‖z - 1‖ + ‖z + 1‖ < 2 * t) :
    HasSum (fun n : ℕ => (2 * n + 1) * legendreQ n t *
      ((shiftedLegendre n).map (Int.castRingHom ℂ)).eval ((1 - z) / 2)) (1 / (t - z)) := by
  -- the ellipse is empty unless `1 < t`, since `2 = ‖(z + 1) - (z - 1)‖ ≤ ‖z - 1‖ + ‖z + 1‖`
  have ht : 1 < t := by
    have h₂ := norm_sub_le (z + 1) (z - 1)
    rw [show z + 1 - (z - 1) = 2 by ring, norm_ofNat] at h₂
    linarith
  obtain ⟨r, A, hr₀, hr₁, hb⟩ := exists_norm_legP_mul_norm_legendreQ_le ht h
  -- the terms are bounded by `(2n + 1) A rⁿ`, which is summable
  have hsum : Summable fun n : ℕ => (2 * ((n : ℝ) ^ 1 * r ^ n) + r ^ n) * A := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr₀])
    exact ((h₁.mul_left 2).add (summable_geometric_of_lt_one hr₀ hr₁)).mul_right A
  refine (Summable.of_norm_bounded hsum fun n => ?_).hasSum_iff_tendsto_nat.2 ?_
  · rw [norm_mul, norm_mul, show (2 * (n : ℂ) + 1) = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
      norm_natCast, mul_assoc, mul_comm ‖legendreQ _ t‖]
    calc _ ≤ ((2 * n + 1 : ℕ) : ℝ) * (A * r ^ n) :=
          mul_le_mul_of_nonneg_left (by simpa using hb n 0 0 (by omega)) (by positivity)
      _ = _ := by push_cast; ring
  -- the remainder after the partial sum up to `N`, by Christoffel's second formula
  have hzt : z - t ≠ 0 := by
    intro h₀
    rw [sub_eq_zero.1 h₀, ← ofReal_one, ← ofReal_sub, ← ofReal_add, norm_real, norm_real,
      Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at h
    linarith
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have hR : Tendsto (fun N : ℕ => (N + 1) * r ^ N * (2 * A / ‖z - t‖)) atTop (𝓝 0) := by
    rw [← zero_mul (2 * A / ‖z - t‖)]
    refine Tendsto.mul_const _ ?_
    simpa [add_mul] using (tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hR
  rw [sum_range_sub_one_div_sub ht hzt, norm_div, norm_mul,
    show (N : ℂ) + 1 = ((N + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast,
    div_le_iff₀ (norm_pos_iff.2 hzt)]
  calc _ ≤ ((N + 1 : ℕ) : ℝ) * (A * r ^ N + A * r ^ N) := by
        gcongr
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
        · exact hb N 1 0 (by omega)
        · exact hb N 0 1 (by omega)
    _ = _ := by
        field_simp
        push_cast
        ring

end Complex
