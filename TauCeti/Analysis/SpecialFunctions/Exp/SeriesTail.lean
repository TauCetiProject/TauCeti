/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.DiscreteMoments
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tails of exponentially weighted series

For polynomially bounded coefficients, half of the exponential weight bounds the decay past
an arbitrary cutoff. The remaining half controls the total mass by a discrete exponential
moment (`TauCeti.exists_summable_and_tsum_rpow_mul_exp_neg_le`). A cutoff larger than the
smoothing scale by a squared logarithm makes the discarded tail small even when the scale
grows polynomially.

For a geometric series of ratio at most `exp (-1)`, `TauCeti.sum_range_filter_lt_pow_le` bounds
the terms past a real cutoff `t` by `2 exp (-t)`.
-/

public section

open Filter Real

namespace TauCeti

/-- The geometric tail `∑_{t < n < N} a ^ n` with `0 ≤ a ≤ exp (-1)` is at most `2 exp (-t)`,
for every real cutoff `t`. -/
theorem sum_range_filter_lt_pow_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ exp (-1)) (t : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N with t < (n : ℕ), a ^ n ≤ 2 * exp (-t) := by
  set n₀ := (⌊t⌋ + 1).toNat
  have hIco : {n ∈ Finset.range N | t < (n : ℕ)} = Finset.Ico n₀ N := by
    ext n
    have h : t < n ↔ ⌊t⌋ < n := by rw [Int.floor_lt, Int.cast_natCast]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, h]
    omega
  have htn₀ : t ≤ n₀ := (Int.lt_floor_add_one t).le.trans (by exact_mod_cast Int.self_le_toNat _)
  have ha2 : a ≤ 1 / 2 := ha.trans exp_neg_one_lt_half.le
  rw [hIco]
  calc ∑ n ∈ Finset.Ico n₀ N, a ^ n ≤ a ^ n₀ / (1 - a) :=
        geom_sum_Ico_le_of_lt_one ha0 (by linarith)
    _ ≤ 2 * a ^ n₀ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg ha0 n₀]
    _ ≤ 2 * exp (-1) ^ n₀ := by gcongr
    _ = 2 * exp (-n₀) := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ 2 * exp (-t) := by gcongr

/-- Beyond `M`, coefficients bounded by `n^d` give a summable exponential tail,
with a bound uniform in `M`, the coefficients and the positive scale `Y`. -/
theorem exists_summable_and_norm_tsum_exp_smul_nat_add_le {d : ℝ} (hd : 0 ≤ d) :
    ∃ C > 0, ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (a : ℕ → E) (M : ℕ) {Y : ℝ}, 0 < Y → (∀ n > M, ‖a n‖ ≤ (n : ℝ) ^ d) →
        Summable (fun k : ℕ ↦ exp (-((k + (M + 1) : ℕ) : ℝ) / Y) • a (k + (M + 1))) ∧
          ‖∑' k : ℕ, exp (-((k + (M + 1) : ℕ) : ℝ) / Y) • a (k + (M + 1))‖ ≤
            C * Y ^ (d + 1) * exp (-((M : ℝ) + 1) / (2 * Y)) := by
  obtain ⟨C, hC, hmoment⟩ := exists_summable_and_tsum_rpow_mul_exp_neg_le hd
  refine ⟨C * 2 ^ (d + 1), by positivity, fun {E} _ _ _ a M {Y} hY ha ↦ ?_⟩
  let u := 1 / (2 * Y)
  let g (n : ℕ) := (n : ℝ) ^ d * exp (-(n * u))
  obtain ⟨hs, hsum⟩ := hmoment u (by positivity)
  have hg := (hasSum_pnat_iff_hasSum_succ (f := g)).mp hs.hasSum
  have hshift := (summable_nat_add_iff M).mpr hg.summable
  let w (n : ℕ) := exp (-(n : ℝ) / Y) • a n
  let e := exp (-((M : ℝ) + 1) / (2 * Y))
  have hb (k : ℕ) : ‖w (k + (M + 1))‖ ≤ e * g (k + (M + 1)) := by
    let n := k + (M + 1)
    have he : exp (-(n : ℝ) / Y) = exp (-(n * u)) * exp (-(n * u)) := by
      rw [← exp_add]
      congr 1
      dsimp only [u]
      field_simp
      ring
    have hm : exp (-(n * u)) ≤ e := by
      apply exp_le_exp.mpr
      dsimp only [u, e, n]
      push_cast
      simp only [div_eq_mul_inv, one_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (Nat.cast_nonneg k)) (by positivity)
    calc
      ‖w n‖ ≤ exp (-(n : ℝ) / Y) * (n : ℝ) ^ d := by
        simp only [w, norm_smul, norm_of_nonneg (exp_nonneg _)]
        exact mul_le_mul_of_nonneg_left (ha n (by dsimp only [n]; omega)) (exp_nonneg _)
      _ = exp (-(n * u)) * g n := by rw [he]; dsimp only [g]; ring
      _ ≤ e * g n := mul_le_mul_of_nonneg_right hm (by positivity)
  have hshift' : Summable (fun k : ℕ ↦ g (k + (M + 1))) := by
    simpa only [Nat.add_assoc] using hshift
  have hmajor := hshift'.hasSum.mul_left e
  refine ⟨hmajor.summable.of_norm_bounded hb, (tsum_of_norm_bounded hmajor hb).trans ?_⟩
  rw [← hg.tsum_eq] at hsum
  have hle : (∑' k : ℕ, g (k + (M + 1))) ≤ ∑' k : ℕ, g (k + 1) := by
    rw [← hg.summable.sum_add_tsum_nat_add M]
    simp only [Nat.add_assoc]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)
  calc
    _ ≤ e * (C * u ^ (-(d + 1))) := mul_le_mul_of_nonneg_left (hle.trans hsum) (exp_nonneg _)
    _ = _ := by
      rw [rpow_neg (by positivity), show u = (2 * Y)⁻¹ from one_div _, inv_rpow (by positivity),
        inv_inv, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hY.le]
      ring

/-- For scales `Y ≤ D^A`, the exponential tail past `Y log² D` is uniformly small as
`D → ∞`, for any sequence bounded by `n^d` beyond the cutoff. -/
theorem eventually_summable_and_norm_tsum_exp_smul_nat_add_le {d : ℝ}
    (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ D : ℝ in atTop, ∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (a : ℕ → E) (M : ℕ) {Y : ℝ}, 0 < Y → Y ≤ D ^ A → Y * log D ^ 2 ≤ (M : ℝ) + 1 →
        (∀ n > M, ‖a n‖ ≤ (n : ℝ) ^ d) →
          Summable (fun k : ℕ ↦ exp (-((k + (M + 1) : ℕ) : ℝ) / Y) • a (k + (M + 1))) ∧
            ‖∑' k : ℕ, exp (-((k + (M + 1) : ℕ) : ℝ) / Y) • a (k + (M + 1))‖ ≤ η := by
  let b := max d 0
  obtain ⟨C, hC, htail⟩ :=
    exists_summable_and_norm_tsum_exp_smul_nat_add_le (d := b) (le_max_right ..)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (C / η),
    tendsto_log_atTop.eventually_ge_atTop (2 * (A * (b + 1) + 1))]
    with D hD hDη hlog E _ _ _ a M Y hY hYA hM ha
  have hD₀ : 0 < D := zero_lt_one.trans hD
  obtain ⟨hs, hb⟩ := htail a M hY fun n hn ↦ (ha n hn).trans
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (le_max_left ..))
  refine ⟨hs, hb.trans ?_⟩
  have he : exp (-((M : ℝ) + 1) / (2 * Y)) ≤ D ^ (-(A * (b + 1) + 1)) := by
    rw [rpow_def_of_pos hD₀, exp_le_exp]
    have hb₁ : log D ^ 2 / 2 ≤ ((M : ℝ) + 1) / (2 * Y) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hM]
    have hb₂ := mul_le_mul_of_nonneg_left hlog (log_pos hD).le
    linear_combination hb₁ + hb₂ / 2
  calc
    _ ≤ C * (D ^ A) ^ (b + 1) * D ^ (-(A * (b + 1) + 1)) := by gcongr
    _ = C / D := by
      rw [← rpow_mul hD₀.le, mul_assoc, ← rpow_add hD₀,
        show A * (b + 1) + -(A * (b + 1) + 1) = -1 by ring, rpow_neg_one, div_eq_mul_inv]
    _ ≤ η := (div_le_iff₀ hD₀).mpr (by linarith only [(div_le_iff₀ hη).mp hDη])

end TauCeti
