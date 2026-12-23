/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Monotone functions that scale by the natural numbers are powers

A monotone function `H` on `(0, ∞)` with `H(n y) = n H(y)` for every `n ≥ 1` is linear, without
any continuity assumption. More generally, let `G` be antitone on `(0, ∞)` and positive at some
point, and suppose that for every `n ≥ 1` there is a factor `a n > 0` with `G(x / a n) = n G(x)`
for all `x > 0`. Then the factors are powers, `a n = n ^ (1 / α)` for a single `α > 0`, and
`G(x) = G(1) x ^ (-α)`.

The tail `x ↦ ν (x, ∞)` of a measure `ν` whose image under `x ↦ a n x` is `n ν` is such a function.
This is how the self-similarity of the Lévy measure of a stable law forces power-law tails.

## Main results

* `MonotoneOn.apply_eq_mul_of_map_natCast_mul`: `H(y) = y H(1)`.
* `AntitoneOn.apply_eq_mul_rpow_neg`: `G(x) = G(1) x ^ (-α)` when `G(x / n ^ (1 / α)) = n G(x)`.
* `AntitoneOn.exists_eq_rpow_inv`: the factors are `a n = n ^ (1 / α)`.
* `AntitoneOn.eq_one_of_forall_div_eq`: a nonconstant `G` with `G(x / a) = G(x)` has `a = 1`.
* `Real.log_mul_log_le_of_forall_pow_le`: comparing all natural powers of two pairs of numbers
  compares the ratios of their logarithms.
-/

public section

open Set

namespace Real

/-- Let `c, d ≥ 1`. If `c ^ j ≤ d ^ k` implies `u ^ j ≤ v ^ k` for all natural `j` and `k`, then
`log u / log v ≤ log c / log d`, stated without division. -/
theorem log_mul_log_le_of_forall_pow_le {c d u v : ℝ} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : ∀ j k : ℕ, c ^ j ≤ d ^ k → u ^ j ≤ v ^ k) :
    log u * log d ≤ log v * log c := by
  have hv : 1 ≤ v := by simpa using h 0 1 (by simpa using hd)
  have hc₀ := log_nonneg hc
  have hv₀ := log_nonneg hv
  by_contra! hlt
  have hprod : 0 < log u * log d := (mul_nonneg hv₀ hc₀).trans_lt hlt
  have hd₀ : 0 < log d := (log_nonneg hd).lt_of_ne' (right_ne_zero_of_mul hprod.ne')
  -- A rational `r` slightly above `ρ = log c / log d` still has `r log v < log u`.
  set ρ := log c / log d with hρ
  have hδ : 0 < (log u - ρ * log v) / (log v + 1) := by
    refine div_pos (sub_pos.2 ?_) (by positivity)
    rwa [hρ, div_mul_eq_mul_div, div_lt_iff₀ hd₀, mul_comm (log c)]
  obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (lt_add_of_pos_right ρ hδ)
  have hr₀ : 0 < r := Rat.cast_pos.1 ((div_nonneg hc₀ hd₀.le).trans_lt hr₁)
  have hrv : r * log v < log u := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)] at hr₂
    nlinarith
  have hnum : ((r.num.toNat : ℕ) : ℝ) = r * r.den := by
    have : ((r.num.toNat : ℕ) : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_pos.2 hr₀).le
    rw [← Int.cast_natCast, this]
    exact_mod_cast (Rat.mul_den_eq_num r).symm
  have hden : (0 : ℝ) < r.den := Nat.cast_pos.2 r.den_pos
  -- Compare at the even exponents `j = 2 q` and `k = 2 p`, where `r = p / q`.
  have h1 : c ^ (2 * r.den) ≤ d ^ (2 * r.num.toNat) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    push_cast
    rw [hnum]
    rw [hρ, div_lt_iff₀ hd₀] at hr₁
    nlinarith
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hprod
  have h2 := log_le_log (by rw [pow_mul]; positivity) (h _ _ h1)
  rw [log_pow, log_pow] at h2
  push_cast at h2
  rw [hnum] at h2
  nlinarith

end Real

/-- A monotone function on `(0, ∞)` with `H(n y) = n H(y)` for every natural `n ≥ 1` is linear. -/
theorem MonotoneOn.apply_eq_mul_of_map_natCast_mul {H : ℝ → ℝ} (hH : MonotoneOn H (Ioi 0))
    (h : ∀ n : ℕ, 0 < n → ∀ y, 0 < y → H (n * y) = n * H y) {y : ℝ} (hy : 0 < y) :
    H y = y * H 1 := by
  have h0 {z : ℝ} (hz : 0 < z) : 0 ≤ H z := by
    have h2 := h 2 two_pos z hz
    rw [Nat.cast_two] at h2
    linarith [hH hz (mem_Ioi.2 (by positivity : 0 < 2 * z)) (by linarith)]
  have hnat (n : ℕ) (hn : 0 < n) : H n = n * H 1 := by simpa using h n hn 1 one_pos
  -- `m ≤ n y < m + 1` gives `m H(1) ≤ n H(y) ≤ (m + 1) H(1)`.
  have key (n : ℕ) (hn : 0 < n) : |n * (H y - y * H 1)| ≤ H 1 := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hlow : (⌊n * y⌋₊ : ℝ) * H 1 ≤ n * H y := by
      rcases Nat.eq_zero_or_pos ⌊n * y⌋₊ with h' | h'
      · simpa [h'] using mul_nonneg hn'.le (h0 hy)
      · rw [← hnat _ h', ← h n hn y hy]
        exact hH (Nat.cast_pos.2 h' : (0 : ℝ) < _) (mul_pos hn' hy)
          (Nat.floor_le (by positivity))
    have hup : n * H y ≤ (⌊n * y⌋₊ + 1 : ℝ) * H 1 := by
      have := hnat (⌊n * y⌋₊ + 1) (Nat.succ_pos _)
      push_cast at this
      rw [← this, ← h n hn y hy]
      exact hH (mul_pos hn' hy) (mem_Ioi.2 (by positivity)) (Nat.lt_floor_add_one _).le
    have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hn' hy).le) (h0 one_pos)
    have h2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (n * y)).le (h0 one_pos)
    rw [abs_le]
    constructor <;> linarith
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt (H 1 / |H y - y * H 1|)
  have hpos : 0 < |H y - y * H 1| := abs_pos.2 (sub_ne_zero.2 hne)
  have hn0 : 0 < n := Nat.cast_pos.1 ((div_nonneg (h0 one_pos) hpos.le).trans_lt hn)
  have := key n hn0
  rw [abs_mul, Nat.abs_cast] at this
  exact (((div_lt_iff₀ hpos).1 hn).trans_le this).false

/-- An antitone function on `(0, ∞)` with `G(x / n ^ (1 / α)) = n G(x)` for every natural `n ≥ 1`
is a multiple of `x ^ (-α)`. Every real `α` is allowed: for `α = 0` the hypothesis forces `G = 0`,
and for `α < 0` it forces `G ≤ 0`. -/
theorem AntitoneOn.apply_eq_mul_rpow_neg {G : ℝ → ℝ} (hG : AntitoneOn G (Ioi 0)) {α : ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ x, 0 < x → G (x / (n : ℝ) ^ α⁻¹) = n * G x)
    {x : ℝ} (hx : 0 < x) : G x = G 1 * x ^ (-α) := by
  rcases eq_or_ne α 0 with rfl | hα
  · have h1 := h 2 two_pos 1 one_pos
    have h2 := h 2 two_pos x hx
    simp only [inv_zero, Real.rpow_zero, div_one, Nat.cast_ofNat] at h1 h2
    rw [neg_zero, Real.rpow_zero]
    linarith
  -- `H(y) = G(y ^ (-1 / α))` is monotone or antitone, and `H(n y) = n H(y)`.
  have hH (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : 0 < y) :
      G ((n * y) ^ (-α⁻¹)) = n * G (y ^ (-α⁻¹)) := by
    rw [← h n hn _ (Real.rpow_pos_of_pos hy _), Real.mul_rpow n.cast_nonneg hy.le,
      Real.rpow_neg n.cast_nonneg, div_eq_inv_mul]
  have hx' : 0 < x ^ (-α) := Real.rpow_pos_of_pos hx _
  have hback : (x ^ (-α)) ^ (-α⁻¹) = x := by
    rw [← Real.rpow_mul hx.le, neg_mul_neg, mul_inv_cancel₀ hα, Real.rpow_one]
  have hlin : G ((x ^ (-α)) ^ (-α⁻¹)) = x ^ (-α) * G (1 ^ (-α⁻¹)) := by
    rcases lt_or_gt_of_ne hα with hα | hα
    · have hmono : MonotoneOn (fun y ↦ -G (y ^ (-α⁻¹))) (Ioi 0) := fun y hy z hz hyz ↦
        neg_le_neg (hG (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hz _)
          (Real.rpow_le_rpow (mem_Ioi.1 hy).le hyz (by simpa using hα.le)))
      simpa using hmono.apply_eq_mul_of_map_natCast_mul (fun n hn y hy ↦ by simp [hH n hn y hy]) hx'
    · exact MonotoneOn.apply_eq_mul_of_map_natCast_mul (H := fun y ↦ G (y ^ (-α⁻¹)))
        (fun y hy z hz hyz ↦ hG (Real.rpow_pos_of_pos hz _) (Real.rpow_pos_of_pos hy _)
          (Real.rpow_le_rpow_of_nonpos hy hyz (by simpa using hα.le))) hH hx'
  rw [← hback, hlin, hback, Real.one_rpow, mul_comm]

/-- **A scale invariant antitone function is constant**, in contrapositive form: if `G` is antitone
on `(0, ∞)`, is not constant there and satisfies `G(x / a) = G(x)` for all `x > 0`, with `a > 0`,
then `a = 1`. -/
theorem AntitoneOn.eq_one_of_forall_div_eq {G : ℝ → ℝ} (hG : AntitoneOn G (Ioi 0)) {a x y : ℝ}
    (ha : 0 < a) (h : ∀ z, 0 < z → G (z / a) = G z) (hx : 0 < x) (hy : 0 < y) (hxy : G x < G y) :
    a = 1 := by
  have hpow (k : ℕ) {z : ℝ} (hz : 0 < z) : G (z / a ^ k) = G z := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← div_div, h _ (by positivity), ih]
  refine le_antisymm (not_lt.1 fun h1 ↦ hxy.not_ge ?_) (not_lt.1 fun h1 ↦ hxy.not_ge ?_)
  · -- `x / a ^ k` is below `y` for large `k`.
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (x / y) h1
    rw [← hpow k hx]
    exact hG (mem_Ioi.2 (by positivity)) hy ((div_lt_comm₀ hy (by positivity)).1 hk).le
  · -- `y / a ^ k` is above `x` for large `k`.
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hy hx) h1
    rw [← hpow k hy]
    exact hG hx (mem_Ioi.2 (by positivity)) ((lt_div_comm₀ (by positivity) hx).1 hk).le

/-- **The scaling factors are powers.** Let `G` be antitone on `(0, ∞)` and positive at some
`x₀ > 0`, and suppose that `G(x / a n) = n G(x)` for all `n ≥ 1` and `x > 0`, with factors
`a n > 0`. Then there is `α > 0` with `a n = n ^ (1 / α)` for every `n ≥ 1`. -/
theorem AntitoneOn.exists_eq_rpow_inv {G : ℝ → ℝ} (hG : AntitoneOn G (Ioi 0)) {x₀ : ℝ}
    (hx₀ : 0 < x₀) (hG₀ : 0 < G x₀) {a : ℕ → ℝ} (ha : ∀ n, 0 < n → 0 < a n)
    (h : ∀ n : ℕ, 0 < n → ∀ x, 0 < x → G (x / a n) = n * G x) :
    ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, 0 < n → a n = (n : ℝ) ^ α⁻¹ := by
  -- Iterating the scaling relation and comparing at `x₀`.
  have hpow (n : ℕ) (hn : 0 < n) (j : ℕ) {x : ℝ} (hx : 0 < x) :
      G (x / a n ^ j) = (n : ℝ) ^ j * G x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← div_div, h n hn _ (div_pos hx (pow_pos (ha n hn) j)), ih]
      ring
  have key {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (j k : ℕ) (hjk : a m ^ j ≤ a n ^ k) :
      (m : ℝ) ^ j ≤ (n : ℝ) ^ k := by
    have := hG (mem_Ioi.2 (div_pos hx₀ (pow_pos (ha n hn) k)))
      (mem_Ioi.2 (div_pos hx₀ (pow_pos (ha m hm) j)))
      (div_le_div_of_nonneg_left hx₀.le (pow_pos (ha m hm) j) hjk)
    rw [hpow m hm j hx₀, hpow n hn k hx₀] at this
    exact le_of_mul_le_mul_right this hG₀
  have hone {n : ℕ} (hn : 1 < n) : 1 < a n := by
    by_contra! hle
    have := key (zero_lt_one.trans hn) one_pos 1 0 (by simpa using hle)
    simp only [pow_one, Nat.cast_one, one_pow, Nat.cast_le_one] at this
    lia
  have h2 := hone one_lt_two
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / Real.log (a 2), div_pos hlog2 (Real.log_pos h2), fun n hn ↦ ?_⟩
  rcases (Nat.succ_le_iff.2 hn).eq_or_lt with rfl | hn1
  · rw [Nat.cast_one, Real.one_rpow]
    have h2x := h 2 two_pos x₀ hx₀
    exact hG.eq_one_of_forall_div_eq (ha 1 one_pos) (by simpa using h 1 one_pos) hx₀
      (div_pos hx₀ (ha 2 two_pos)) (by push_cast at h2x; linarith)
  · have h3 := Real.log_mul_log_le_of_forall_pow_le (hone hn1).le h2.le (key hn two_pos)
    have h4 := Real.log_mul_log_le_of_forall_pow_le h2.le (hone hn1).le (key two_pos hn)
    rw [Nat.cast_two] at h3 h4
    rw [← Real.log_injOn_pos.eq_iff (ha n hn) (mem_Ioi.2 (by positivity)),
      Real.log_rpow (by positivity), inv_div]
    field_simp
    linarith
