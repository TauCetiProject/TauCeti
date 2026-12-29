/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.ZeroSum

/-!
# Choosing the Perron height for a conductor-uniform prime sum

In a truncated explicit formula, increasing the height `T` improves the truncation error but
worsens the zero-free region through `log (q * (T + 2))`. Choosing
`T = max (exp (sqrt (log x))) q` gives a saving with denominator `sqrt (log x) + log q`.
The height also controls the endpoint error in a dyadic decomposition of the prime sum.
For a whole-interval formula, the larger truncation error `T * log (q * x)^3` fits the same
saving: `T ≤ √x` leaves a power of `x` to absorb the logarithms.

In Linnik's range `x ≥ q ^ L`, the height `q² exp (√(log x))` is used instead. Its logarithmic
scale `log (q * (T + 2))` lies between `log q` and `4 log q + √(log x)`; for `L = 16 B²` the
cutoff logarithm is at least `B` times this scale, and a saving `exp (-c' log x / ℒ)` at this
scale splits into a small-modulus saving `exp (-c log x / log q)` and a large-cutoff saving
`exp (-c √(log x))`.

For the prime number theorem with the exceptional term, see Iwaniec–Kowalski,
*Analytic Number Theory*, Theorem 5.27.
-/

public section

open Real

namespace TauCeti

/-- The Perron denominator `√v + ℓ` is bounded by the conductor scale `ℓ` times
`v / (√v + ℓ) + 2`. -/
theorem sqrt_add_le_mul_div_add_two {v ℓ : ℝ} (hv : 0 ≤ v) (hℓ : 1 ≤ ℓ) :
    √v + ℓ ≤ ℓ * (v / (√v + ℓ) + 2) := by
  have hdiv : 0 ≤ v / (√v + ℓ) := by positivity
  have hs : √v - ℓ ≤ v / (√v + ℓ) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_sqrt hv, sq_nonneg ℓ]
  nlinarith [mul_nonneg hdiv (sub_nonneg.mpr hℓ)]

/-- The logarithmic prefactor at the original cutoff is bounded by the fourth power of the
logarithmic conductor, times a polynomial in the exponent available for the saving. -/
private theorem log_prefactor_le {u L : ℝ} (hu : 1 ≤ u) (hL : 0 ≤ L) :
    (u + L) ^ 2 ≤ 64 * u ^ 4 * (1 + L / (√L + u)) ^ 4 := by
  let r := L / (√L + u)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hscale : √L + u ≤ 2 * (u * (1 + r)) := by
    have h : √L + u ≤ u * (r + 2) := sqrt_add_le_mul_div_add_two hL hu
    nlinarith [mul_nonneg (show 0 ≤ u by linarith) hr]
  have hsq : u + L ≤ (√L + u) ^ 2 := by
    nlinarith [sq_sqrt hL, mul_nonneg (sqrt_nonneg L) (show 0 ≤ u by linarith),
      mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr hu)]
  calc
    (u + L) ^ 2 ≤ (2 * (u * (1 + r))) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by linarith) (hsq.trans (pow_le_pow_left₀ (by positivity) hscale 2)) 2
    _ = 16 * u ^ 4 * (1 + r) ^ 4 := by ring
    _ ≤ _ := by
      gcongr
      norm_num

/-- At the selected height, the logarithmic height lies between `2` and `log x / 2`. -/
private theorem perron_log_height_mem_Icc {L u : ℝ} (hL : 4 ≤ L) (huL : u ≤ L / 2) :
    max (√L) u ∈ Set.Icc (2 : ℝ) (L / 2) :=
  ⟨(Real.le_sqrt_of_sq_le (by linarith : (2 : ℝ) ^ 2 ≤ L)).trans (le_max_left _ _),
    max_le (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (L - 4)]⟩) huL⟩

/-- The zero-free-region term at the selected height has the same logarithmic prefactor as
truncated Perron, and a decay rate of at least `a / 3` in the mixed conductor scale. -/
private theorem perron_zero_error_at_height {a L u : ℝ} (ha : 0 ≤ a) (hL : 4 ≤ L)
    (hu : 0 ≤ u) (huL : u ≤ L / 2) :
    let r := L / (√L + u)
    let ell := u + log (exp (max (√L) u) + 2)
    ell ^ 2 * (exp L * exp (-a * L / ell)) ≤
      (u + L) ^ 2 * (exp L * exp (-(a / 3) * r)) := by
  let w := max (√L) u
  intro r ell
  obtain ⟨hw, hwL⟩ := perron_log_height_mem_Icc hL huL
  have hwexp : 2 ≤ exp w := by linarith [Real.add_one_le_exp w]
  have hlog : log (exp w + 2) ≤ w + 1 := by
    calc
      log (exp w + 2) ≤ log (exp w * exp 1) := by
        apply Real.log_le_log (by positivity)
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos w).le
        linarith only [h, hwexp]
      _ = w + 1 := by rw [← Real.exp_add, Real.log_exp]
  have he₀ : 0 < ell := by
    dsimp [ell]
    exact add_pos_of_nonneg_of_pos hu (Real.log_pos (by linarith))
  have he : ell ≤ 3 * (√L + u) := by
    have : w ≤ √L + u := max_le (by linarith) (by linarith [Real.sqrt_nonneg L])
    dsimp only [ell]
    linarith [Real.sqrt_nonneg L]
  have he' : ell ≤ u + L := by dsimp only [ell]; linarith
  have hwin : (a / 3) * r ≤ a * L / ell := by
    calc
      (a / 3) * r = (a * L) / (3 * (√L + u)) := by
        dsimp [r]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) he₀ he
  rw [neg_mul, neg_div, neg_mul]
  gcongr

/-- The saving from the zero-free region and the three other errors at the selected height,
prior to absorbing logarithmic factors. -/
private theorem perron_error_at_height {a L u : ℝ} (ha : 0 ≤ a) (hL : 4 ≤ L)
    (hu : 0 ≤ u) (huL : u ≤ L / 2) :
    let w := max (√L) u
    let r := L / (√L + u)
    let b := min (a / 3) 1
    let ell := u + log (exp w + 2)
    ell ^ 2 * (exp L * exp (-a * L / ell)) +
        (exp L / exp w) * (u + L) ^ 2 + exp w + L * (u + L) ^ 2 ≤
      5 * (u + L) ^ 2 * (exp L * exp (-b * r)) := by
  intro w r b ell
  have hL₀ : 0 ≤ L := by linarith
  have hwL : w ≤ L / 2 := (perron_log_height_mem_Icc hL huL).2
  have hden : 0 < √L + u := add_pos_of_pos_of_nonneg (Real.sqrt_pos_of_pos (by linarith)) hu
  have hr : 0 ≤ r := div_nonneg hL₀ hden.le
  have hrw : r ≤ w := by
    apply (div_le_iff₀ hden).mpr
    calc
      L = √L ^ 2 := (Real.sq_sqrt hL₀).symm
      _ ≤ w * (√L + u) := by
        rw [pow_two]
        exact mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (by linarith))
          (Real.sqrt_nonneg _) (by positivity)
  have hbr : b * r ≤ w := (mul_le_of_le_one_left hr (min_le_right _ _)).trans hrw
  have hzero : ell ^ 2 * (exp L * exp (-a * L / ell)) ≤
      (u + L) ^ 2 * (exp L * exp (-b * r)) := by
    refine (perron_zero_error_at_height ha hL hu huL).trans ?_
    gcongr
    exact min_le_left (a / 3) 1
  have hcut : exp L / exp w ≤ exp L * exp (-b * r) := by
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (exp_pos L).le
  have hend : exp w ≤ exp L * exp (-b * r) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdyad : L ≤ 2 * (exp L * exp (-b * r)) := by
    rw [← Real.exp_add]
    linarith [Real.add_one_le_exp (L / 2), Real.exp_le_exp.mpr
      (show L / 2 ≤ L + -b * r by linarith)]
  have hB : 1 ≤ (u + L) ^ 2 := one_le_pow₀ (by linarith)
  let E := exp L * exp (-b * r)
  let B := (u + L) ^ 2
  have hcut' := mul_le_mul_of_nonneg_right hcut (sq_nonneg (u + L))
  have hend' : exp w ≤ B * E := hend.trans (le_mul_of_one_le_left (by positivity) hB)
  have hdyad' := mul_le_mul_of_nonneg_right hdyad (sq_nonneg (u + L))
  refine (add_le_add (add_le_add (add_le_add hzero hcut') hend') hdyad').trans ?_
  exact (le_of_eq (by ring) : B * E + E * B + B * E + (2 * E) * B ≤ 5 * B * E)

/-- For any fixed positive zero-free-region constant `a`, there is a single constant `C`
bounding the sum of the zero-free-region, truncation and dyadic errors at the height
`max (exp (√(log x))) q`, which lies between `max 2 q` and `√x`. The decay rate is
`min (a / 3) 1 / 2`, and the logarithmic prefactor is `(log q) ^ 4`. -/
theorem exists_perron_height_mem_Icc_and_error_le {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ {q x : ℝ}, exp 1 ≤ q → exp 4 ≤ x → q ≤ √x →
      let T := max (exp (√(log x))) q
      let ell := log (q * (T + 2))
      T ∈ Set.Icc (max 2 q) (√x) ∧
        ell ^ 2 * (x * exp (-a * log x / ell)) + x / T * log (q * x) ^ 2 +
            T + log x * log (q * x) ^ 2 ≤
          C * x * (log q) ^ 4 * exp (-(min (a / 3) 1 / 2) * (log x / (√(log x) + log q))) := by
  let b := min (a / 3) 1 / 2
  have hb : 0 < b := half_pos (lt_min (by positivity) zero_lt_one)
  refine ⟨320 * ((4 : ℕ).factorial * exp b / b ^ 4), by positivity, ?_⟩
  intro q x hq hx hqx
  have hq₀ : 0 < q := (exp_pos _).trans_le hq
  have hx₀ : 0 < x := (exp_pos _).trans_le hx
  have hu : 1 ≤ log q := (Real.le_log_iff_exp_le hq₀).mpr hq
  have hL : 4 ≤ log x := (Real.le_log_iff_exp_le hx₀).mpr hx
  have huL : log q ≤ log x / 2 := by
    rw [← Real.log_sqrt hx₀.le]
    exact Real.log_le_log hq₀ hqx
  let L := log x
  let u := log q
  let w := max (√L) u
  let r := L / (√L + u)
  have hT : max (exp (√L)) q = exp w := by
    rw [show exp w = max (exp (√L)) (exp u) from Real.exp_monotone.map_max, Real.exp_log hq₀]
  dsimp only
  rw [hT]
  refine ⟨⟨max_le ?_ ?_, ?_⟩, ?_⟩
  · have hw : 2 ≤ w := (perron_log_height_mem_Icc hL huL).1
    linarith [Real.add_one_le_exp w]
  · rw [← Real.exp_log hq₀]
    exact Real.exp_le_exp.mpr (le_max_right _ _)
  · rw [← Real.exp_log (Real.sqrt_pos_of_pos hx₀), Real.log_sqrt hx₀.le]
    exact Real.exp_le_exp.mpr (perron_log_height_mem_Icc hL huL).2
  have h := perron_error_at_height ha.le hL (zero_le_one.trans hu) huL
  simp only [Real.exp_log hx₀] at h
  rw [Real.log_mul hq₀.ne' hx₀.ne', Real.log_mul hq₀.ne' (by positivity : exp w + 2 ≠ 0)]
  refine h.trans ?_
  have hr : 0 ≤ r := by dsimp [r, L, u]; positivity
  have hpoly : (u + L) ^ 2 ≤ 64 * u ^ 4 * (1 + r) ^ 4 :=
    log_prefactor_le hu (by linarith : 0 ≤ L)
  have hb' : min (a / 3) 1 = b + b := by dsimp [b]; ring
  calc
    5 * (log q + log x) ^ 2 * (x * exp (-(min (a / 3) 1) * r)) ≤
        5 * (64 * u ^ 4 * (1 + r) ^ 4) * (x * exp (-(min (a / 3) 1) * r)) := by
      gcongr
    _ = 320 * (x * u ^ 4) * ((1 + r) ^ 4 * exp (-(b + b) * r)) := by rw [hb']; ring
    _ ≤ 320 * (x * u ^ 4) * (((4 : ℕ).factorial * exp b / b ^ 4) * exp (-b * r)) :=
      mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_add_mul_le (t := r) hb
        (by linarith) 4) (by positivity)
    _ = _ := by ring

-- The larger whole-interval error is harmless because the selected height is at most `√x`.
private theorem perron_whole_range_error_tail_le {q x T b : ℝ}
    (hq : exp 1 ≤ q) (hx : exp 4 ≤ x) (hqx : q ≤ √x) (hT : T ≤ √x) (hb : b ≤ 1 / 2) :
    T * log (q * x) ^ 3 ≤ 18 ^ 3 *
      (x * exp (-b * (log x / (√(log x) + log q)))) := by
  have hq₀ : 0 < q := (exp_pos _).trans_le hq
  have hx₀ : 0 < x := (exp_pos _).trans_le hx
  have hu := (le_log_iff_exp_le hq₀).mpr hq
  have hL := (le_log_iff_exp_le hx₀).mpr hx
  have huL : log q ≤ log x / 2 := (log_sqrt hx₀.le) ▸ log_le_log hq₀ hqx
  have hs : 2 ≤ √(log x) := le_sqrt_of_sq_le (by linarith)
  have hlog : log (q * x) ≤ (3 / 2) * log x := by rw [log_mul hq₀.ne' hx₀.ne']; linarith
  have hlog₀ : 0 ≤ log (q * x) := by rw [log_mul hq₀.ne' hx₀.ne']; linarith
  have hr : log x / (√(log x) + log q) ≤ log x / 2 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  have hrate : b * (log x / (√(log x) + log q)) ≤ log x / 4 := by
    calc
      _ ≤ (1 / 2) * (log x / (√(log x) + log q)) := by gcongr
      _ ≤ _ := by linarith only [hr]
  have hxpow : x ^ (3 / 4 : ℝ) ≤ x * exp (-b * (log x / (√(log x) + log q))) := by
    rw [rpow_def_of_pos hx₀]
    calc
      _ ≤ exp (log x + -b * (log x / (√(log x) + log q))) :=
        exp_le_exp.mpr (by linarith only [hrate])
      _ = _ := by rw [exp_add, exp_log hx₀]
  calc
    _ ≤ √x * (((3 / 2 : ℝ) * log x) ^ 3) :=
      mul_le_mul hT (pow_le_pow_left₀ hlog₀ hlog _) (by positivity) (sqrt_nonneg _)
    _ = ((3 / 2 : ℝ) ^ 3) * (√x * log x ^ 3) := by rw [mul_pow]; ring
    _ ≤ ((3 / 2 : ℝ) ^ 3) * (√x * (12 ^ 3 * x ^ (1 / 4 : ℝ))) := by
      gcongr
      have h := log_pow_le_div_pow_mul_rpow (x := x) (ε := 1 / 4)
        (by linarith [add_one_le_exp (4 : ℝ)]) (by norm_num) 3
      norm_num at h ⊢
      exact h
    _ = 18 ^ 3 * x ^ (3 / 4 : ℝ) := by
      rw [sqrt_eq_rpow]
      calc
        _ = 18 ^ 3 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [← rpow_add hx₀]; norm_num
    _ ≤ _ := by gcongr

-- Put the zero sum, lower-endpoint cost and truncation error into the height budget.
private theorem whole_range_perron_budget_le {x T q ell F A W a e : ℝ}
    (hx : 1 ≤ x) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (hW : W ≤ A * ell ^ 2) (haT : a ≤ T) (he : |e| ≤ 1) :
    2 * F * W + 2 * |e| * a + A * (x / T * log (q * x) ^ 2 + T * log (q * x) ^ 3) ≤
      max 2 (2 * A) * (ell ^ 2 * F + x / T * log (q * x) ^ 2 + T +
        log x * log (q * x) ^ 2) + A * (T * log (q * x) ^ 3) := by
  let M : ℝ := max 2 (2 * A)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hx₀ := zero_le_one.trans hx
  have hlog := log_nonneg hx
  have h1 := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 2 * F)
  have h2 : |e| * T ≤ T := mul_le_of_le_one_left hT he
  have h2' := mul_le_mul_of_nonneg_left haT (abs_nonneg e)
  have h3 := mul_le_mul_of_nonneg_right (le_max_right 2 (2 * A))
    (by positivity : 0 ≤ ell ^ 2 * F)
  have h4 := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_max_right 2 (2 * A)] :
    A ≤ M) (mul_nonneg (div_nonneg hx₀ hT) (sq_nonneg (log (q * x))))
  have h5 := mul_le_mul_of_nonneg_right (le_max_left 2 (2 * A)) hT
  have h6 : 0 ≤ M * (log x * log (q * x) ^ 2) := mul_nonneg hM (mul_nonneg hlog (sq_nonneg _))
  dsimp [M] at h3 h4 h5 h6
  linarith only [h1, h2, h2', h3, h4, h5, h6]

/-- Convert the whole-interval truncated explicit formula at the selected Perron height to
its mixed-exponential estimate, with a possible real exceptional term retained. The input
formula has truncation error `O(x log²(qx) / T + T log³(qx))`, and the retained spectrum is
counted by capped reciprocals. The conclusion loses neither a factor of `log x` near exponent
zero nor a power of `log q` beyond the fourth. -/
theorem exists_norm_add_exceptionalTerm_le_of_perron_estimate {d : ℝ} (hd : 0 < d) (A : ℝ) :
    ∃ b > 0, ∃ C > 0, ∀ {q x : ℝ}, exp 1 ≤ q → exp 4 ≤ x → q ≤ √x →
      let T := max (exp (√(log x))) q
      let ell := log (q * (T + 2))
      ∀ (S : Finset ℂ) (m : ℂ → ℕ) (P : ℂ) (a β e : ℝ),
      1 ≤ a → a ≤ T → 1 / 2 ≤ β → β ≤ 1 → |e| ≤ 1 →
      (∀ ρ ∈ S, ρ.re ≤ 1 - d / ell) →
      (∑ ρ ∈ S, (m ρ : ℝ) * min 1 ‖ρ‖⁻¹) ≤ A * ell ^ 2 →
      ‖P + (∑ ρ ∈ S, (m ρ : ℂ) * (((x : ℂ) ^ ρ - (a : ℂ) ^ ρ) / ρ)) +
        ((e * ((x ^ β - a ^ β) / β) : ℝ) : ℂ)‖ ≤
        A * (x / T * log (q * x) ^ 2 + T * log (q * x) ^ 3) →
      ‖P + ((e * (x ^ β / β) : ℝ) : ℂ)‖ ≤
        C * x * log q ^ 4 * exp (-b * (log x / (√(log x) + log q))) := by
  let d' := min d (1 / 2)
  let b := min (d' / 3) 1 / 2
  have hd' : 0 < d' := lt_min hd (by norm_num)
  have hb : 0 < b := half_pos (lt_min (by positivity) zero_lt_one)
  have hb_le : b ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  obtain ⟨K, hK, hbudget⟩ := exists_perron_height_mem_Icc_and_error_le hd'
  let M := max 2 (2 * A)
  refine ⟨b, hb, M * K + max A 0 * 18 ^ 3, by dsimp [M]; positivity, ?_⟩
  intro q x hq hx hqx T ell S m P a β e ha haT hβ₀ hβ₁ he hS hcount hP
  obtain ⟨hT, herr⟩ := hbudget hq hx hqx
  have hq₀ : 0 < q := (exp_pos _).trans_le hq
  have hx₀ : 0 < x := (exp_pos _).trans_le hx
  have hu := (le_log_iff_exp_le hq₀).mpr hq
  have hx1 : 1 ≤ x := by linarith [add_one_le_exp (4 : ℝ)]
  have hTx : T ≤ x := hT.2.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx1))
  have hT₂ : 2 ≤ T := (le_max_left _ _).trans hT.1
  have hT₀ : 0 ≤ T := by linarith
  have hell : 1 ≤ ell := by
    dsimp [ell]
    rw [log_mul hq₀.ne' (by linarith : T + 2 ≠ 0)]
    linarith [log_nonneg (by linarith : 1 ≤ T + 2)]
  have hσ : 1 / 2 ≤ 1 - d' / ell := by
    have h := div_le_self hd'.le hell
    linarith [min_le_right d (1 / 2 : ℝ)]
  have hxσ : x ^ (1 - d' / ell) = x * exp (-d' * log x / ell) := by
    rw [rpow_def_of_pos hx₀, ← exp_log hx₀, ← exp_add, log_exp]
    congr 1
    ring
  have hS' ρ (hρ : ρ ∈ S) : ρ.re ≤ 1 - d' / ell := (hS ρ hρ).trans
    (sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)) _)
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ ↦ by positivity).trans hcount) (by positivity)
  have hmain := S.norm_add_exceptionalTerm_le_of_subtractedPerron m ha (haT.trans hTx)
    hσ hβ₀ hβ₁ hS' hP
  rw [hxσ] at hmain
  rw [max_eq_left hA]
  calc
    _ ≤ M * (ell ^ 2 * (x * exp (-d' * log x / ell)) + x / T * log (q * x) ^ 2 + T +
        log x * log (q * x) ^ 2) + A * (T * log (q * x) ^ 3) :=
      hmain.trans (whole_range_perron_budget_le hx1 hT₀ (by positivity) hcount haT he)
    _ ≤ _ := by
      have htail := perron_whole_range_error_tail_le hq hx hqx hT.2 hb_le
      have hpow : 1 ≤ log q ^ 4 := one_le_pow₀ hu
      have htail' := htail.trans (by
        gcongr
        exact le_mul_of_one_le_right hx₀.le hpow :
        _ ≤ 18 ^ 3 * (x * log q ^ 4 * exp (-b * (log x / (√(log x) + log q)))))
      exact (add_le_add (mul_le_mul_of_nonneg_left herr (by dsimp [M]; positivity))
        (mul_le_mul_of_nonneg_left htail' hA)).trans_eq (by ring)

/-- At the height `q² exp (√(log x))`, the logarithmic zero-counting scale is at least
`log q`. -/
theorem log_le_log_mul_sq_mul_exp_sqrt_log_add_two {q : ℝ} (x : ℝ) (hq : 1 ≤ q) :
    log q ≤ log (q * (q ^ 2 * exp (√(log x)) + 2)) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  exact log_le_log hq₀ (le_mul_of_one_le_right hq₀.le
    (le_add_of_nonneg_of_le (by positivity) one_le_two))

/-- At the height `q² exp (√(log x))`, with `q ≥ 2`, the logarithmic zero-counting scale is at
most `4 log q + √(log x)`. -/
theorem log_mul_sq_mul_exp_sqrt_log_add_two_le {q : ℝ} (x : ℝ) (hq : 2 ≤ q) :
    log (q * (q ^ 2 * exp (√(log x)) + 2)) ≤ 4 * log q + √(log x) := by
  have hq₀ : 0 < q := by linarith
  have hq₂ : 2 ≤ q ^ 2 := hq.trans (le_self_pow₀ (by linarith) (by decide))
  have hT : 2 ≤ q ^ 2 * exp (√(log x)) :=
    hq₂.trans (le_mul_of_one_le_right (by positivity) (one_le_exp (sqrt_nonneg _)))
  have hTp : 0 < q ^ 2 * exp (√(log x)) := by linarith
  rw [log_mul hq₀.ne' (by positivity)]
  have h := log_le_log (by positivity) (by linarith :
    q ^ 2 * exp (√(log x)) + 2 ≤ 2 * (q ^ 2 * exp (√(log x))))
  rw [log_mul two_ne_zero hTp.ne', log_mul (pow_ne_zero _ hq₀.ne') (exp_ne_zero _), log_exp,
    log_pow] at h
  push_cast at h
  linarith [log_le_log two_pos hq]

/-- For `q ≥ 2`, `B ≥ 1` and `x ≥ q ^ (16 B²)`, the cutoff logarithm `log x` is at least `4`
and at least `B` times the zero-counting scale `4 log q + √(log x)` at the height
`q² exp (√(log x))`. -/
theorem mul_four_mul_log_add_sqrt_log_le_log_of_rpow_le {q x B : ℝ} (hq : 2 ≤ q) (hB : 1 ≤ B)
    (hx : q ^ (16 * B ^ 2) ≤ x) :
    B * (4 * log q + √(log x)) ≤ log x ∧ 4 ≤ log x := by
  have hq₀ : 0 < q := by linarith
  have hqlog : 1 / 2 ≤ log q := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h.trans (log_le_log (by norm_num) hq)
  have h := log_le_log (rpow_pos_of_pos hq₀ _) hx
  rw [log_rpow hq₀] at h
  have hBsq : B ≤ B ^ 2 := le_self_pow₀ hB (by decide)
  have hB₁₆ : 0 ≤ 16 * B ^ 2 := by positivity
  have hBq : 0 ≤ B ^ 2 * log q := mul_nonneg (sq_nonneg B) (by linarith)
  have hxlog : 8 * B ^ 2 ≤ log x := by
    nlinarith only [h, mul_le_mul_of_nonneg_left hqlog hB₁₆]
  have hqpart : 4 * B * log q ≤ log x / 2 := by
    calc
      4 * B * log q ≤ 4 * B ^ 2 * log q := by gcongr
      _ ≤ log x / 2 := by linarith only [h, hBq]
  have hroot : 2 * B ≤ √(log x) := by
    rw [le_sqrt (by linarith) (by linarith : 0 ≤ log x)]
    nlinarith only [hxlog, sq_nonneg B]
  have hs := mul_le_mul_of_nonneg_right hroot (sqrt_nonneg (log x))
  rw [mul_self_sqrt (by linarith : 0 ≤ log x)] at hs
  constructor <;> nlinarith only [hs, hqpart, hxlog, hBsq, hB]

/-- If the zero-counting scale satisfies `0 < ℒ ≤ 4 log q + √(log x)`, then the saving
`exp (-(c / 4) log x / ℒ)` is at most the sum of the small-modulus saving
`exp (-(c / 20) log x / log q)` and the large-cutoff saving `exp (-(c / 20) √(log x))`. -/
theorem exp_neg_mul_log_div_le_exp_add_exp {q x ℒ c : ℝ} (hV : 0 < log x) (hℒ : 0 < ℒ)
    (hscale : ℒ ≤ 4 * log q + √(log x)) (hc : 0 ≤ c) :
    exp (-(c / 4) * log x / ℒ) ≤
      exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x)) := by
  have hcx : 0 ≤ c / 4 * log x := mul_nonneg (by positivity) hV.le
  have hcompare (u : ℝ) (hle : ℒ ≤ 5 * u) :
      exp (-(c / 4) * log x / ℒ) ≤ exp (-(c / 20) * log x / u) := by
    apply exp_le_exp.mpr
    calc
      _ ≤ -(c / 4) * log x / (5 * u) := by
        simpa only [neg_mul, neg_div] using neg_le_neg (div_le_div_of_nonneg_left hcx hℒ hle)
      _ = _ := by ring
  by_cases hs : √(log x) ≤ log q
  · exact (hcompare _ (hscale.trans (by linarith))).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  · have h := hcompare (√(log x)) (hscale.trans (by linarith [le_of_not_ge hs]))
    rw [mul_div_assoc (-(c / 20)), div_sqrt] at h
    exact h.trans (le_add_of_nonneg_left (exp_pos _).le)

end TauCeti
