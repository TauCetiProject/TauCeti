/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Weighted
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm

/-!
# The retained Perron zero contribution in Linnik's range

At height `q² exp (√(log x))`, the contribution of the retained zeros with real part at
least `1/2` is small **relative** to the Chebyshev main term, even in the class depleted
by an exceptional zero. We use the cumulative density estimate and repulsion in
`sum_rpow_re_sub_one_le_of_cumulative_le`, followed by the lower bound for the depleted
main term. For the analytic context see Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18.
-/

public section

open Real Finset

namespace TauCeti

-- The cutoff must pay for both parts of the conductor logarithm, uniformly in the modulus.
private theorem linnik_log_height_bounds {q x B : ℝ} (hq : 2 ≤ q) (hB : 1 ≤ B)
    (hx : q ^ max (8 * B) ((2 * B) ^ 2 / log 2) ≤ x) :
    let ℒ := log (q * (q ^ 2 * exp (√(log x)) + 2))
    0 < ℒ ∧ B * ℒ ≤ log x ∧ ℒ ≤ 5 * max (log q) (√(log x)) ∧ 4 ≤ log x := by
  have hq₀ : 0 < q := by linarith
  have hlog₂ : 0 < log 2 := log_pos one_lt_two
  have hqlog : log 2 ≤ log q := log_le_log (by norm_num) hq
  have hsize := log_le_log (rpow_pos_of_pos hq₀ _) hx
  rw [log_rpow hq₀] at hsize
  have h₁ : 8 * B * log q ≤ log x :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith)).trans hsize
  have h₂ : (2 * B) ^ 2 ≤ log x := calc
    _ = (2 * B) ^ 2 / log 2 * log 2 := (div_mul_cancel₀ _ hlog₂.ne').symm
    _ ≤ (2 * B) ^ 2 / log 2 * log q := by gcongr
    _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith)).trans hsize
  have hxlog : 0 ≤ log x := (sq_nonneg _).trans h₂
  have hs : 2 * B ≤ √(log x) := (le_sqrt (by positivity) hxlog).mpr h₂
  have hs' := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (log x))
  rw [mul_assoc, mul_self_sqrt hxlog] at hs'
  let T := q ^ 2 * exp (√(log x))
  have hT : 2 ≤ T := calc
    2 ≤ q ^ 2 := by nlinarith
    _ ≤ T := le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (sqrt_nonneg _))
  have hlogT : log T = 2 * log q + √(log x) := by
    rw [show T = q ^ 2 * exp (√(log x)) by rfl, log_mul (by positivity) (exp_ne_zero _),
      log_pow, log_exp]
    norm_num
  have hupper : log (q * (T + 2)) ≤ 4 * log q + √(log x) := calc
    _ ≤ log (q * (2 * T)) := by gcongr; linarith
    _ = log q + (log 2 + log T) := by
      rw [log_mul hq₀.ne' (by positivity), log_mul (by norm_num) (by linarith)]
    _ ≤ _ := by linarith
  have hpos : 0 < log (q * (T + 2)) := log_pos (by nlinarith)
  exact ⟨hpos, (mul_le_mul_of_nonneg_left hupper (by linarith)).trans (by linarith),
    hupper.trans (by linarith [le_max_left (log q) (√(log x)), le_max_right (log q) (√(log x))]),
    by nlinarith⟩

-- Bound the conductor-scale exponential by the sum of the two range-specific exponentials.
private theorem exp_neg_log_div_le_linnik {q x ℒ c : ℝ} (hx : 1 < x)
    (hℒ : 0 < ℒ) (hc : 0 ≤ c) (hmax : ℒ ≤ 5 * max (log q) (√(log x))) :
    exp (-(c / 4) * log x / ℒ) ≤
      exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x)) := by
  have hxlog := log_pos hx
  have hs := sqrt_pos.mpr hxlog
  have h := div_le_div_of_nonneg_left (show 0 ≤ c / 4 * log x by positivity) hℒ hmax
  have h' : exp (-(c / 4) * log x / ℒ) ≤
      exp (-(c / 20) * log x / max (log q) (√(log x))) := by
    apply exp_le_exp.mpr
    calc
      _ ≤ -(c / 4 * log x / (5 * max (log q) (√(log x)))) := by
        simpa only [neg_mul, neg_div] using neg_le_neg h
      _ = _ := by ring
  rcases le_total (log q) (√(log x)) with hle | hle
  · have hdiv : log x / √(log x) = √(log x) :=
      (div_eq_iff hs.ne').mpr (mul_self_sqrt hxlog.le).symm
    rw [max_eq_right hle, mul_div_assoc (-(c / 20)), hdiv] at h'
    exact h'.trans (le_add_of_nonneg_left (exp_nonneg _))
  · rw [max_eq_left hle] at h'
    exact h'.trans (le_add_of_nonneg_right (exp_nonneg _))

-- Compare the repulsion saving with the Chebyshev main term, including the no-zero case.
private theorem linnik_depletion_le_main {x ℒ κ a β : ℝ} (hx₀ : 0 < x)
    (hV : ℒ ≤ log x) (hlog : 4 ≤ log x) (hκ : 0 < κ) (ha : a ≤ 1)
    (hβ : a ≠ 0 → 1 / 2 ≤ β ∧ β < 1) :
    let D := if a = 0 then 1 else (1 - β) * ℒ / κ
    x * min 1 D ≤ 4 * max 1 κ⁻¹ * (x - a * (x ^ β / β)) := by
  intro D
  by_cases h : a = 0
  · simp [D, h]
    nlinarith [le_max_left (1 : ℝ) (κ⁻¹ : ℝ)]
  obtain ⟨hβ₀, hβ₁⟩ := hβ h
  have hm :=
    min_mul_of_nonneg (a := (1 : ℝ)) (b := (1 - β) * log x) (c := max 1 κ⁻¹) (by positivity)
  have hmin : min 1 D ≤ min 1 ((1 - β) * log x) * max 1 κ⁻¹ := by
    rw [hm]
    apply le_min ((min_le_left ..).trans (by simp))
    refine (min_le_right ..).trans ?_
    simp only [D, ite_eq_right h, div_eq_mul_inv]
    gcongr
    exact le_max_right ..
  have hbpos : 0 < β := by linarith
  have hcut : exp (2 / β) ≤ x := (le_log_iff_exp_le hx₀).1
    ((div_le_iff₀ hbpos).2 (by linarith : 2 ≤ 4 * β) |>.trans hlog)
  have hmain := mul_min_one_le_sub_mul_rpow_div hbpos hβ₁.le hcut ha
  calc
    _ ≤ x * (min 1 ((1 - β) * log x) * max 1 κ⁻¹) := by gcongr
    _ = (4 * max 1 κ⁻¹) * (x * (min 1 ((1 - β) * log x) / 4)) := by ring
    _ ≤ _ := by gcongr

-- With real part at least one half, the Perron denominator costs at most two.
private theorem norm_perron_sum_le_of_one_half_le_re {ι : Type*} {s : Finset ι}
    (ρ : ι → ℂ) (m : ι → ℕ) (w : ι → ℂ) (y : ι → ℝ) {x : ℝ} (hx₀ : 0 < x)
    (hstrip : ∀ i ∈ s, 1 / 2 ≤ (ρ i).re) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc 0 x) :
    ‖∑ i ∈ s, w i * (m i : ℂ) * (((x : ℂ) ^ ρ i - (y i : ℂ) ^ ρ i) / ρ i)‖ ≤
      4 * x * ∑ i ∈ s, (m i : ℝ) * x ^ ((ρ i).re - 1) := by
  have hkernel : ∀ i ∈ s, ‖((x : ℂ) ^ ρ i - (y i : ℂ) ^ ρ i) / ρ i‖ ≤ 4 * x ^ (ρ i).re := by
    intro i hi
    have hz : 1 / 2 ≤ ‖ρ i‖ := (hstrip i hi).trans (Complex.re_le_norm _)
    have hy' : ‖(y i : ℂ) ^ ρ i‖ ≤ x ^ (ρ i).re := by
      rcases (hy i hi).1.eq_or_lt with heq | hpos
      · have hz₀ : ρ i ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        rw [← heq, Complex.ofReal_zero, Complex.zero_cpow hz₀, norm_zero]
        positivity
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        exact rpow_le_rpow hpos.le (hy i hi).2 (by linarith [hstrip i hi])
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖ρ i‖)]
    calc
      _ ≤ ‖(x : ℂ) ^ ρ i‖ + ‖(y i : ℂ) ^ ρ i‖ := norm_sub_le ..
      _ ≤ 4 * x ^ (ρ i).re * ‖ρ i‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx₀]
        nlinarith [mul_nonneg (rpow_nonneg hx₀.le (ρ i).re) (sub_nonneg.mpr hz)]
  have hsum := norm_sum_le s (fun i ↦ w i * (m i : ℂ) * (((x : ℂ) ^ ρ i - (y i : ℂ) ^ ρ i) / ρ i))
  refine hsum.trans ?_
  calc
    _ ≤ ∑ i ∈ s, 4 * x * ((m i : ℝ) * x ^ ((ρ i).re - 1)) := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul, norm_mul, Complex.norm_natCast, rpow_sub hx₀, rpow_one]
      calc
        _ ≤ 1 * (m i : ℝ) * (4 * x ^ (ρ i).re) := by
          gcongr
          · exact hw i hi
          · exact hkernel i hi
        _ = _ := by field_simp
    _ = _ := by rw [mul_sum]

/-- In Linnik's range, the retained zeros with real part at least `1/2` have a small Perron
contribution relative to the Chebyshev main term `x - a * x^β / β`. The finite family may
index zeros of several characters, with multiplicities and weights of norm at most one.
The cutoff exponent is uniform in the family, the modulus, and the exceptional zero.
The endpoints `y i` may differ across characters; `0` gives the unsubtracted kernel.

Use `a = 0` when there is no exceptional term (then `β` is immaterial). A nonzero `a`
uses the scaled gap `D = (1 - β) ℒ / κ` in the repulsion hypothesis. The common factor
`1 / φ(q)` in the progression error and main term is omitted on both sides. -/
theorem norm_retained_perron_zero_sum_le_in_linnik_range {ι : Type*} {A C c κ : ℝ}
    (hc : 0 ≤ c) (hκ : 0 < κ) :
    ∃ L > (0 : ℝ), ∀ {s : Finset ι} (ρ : ι → ℂ) (m : ι → ℕ) (w : ι → ℂ) (y : ι → ℝ)
      {q x a β : ℝ}, 2 ≤ q → q ^ L ≤ x → a ≤ 1 →
      (a ≠ 0 → 1 / 2 ≤ β ∧ β < 1) →
      let ℒ := log (q * (q ^ 2 * exp (√(log x)) + 2))
      let D := if a = 0 then 1 else (1 - β) * ℒ / κ
      (∀ i ∈ s, 1 / 2 ≤ (ρ i).re) →
      (∀ i ∈ s, max (c / ℒ) (κ / ℒ * log D⁻¹) ≤ 1 - (ρ i).re) →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
        (∑ i ∈ s.filter (fun i ↦ σ ≤ (ρ i).re), (m i : ℝ)) ≤ C * exp (A * ℒ * (1 - σ))) →
      (∀ i ∈ s, ‖w i‖ ≤ 1) → (∀ i ∈ s, y i ∈ Set.Icc 0 x) →
      ‖∑ i ∈ s, w i * (m i : ℂ) * (((x : ℂ) ^ ρ i - (y i : ℂ) ^ ρ i) / ρ i)‖ ≤
        (32 * C * max 1 κ⁻¹) *
          (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) *
          (x - a * (x ^ β / β)) := by
  let B := max 1 (max (2 * A) (4 / κ))
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨max (8 * B) ((2 * B) ^ 2 / log 2), lt_of_lt_of_le (by linarith) (le_max_left ..), ?_⟩
  intro s ρ m w y q x a β hq hx ha hβ ℒ D hstrip hgap hcount hw hy
  obtain ⟨hℒ, hsize, hmax, hlog⟩ := linnik_log_height_bounds hq hB hx
  have hx₀ : 0 < x := (rpow_pos_of_pos (by linarith) _).trans_le hx
  have hx₁ : 1 < x := (log_pos_iff hx₀.le).1 (by linarith)
  have hV : ℒ ≤ log x := (le_mul_of_one_le_left hℒ.le hB).trans hsize
  have hD : 0 < D := by
    dsimp [D]
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos (mul_pos (sub_pos.mpr (hβ h).2) hℒ) hκ
  have hthreshold : exp (max (2 * A) (4 / κ) * ℒ) ≤ x :=
    (le_log_iff_exp_le hx₀).1 ((mul_le_mul_of_nonneg_right (le_max_right ..) hℒ.le).trans hsize)
  have hweighted :=
    sum_rpow_re_sub_one_le_of_cumulative_le ρ m hℒ hc hκ hD hthreshold hstrip hgap hcount
  have hC : 0 ≤ C := by
    simpa using (sum_nonneg (s := s.filter (fun i ↦ 1 ≤ (ρ i).re))
      (fun i _ ↦ Nat.cast_nonneg (α := ℝ) (m i))).trans (hcount 1 (by norm_num))
  have hmain := linnik_depletion_le_main hx₀ hV hlog hκ ha hβ
  refine (norm_perron_sum_le_of_one_half_le_re ρ m w y hx₀ hstrip hw hy).trans ?_
  calc
    _ ≤ 4 * x * (2 * C * min 1 D * exp (-(c / 4) * log x / ℒ)) := by gcongr
    _ = (8 * C) * exp (-(c / 4) * log x / ℒ) * (x * min 1 D) := by ring
    _ ≤ (8 * C) * (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) *
        (4 * max 1 κ⁻¹ * (x - a * (x ^ β / β))) := by
      gcongr
      exact exp_neg_log_div_le_linnik hx₁ hℒ hc hmax
    _ = _ := by ring

end TauCeti
