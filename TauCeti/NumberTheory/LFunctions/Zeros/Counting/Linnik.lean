/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Weighted
import TauCeti.NumberTheory.Chebyshev.ExceptionalMainTerm

/-!
# Relative bounds for the high-real-part zero contribution in Linnik's range

At the Perron height `q² exp (√(log x))`, a log-free density estimate and the two zero-free
bounds give a sum over retained zeros proportional to the exceptional-zero-corrected Chebyshev
main term. This preserves a relative error even when the exceptional term nearly cancels `x`.
The sum is taken before dividing by the totient of the modulus.

See Iwaniec–Kowalski, *Analytic Number Theory*, Chapter 18, for the use of zero density and
repulsion in Linnik's argument, and Gallagher, *A large sieve density estimate near σ = 1*,
Invent. Math. 11 (1970), 329–339, after (29), for the exceptional-zero saving.
-/

public section

open _root_.Real

namespace TauCeti

/-- At height `q² exp (√(log x))`, the logarithmic zero-counting scale is bounded by
`4 log q + √(log x)`. It is also at least `log q`. -/
private theorem linnik_log_scale {q x : ℝ} (hq : 2 ≤ q) :
    let T := q ^ 2 * exp (√(log x))
    log q ≤ log (q * (T + 2)) ∧ log (q * (T + 2)) ≤ 4 * log q + √(log x) := by
  intro T
  have hq₀ : 0 < q := by linarith
  have hT : 2 ≤ T := by
    calc
      2 ≤ q ^ 2 := by nlinarith only [hq, sq_nonneg (q - 2)]
      _ ≤ T := le_mul_of_one_le_right (by positivity) (one_le_exp (sqrt_nonneg _))
  have hTp : 0 < T := by linarith
  rw [log_mul hq₀.ne' (by positivity)]
  refine ⟨le_add_of_nonneg_right (log_nonneg (by linarith)), ?_⟩
  have h := log_le_log (by positivity : 0 < T + 2) (by linarith : T + 2 ≤ 2 * T)
  rw [log_mul (by norm_num) hTp.ne'] at h
  have hlogT : log T = 2 * log q + √(log x) := by
    simp [T, log_mul (pow_ne_zero _ hq₀.ne') (exp_ne_zero _)]
  linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hq]

/-- Choose a power range in which the cutoff logarithm dominates the scale of the zero count
by a prescribed factor. The bound `4 ≤ log x` also suffices for the Chebyshev main term. -/
private theorem linnik_log_cutoff {q x B : ℝ} (hq : 2 ≤ q) (hB : 1 ≤ B)
    (hx : q ^ (16 * B ^ 2) ≤ x) :
    B * (4 * log q + √(log x)) ≤ log x ∧ 4 ≤ log x := by
  have hq₀ : 0 < q := by linarith
  have hqlog : 1 / 2 ≤ log q := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h.trans (log_le_log (by norm_num) hq)
  have h := log_le_log (rpow_pos_of_pos hq₀ _) hx
  rw [log_rpow hq₀] at h
  have hBsq : B ≤ B ^ 2 := by nlinarith only [hB, sq_nonneg (B - 1)]
  have hxlog : 8 * B ^ 2 ≤ log x := by
    nlinarith only [h, mul_le_mul_of_nonneg_left hqlog (show 0 ≤ 16 * B ^ 2 by positivity)]
  have hqpart : 4 * B * log q ≤ log x / 2 := by
    calc
      4 * B * log q ≤ 4 * B ^ 2 * log q := by gcongr
      _ ≤ log x / 2 := by linarith only [h, show 0 ≤ B ^ 2 * log q by positivity]
  have hroot : 2 * B ≤ √(log x) := by
    rw [le_sqrt (by positivity) (by linarith : 0 ≤ log x)]
    nlinarith only [hxlog, sq_nonneg B]
  have hs := mul_le_mul_of_nonneg_right hroot (sqrt_nonneg (log x))
  rw [mul_self_sqrt (by linarith : 0 ≤ log x)] at hs
  constructor <;> nlinarith only [hs, hqpart, hxlog, hBsq, hB]

/-- The exponential saving at the Perron scale splits into the small-modulus and large-cutoff
savings. -/
private theorem linnik_exp_le {q x ℒ c : ℝ} (hV : 0 < log x)
    (hℒ : 0 < ℒ) (hscale : ℒ ≤ 4 * log q + √(log x)) (hc : 0 ≤ c) :
    exp (-(c / 4) * log x / ℒ) ≤
      exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x)) := by
  have hcompare (u : ℝ) (hle : ℒ ≤ 5 * u) :
      exp (-(c / 4) * log x / ℒ) ≤ exp (-(c / 20) * log x / u) := by
    apply exp_le_exp.mpr
    calc
      _ ≤ -(c / 4) * log x / (5 * u) := by
        simpa only [neg_mul, neg_div] using neg_le_neg
          (div_le_div_of_nonneg_left (show 0 ≤ c / 4 * log x by positivity) hℒ hle)
      _ = _ := by ring
  by_cases hs : √(log x) ≤ log q
  · exact (hcompare _ (hscale.trans (by linarith))).trans
      (le_add_of_nonneg_right (exp_pos _).le)
  · have hu := sqrt_pos.mpr hV
    have heq : log x / √(log x) = √(log x) := by
      rw [div_eq_iff hu.ne', mul_self_sqrt hV.le]
    have h := hcompare (√(log x)) (hscale.trans (by linarith [le_of_not_ge hs]))
    rw [mul_div_assoc (-(c / 20)), heq] at h
    exact h.trans (le_add_of_nonneg_left (exp_pos _).le)

/-- The exceptional gap factor from the zero sum is dominated by the amount of the Chebyshev
main term left after subtraction. With no exceptional real zero the main term is just `x`. -/
private theorem linnik_depletion_le {x ℒ κ a : ℝ} (hx : 0 < x) (hV : 4 ≤ log x)
    (hLV : ℒ ≤ log x) (hκ : 0 < κ) (ha : a ≤ 1)
    (β : Option ℝ) (hβ : ∀ b ∈ β, b ∈ Set.Ico (1 / 2 : ℝ) 1) :
    x * min 1 (β.elim 1 (fun b ↦ (1 - b) * ℒ / κ)) ≤
      4 * max 1 κ⁻¹ * (x - β.elim 0 (fun b ↦ a * (x ^ b / b))) := by
  rcases β with _ | b
  · simp only [Option.elim, min_self, mul_one, sub_zero]
    exact le_mul_of_one_le_left hx.le (by linarith [le_max_left (1 : ℝ) κ⁻¹])
  simp only [Option.elim]
  have hb := hβ b (by simp)
  have hb₀ : 0 < b := by linarith [hb.1]
  have hs : 2 / b ≤ log x := by
    rw [div_le_iff₀ hb₀]
    nlinarith only [hb.1, hV, mul_nonneg (sub_nonneg.mpr hV) (show 0 ≤ b by positivity)]
  have hmain := mul_min_one_le_sub_mul_rpow_div hb₀ hb.2.le ((le_log_iff_exp_le hx).mp hs) ha
  let M := max 1 κ⁻¹
  let u := (1 - b) * log x
  have hM : 1 ≤ M := le_max_left ..
  have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hb.2.le) (by linarith)
  have hscaled : (1 - b) * ℒ / κ ≤ M * u := by
    rw [div_eq_mul_inv, mul_comm M]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hLV (sub_nonneg.mpr hb.2.le)) :
      (1 - b) * ℒ ≤ u) (le_max_right (1 : ℝ) κ⁻¹) (by positivity) hu
  have hmin : min 1 ((1 - b) * ℒ / κ) ≤ M * min 1 u := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ M), mul_one]
    exact le_min ((min_le_left ..).trans hM) ((min_le_right ..).trans hscaled)
  calc
    _ ≤ x * (M * min 1 u) := mul_le_mul_of_nonneg_left hmin hx.le
    _ = (4 * M) * (x * (min 1 u / 4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (by positivity)

/-- In Linnik's power range, the contribution of the retained zeros with real part at least
`1/2` has a relative bound against the corrected Chebyshev main term. The index set can
include zeros from several characters; `m` counts multiplicities, and each kernel contribution
`w i` is at most `4 * x ^ (Re (ρ i))`. An exceptional zero `β` is omitted from the list and
enters the main term with coefficient `a ≤ 1`; use `none` if there is no exceptional zero.
The input density and gap estimates refer to the *remaining* zeros only. The cutoff
exponent is uniform in the modulus, cutoff, and zero data. -/
theorem sum_mul_le_linnik_relative_of_cumulative_le {A C c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 < κ) :
    ∃ L > (0 : ℝ), ∀ {q x : ℝ}, 2 ≤ q → q ^ L ≤ x →
      ∀ {ι : Type*} {s : Finset ι} (ρ : ι → ℂ) (m : ι → ℕ) (w : ι → ℝ)
        (β : Option ℝ) {a : ℝ}, a ≤ 1 → (∀ b ∈ β, b ∈ Set.Ico (1 / 2 : ℝ) 1) →
      let ℒ := log (q * (q ^ 2 * exp (√(log x)) + 2))
      let D := β.elim 1 (fun b ↦ (1 - b) * ℒ / κ)
      (∀ i ∈ s, 1 / 2 ≤ (ρ i).re ∧ w i ≤ 4 * x ^ (ρ i).re) →
      (∀ i ∈ s, max (c / ℒ) (κ / ℒ * log D⁻¹) ≤ 1 - (ρ i).re) →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1,
        (∑ i ∈ s.filter (fun i ↦ σ ≤ (ρ i).re), (m i : ℝ)) ≤ C * exp (A * ℒ * (1 - σ))) →
      (∑ i ∈ s, (m i : ℝ) * w i) ≤
        32 * C * max 1 κ⁻¹ *
          (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) *
          (x - β.elim 0 (fun b ↦ a * (x ^ b / b))) := by
  let B := max 1 (max (2 * A) (4 / κ))
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨16 * B ^ 2, by positivity, ?_⟩
  intro q x hq hx ι s ρ m w β a ha hβ ℒ D hρ hgap hcount
  obtain ⟨hQℒ, hℒscale⟩ := linnik_log_scale (x := x) hq
  obtain ⟨hscale, hV₄⟩ := linnik_log_cutoff hq hB hx
  have hQ : 0 < log q := log_pos (by linarith)
  have hℒ : 0 < ℒ := hQ.trans_le hQℒ
  have hBℒ := (mul_le_mul_of_nonneg_left hℒscale (show 0 ≤ B by positivity)).trans hscale
  have hLV : ℒ ≤ log x := (le_mul_of_one_le_left hℒ.le hB).trans hBℒ
  have hD : 0 < D := by
    cases β with
    | none => simp [D]
    | some b =>
      have hb : b < 1 := (hβ b (by simp)).2
      simpa only [D, Option.elim] using div_pos (mul_pos (sub_pos.mpr hb) hℒ) hκ
  have hx₀ : 0 < x := (rpow_pos_of_pos (by linarith) _).trans_le hx
  have hexp : exp (max (2 * A) (4 / κ) * ℒ) ≤ x := (le_log_iff_exp_le hx₀).mp
    ((mul_le_mul_of_nonneg_right (le_max_right 1 _) hℒ.le).trans hBℒ)
  have hsum := sum_rpow_re_sub_one_le_of_cumulative_le ρ m hℒ hc hκ hD hexp
    (fun i hi ↦ (hρ i hi).1) hgap hcount
  have hdepletion := linnik_depletion_le hx₀ hV₄ hLV hκ ha β hβ
  have hdecay := linnik_exp_le (q := q) (x := x) (by linarith) hℒ hℒscale hc
  have hC : 0 ≤ C := by
    simpa using (Finset.sum_nonneg (fun i _ ↦ Nat.cast_nonneg (m i))).trans (hcount 1 (by norm_num))
  calc
    _ ≤ 4 * x * ∑ i ∈ s, (m i : ℝ) * x ^ ((ρ i).re - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [← mul_left_comm (m i : ℝ), mul_assoc 4 x, rpow_sub_one hx₀.ne',
        mul_div_cancel₀ _ hx₀.ne']
      exact mul_le_mul_of_nonneg_left (hρ i hi).2 (Nat.cast_nonneg _)
    _ ≤ 8 * C * (x * min 1 D) * exp (-(c / 4) * log x / ℒ) := by
      calc
        _ ≤ 4 * x * (2 * C * min 1 D * exp (-(c / 4) * log x / ℒ)) := by gcongr
        _ = _ := by ring
    _ ≤ _ := by
      calc
        _ ≤ 8 * C * (4 * max 1 κ⁻¹ * (x - β.elim 0 (fun b ↦ a * (x ^ b / b)))) *
            (exp (-(c / 20) * log x / log q) + exp (-(c / 20) * √(log x))) := by
          have h := mul_le_mul_of_nonneg_left hdepletion (by positivity : 0 ≤ 8 * C)
          exact mul_le_mul h hdecay (exp_pos _).le
            ((by positivity : 0 ≤ 8 * C * (x * min 1 D)).trans h)
        _ = _ := by ring

end TauCeti
