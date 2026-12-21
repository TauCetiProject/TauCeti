/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Increments of antiderivatives of complex powers near `0`

For `a : ℂ`, an antiderivative of `s ↦ s^{-(a+1)}` on `s > 0` is `s^{-a}/(-a)`, or `log s` when
`a = 0`. Over a geometric interval `[q t, t]` its increment has norm `k t^{-Re a}` for a constant
`k`, and for a suitable `q ∈ (0, 1)` this constant is positive. When `Re a ≥ 0` these increments do
not tend to `0` as `t → 0+`, so a function whose derivative is `C s^{-(a+1)} (1 + o(1))` near `0`
can have a limit at `0+` only if `C = 0`. This is the step that rules out the second solution of a
differential equation with a regular singular point at `0` whose indicial exponents are `0` and
`-a`, for instance the Jacobi equation, where `a = 2α`.

## Main results

* `Complex.exists_hasDerivAt_cpow_norm_sub`: an antiderivative `P` of `s^{-(a+1)}` on `s > 0` and
  `q ∈ (0, 1)`, `k > 0` with `‖P t - P (q t)‖ = k t^{-Re a}` for all `t > 0`.
* `Complex.norm_mul_le_norm_sub_of_hasDerivAt`: the corresponding lower bound on one interval
  `[q t, t] ⊆ (0, 1]` for a function with derivative `C s^{-(a+1)} g(s)`, `g` close to `1`.
* `Complex.eq_zero_of_hasDerivAt_cpow_mul`: if `H' = C s^{-(a+1)} g(s)` near `0+` with `g → 1`,
  `Re a ≥ 0` and `H` has a limit at `0+`, then `C = 0`.
-/

public section

open Filter Set Topology

namespace Complex

/-- An antiderivative `P` of `s^{-(a+1)}` on `s > 0` whose increment over `[q t, t]` has norm
`k t^{-Re a}`, for some `q ∈ (0, 1)` and `k > 0`. -/
theorem exists_hasDerivAt_cpow_norm_sub (a : ℂ) :
    ∃ P : ℝ → ℂ, ∃ q k : ℝ, 0 < q ∧ q < 1 ∧ 0 < k ∧
      (∀ s : ℝ, 0 < s → HasDerivAt P ((s : ℂ) ^ (-(a + 1))) s) ∧
      ∀ t : ℝ, 0 < t → ‖P t - P (q * t)‖ = k * t ^ (-a.re) := by
  rcases eq_or_ne a 0 with rfl | ha
  · -- For `a = 0` the antiderivative is `log s`, with increment `-log q`.
    refine ⟨fun s => (Real.log s : ℂ), Real.exp (-1), 1, Real.exp_pos _,
      Real.exp_lt_one_iff.mpr (by norm_num), one_pos, fun s hs => ?_, fun t ht => ?_⟩
    · simpa [cpow_neg_one] using (Real.hasDerivAt_log hs.ne').ofReal_comp
    · dsimp only
      rw [Real.log_mul (Real.exp_pos _).ne' ht.ne', Real.log_exp]
      simp
  · -- Otherwise it is `s^{-a}/(-a)`, and `q = e^{-θ}` with `θ ‖a‖ < 1` gives `q^{-a} ≠ 1`.
    set θ : ℝ := (‖a‖ + 1)⁻¹
    have hθ : 0 < θ := by positivity
    have hq : ((Real.exp (-θ) : ℝ) : ℂ) ^ (-a) = exp (θ * a) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ← ofReal_log
        (Real.exp_pos _).le, Real.log_exp]
      push_cast
      ring_nf
    have hne : 1 - exp (θ * a) ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, Complex.exp_eq_one_iff]
      rintro ⟨n, hn⟩
      have hnorm : θ * ‖a‖ = |(n : ℝ)| * (2 * Real.pi) := by
        simpa [norm_mul, abs_of_pos hθ, abs_of_pos Real.pi_pos] using congrArg norm hn
      have hlt : θ * ‖a‖ < 1 := by
        rw [← div_eq_inv_mul, div_lt_one (by positivity)]
        linarith
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [Int.cast_zero, zero_mul, mul_eq_zero, ofReal_eq_zero] at hn
        exact hn.elim hθ.ne' ha
      · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        nlinarith [Real.two_le_pi]
    refine ⟨fun s => (s : ℂ) ^ (-a) / (-a), Real.exp (-θ), ‖1 - exp (θ * a)‖ / ‖a‖,
      Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ), by positivity,
      fun s hs => ?_, fun t ht => ?_⟩
    · have h := hasDerivAt_ofReal_cpow_const' hs.ne' (r := -(a + 1))
        (by rwa [Ne, neg_inj, add_eq_right])
      -- `hasDerivAt_ofReal_cpow_const'` states the antiderivative with exponent `-(a + 1) + 1`.
      have he : -(a + 1) + 1 = -a := by ring
      rwa [he] at h
    · simp only [ofReal_mul, ofReal_mul_cpow (Real.exp_pos _).le, hq]
      simp [norm_cpow_eq_rpow_re_of_pos ht, ← sub_div, ← one_sub_mul]
      ring

/-- The increment estimate behind `Complex.eq_zero_of_hasDerivAt_cpow_mul`: if on
`[q t, t] ⊆ (0, 1]` the derivative of `H` is `C s^{-(a+1)} g(s)` with
`‖g(s) - 1‖ ≤ (k/2) q^{Re a + 1}`, and `P` is an antiderivative of `s^{-(a+1)}` with increment of
norm `k t^{-Re a}` over `[q t, t]`, then `‖C‖ k / 2 ≤ ‖H t - H (q t)‖` when `Re a ≥ 0`. -/
theorem norm_mul_le_norm_sub_of_hasDerivAt {a C : ℂ} (ha : 0 ≤ a.re) {H g P : ℝ → ℂ}
    {q k t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hk : 0 < k) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hP : ∀ s ∈ Icc (q * t) t, HasDerivAt P ((s : ℂ) ^ (-(a + 1))) s)
    (hPk : ‖P t - P (q * t)‖ = k * t ^ (-a.re))
    (hH : ∀ s ∈ Icc (q * t) t, HasDerivAt H (C * (s : ℂ) ^ (-(a + 1)) * g s) s)
    (hg : ∀ s ∈ Icc (q * t) t, ‖g s - 1‖ ≤ k / 2 * q ^ (a.re + 1)) :
    ‖C‖ * (k / 2) ≤ ‖H t - H (q * t)‖ := by
  have hqt : 0 < q * t := mul_pos hq0 ht0
  have hqtt : q * t ≤ t := by nlinarith
  -- `E = H - C P` has derivative `C s^{-(a+1)} (g s - 1)`, small against `s^{-(a+1)}`.
  have hE : ∀ s ∈ Icc (q * t) t, HasDerivWithinAt (fun s => H s - C * P s)
      (C * (s : ℂ) ^ (-(a + 1)) * (g s - 1)) (Icc (q * t) t) s := fun s hs => by
    convert ((hH s hs).sub ((hP s hs).const_mul C)).hasDerivWithinAt using 1
    ring
  have hE' : ∀ s ∈ Ico (q * t) t, ‖C * (s : ℂ) ^ (-(a + 1)) * (g s - 1)‖ ≤
      ‖C‖ * (q * t) ^ (-a.re - 1) * (k / 2 * q ^ (a.re + 1)) := by
    intro s hs
    have he : (-(a + 1)).re = -a.re - 1 := by
      simp only [neg_re, add_re, one_re]
      ring
    simp only [norm_mul, norm_cpow_eq_rpow_re_of_pos (hqt.trans_le hs.1), he]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hqt hs.1 (by linarith)) (norm_nonneg _))
      (hg s (Ico_subset_Icc_self hs)) (norm_nonneg _) (by positivity)
  have hinc := norm_image_sub_le_of_norm_deriv_le_segment' hE hE' t ⟨hqtt, le_rfl⟩
  have hpow : (q * t) ^ (-a.re - 1) * (k / 2 * q ^ (a.re + 1)) * (t - q * t) =
      k / 2 * (1 - q) * t ^ (-a.re) := by
    have hq : q ^ (-a.re - 1) * q ^ (a.re + 1) = 1 := by
      rw [← Real.rpow_add hq0]
      simp
    have ht : t ^ (-a.re - 1) * t = t ^ (-a.re) := by
      rw [Real.rpow_sub_one ht0.ne']
      field_simp
    rw [Real.mul_rpow hq0.le ht0.le]
    linear_combination k / 2 * (1 - q) * (t ^ (-a.re - 1) * t) * hq + k / 2 * (1 - q) * ht
  have hone : 1 ≤ t ^ (-a.re) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith)
  -- `C (P t - P (q t))` is the difference of the increments of `H` and of `E`.
  have key : ‖C‖ * k * t ^ (-a.re) ≤
      ‖H t - H (q * t)‖ + ‖C‖ * (k / 2 * (1 - q) * t ^ (-a.re)) := by
    calc ‖C‖ * k * t ^ (-a.re) = ‖C * (P t - P (q * t))‖ := by rw [norm_mul, hPk]; ring
      _ = ‖(H t - H (q * t)) - ((H t - C * P t) - (H (q * t) - C * P (q * t)))‖ := by
        congr 1; ring
      _ ≤ ‖H t - H (q * t)‖ + ‖(H t - C * P t) - (H (q * t) - C * P (q * t))‖ :=
        norm_sub_le _ _
      _ ≤ ‖H t - H (q * t)‖ + ‖C‖ * (k / 2 * (1 - q) * t ^ (-a.re)) := by
        rw [← hpow, ← mul_assoc, ← mul_assoc]
        gcongr
  nlinarith [mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ ‖C‖ * (k / 2)),
    mul_nonneg (mul_nonneg (norm_nonneg C) hk.le) (mul_nonneg hq0.le (zero_le_one.trans hone))]

/-- If `H' = C s^{-(a+1)} g(s)` on `(0, δ)` with `g(s) → 1` as `s → 0+` and `Re a ≥ 0`, and `H`
has a limit at `0+`, then `C = 0`. Otherwise the increments `H t - H (q t)` would stay of size
about `|C| k t^{-Re a} ≥ |C| k` for a fixed `q ∈ (0, 1)` and some `k > 0`. -/
theorem eq_zero_of_hasDerivAt_cpow_mul {a C L : ℂ} (ha : 0 ≤ a.re) {H g : ℝ → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hH : ∀ s ∈ Ioo 0 δ, HasDerivAt H (C * (s : ℂ) ^ (-(a + 1)) * g s) s)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 1)) (hHL : Tendsto H (𝓝[>] 0) (𝓝 L)) : C = 0 := by
  obtain ⟨P, q, k, hq0, hq1, hk, hP, hPk⟩ := exists_hasDerivAt_cpow_norm_sub a
  obtain ⟨δ', hδ', hgδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 hg)).2 (k / 2 * q ^ (a.re + 1))
      (by positivity))
  have hδ' : 0 < δ' := hδ'
  -- For `t ∈ (0, min (min δ δ') 1)`, `‖C‖ k / 2 ≤ ‖H t - H (q t)‖`.
  have hbound : ∀ t ∈ Ioo 0 (min (min δ δ') 1), ‖C‖ * (k / 2) ≤ ‖H t - H (q * t)‖ := by
    rintro t ⟨ht0, htδ⟩
    simp only [lt_min_iff] at htδ
    have hmem : ∀ s ∈ Icc (q * t) t, 0 < s := fun s hs => (mul_pos hq0 ht0).trans_le hs.1
    exact norm_mul_le_norm_sub_of_hasDerivAt ha hq0 hq1 hk ht0 htδ.2.le
      (fun s hs => hP s (hmem s hs)) (hPk t ht0)
      (fun s hs => hH s ⟨hmem s hs, hs.2.trans_lt htδ.1.1⟩)
      (fun s hs => (hgδ ⟨hmem s hs, hs.2.trans_lt htδ.1.2⟩).le)
  -- But `H t - H (q t) → L - L = 0`.
  have hqlim : Tendsto (fun t : ℝ => q * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero q)).mono_left
        nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => mul_pos hq0 ht)
  have hlim : Tendsto (fun t => ‖H t - H (q * t)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hHL.sub (hHL.comp hqlim)).norm
  have h := ge_of_tendsto hlim
    (eventually_of_mem (Ioo_mem_nhdsGT (lt_min (lt_min hδ hδ') one_pos)) hbound)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg C])

end Complex
