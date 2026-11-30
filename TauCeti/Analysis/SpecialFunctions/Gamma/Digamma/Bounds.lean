/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Digamma.GaussSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Complex.Basic
import TauCeti.Data.Nat.Cast.Basic

/-!
# Lipschitz, order, and shifted difference bounds for digamma

The paired reciprocal series `∑' n, (s - w) / ((w + n) * (s + n))` is summable for all complex
arguments `s, w`, and whenever both `s` and `w` avoid the nonpositive integers `-ℕ` it expresses
`digamma s - digamma w` (cancelling Euler's constant between Gauss's series at `s` and `w`). On
the closed half-plane `{s : ℂ | 1 ≤ s.re}`, comparing termwise against `∑' n, 1 / (n + 1)² = π² / 6`
gives the Lipschitz estimate `‖digamma s - digamma w‖ ≤ ‖s - w‖ * (π² / 6)`
(`Complex.norm_digamma_sub_digamma_le_of_one_le_re`); this constant is optimal because taking
right-hand difference quotients `(digamma (1 + h) - digamma 1) / h` as `h → 0⁺` recovers
`deriv digamma 1 = π² / 6` (`Complex.deriv_digamma_one`). Shifting yields
`Complex.norm_digamma_add_sub_digamma_add_le` and
`Complex.norm_digamma_add_one_sub_digamma_add_le`.

For real arguments, the series shows that the shifted difference `t ↦ ψ(t + b) - ψ(t + a)` is
strictly antitone for `a < b` (`Real.strictAntiOn_digamma_add_sub_digamma_add`) and antitone for
`a ≤ b` (`Real.antitoneOn_digamma_add_sub_digamma_add`), in both cases on `(-a, ∞)`, yielding
uniform two-sided bounds on shifted differences (`Real.digamma_add_sub_digamma_add_le`,
`Real.digamma_add_sub_digamma_add_bounds`,
`Real.antitoneOn_digamma_nat_add_one_sub_digamma_add`,
`Real.digamma_nat_add_one_sub_digamma_add_bounds`).

## References

* [NIST DLMF, equation 5.7.6](https://dlmf.nist.gov/5.7.E6).
* F. Calegari, V. Dimitrov and Y. Tang (CDT), *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), Lemma 5.2.9, p. 676.
-/

public section

open Complex Real Set

namespace Complex

/-- Lipschitz bound for complex digamma on the closed half-plane `{s : ℂ | 1 ≤ s.re}` with
constant `π² / 6`: `‖digamma s - digamma w‖ ≤ ‖s - w‖ * (π² / 6)`. -/
theorem norm_digamma_sub_digamma_le_of_one_le_re {s w : ℂ}
    (hs : 1 ≤ s.re) (hw : 1 ≤ w.re) :
    ‖digamma s - digamma w‖ ≤ ‖s - w‖ * (Real.pi ^ 2 / 6) := by
  have hp2 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa [Nat.cast_add, Nat.cast_one] using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hsum := hp2.mul_left ‖s - w‖
  have hbd (n : ℕ) : ‖(s - w) / ((w + n) * (s + n))‖ ≤ ‖s - w‖ * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hsn : (n : ℝ) + 1 ≤ ‖s + n‖ := by
      have := Complex.re_le_norm (s + n)
      simp only [add_re, natCast_re] at this
      linarith
    have hwn : (n : ℝ) + 1 ≤ ‖w + n‖ := by
      have := Complex.re_le_norm (w + n)
      simp only [add_re, natCast_re] at this
      linarith
    rw [norm_div, norm_mul, mul_one_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (by nlinarith [n.cast_nonneg (α := ℝ)])
  rw [digamma_sub_digamma_eq_tsum (ne_neg_natCast_of_re_pos (by linarith))
    (ne_neg_natCast_of_re_pos (by linarith)), ← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm (summable_sub_div_add_mul_add s w).norm).trans
    ((Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum.summable).tsum_le_tsum
      hbd hsum.summable)

/-- Shifted Lipschitz bound for complex digamma: if `1 ≤ (z + a).re` and `1 ≤ (z + b).re`, then
`‖digamma (z + a) - digamma (z + b)‖ ≤ ‖a - b‖ * (π² / 6)`. -/
theorem norm_digamma_add_sub_digamma_add_le {z a b : ℂ}
    (ha : 1 ≤ (z + a).re) (hb : 1 ≤ (z + b).re) :
    ‖digamma (z + a) - digamma (z + b)‖ ≤ ‖a - b‖ * (Real.pi ^ 2 / 6) := by
  simpa only [add_sub_add_left_eq_sub] using norm_digamma_sub_digamma_le_of_one_le_re ha hb

/-- Uniform shifted digamma difference bound: if `‖b‖ ≤ R` and `R + 1 ≤ z.re`, then
`‖digamma (z + 1) - digamma (z + b)‖ ≤ (1 + R) * (π² / 6)`. -/
theorem norm_digamma_add_one_sub_digamma_add_le {z b : ℂ} {R : ℝ}
    (hb : ‖b‖ ≤ R) (hz : R + 1 ≤ z.re) :
    ‖digamma (z + 1) - digamma (z + b)‖ ≤ (1 + R) * (Real.pi ^ 2 / 6) := by
  have hR : 0 ≤ R := (norm_nonneg b).trans hb
  have hbre : -R ≤ b.re := (neg_le_neg hb).trans (abs_le.mp (abs_re_le_norm b)).1
  have hdig := norm_digamma_add_sub_digamma_add_le (z := z) (a := 1) (b := b)
    (by simp only [add_re, one_re]; linarith) (by simp only [add_re]; linarith)
  have h1b : ‖(1 : ℂ) - b‖ ≤ 1 + R := (norm_sub_le 1 b).trans (by rw [norm_one]; linarith)
  exact hdig.trans (mul_le_mul_of_nonneg_right h1b (by positivity))

end Complex

namespace Real

/-- When `a < b`, the shifted digamma difference `t ↦ ψ(t + b) - ψ(t + a)` is strictly antitone
on `(-a, ∞)`. -/
theorem strictAntiOn_digamma_add_sub_digamma_add {a b : ℝ} (hab : a < b) :
    StrictAntiOn (fun t : ℝ ↦ digamma (t + b) - digamma (t + a)) (Ioi (-a)) := by
  intro t₁ ht₁ t₂ _ ht
  have h0 := mem_Ioi.mp ht₁
  dsimp only
  rw [digamma_sub_digamma_eq_tsum (TauCeti.ne_neg_natCast_of_pos (by linarith))
      (TauCeti.ne_neg_natCast_of_pos (by linarith)),
    digamma_sub_digamma_eq_tsum (TauCeti.ne_neg_natCast_of_pos (by linarith))
      (TauCeti.ne_neg_natCast_of_pos (by linarith))]
  refine (summable_sub_div_add_mul_add (t₂ + b) (t₂ + a)).tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_
    (summable_sub_div_add_mul_add (t₁ + b) (t₁ + a))
  · simp only [add_sub_add_left_eq_sub]
    have _ := n.cast_nonneg (α := ℝ)
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (mul_pos (by linarith) (by linarith))
      (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  · simp only [add_sub_add_left_eq_sub, Nat.cast_zero, add_zero]
    exact div_lt_div_of_pos_left (sub_pos.mpr hab) (mul_pos (by linarith) (by linarith))
      (mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith))

/-- When `a ≤ b`, the shifted digamma difference `t ↦ ψ(t + b) - ψ(t + a)` is antitone on
`(-a, ∞)`. -/
theorem antitoneOn_digamma_add_sub_digamma_add {a b : ℝ} (hab : a ≤ b) :
    AntitoneOn (fun t : ℝ ↦ digamma (t + b) - digamma (t + a)) (Ioi (-a)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · intro _ _ _ _ _; simp
  · exact (strictAntiOn_digamma_add_sub_digamma_add hlt).antitoneOn

/-- Uniform upper bound on shifted digamma differences: for `t₀ ≤ t`, `-t₀ < c`, `c ≤ a`, and
`c ≤ b`, `ψ(t + b) - ψ(t + a) ≤ ψ(t₀ + b) - ψ(t₀ + c)` (generalizing CDT Lemma 5.2.9). -/
theorem digamma_add_sub_digamma_add_le {t₀ t c a b : ℝ}
    (ht : t₀ ≤ t) (hc : -t₀ < c) (hca : c ≤ a) (hcb : c ≤ b) :
    digamma (t + b) - digamma (t + a) ≤ digamma (t₀ + b) - digamma (t₀ + c) :=
  (sub_le_sub_left (monotoneOn_digamma
    (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) (by linarith)) _).trans <|
    antitoneOn_digamma_add_sub_digamma_add hcb
      (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith)) ht

/-- Two-sided uniform estimate on shifted digamma differences: for `t₀ ≤ t` and `-t₀ < c ≤ a ≤ b`,
`0 ≤ ψ(t + b) - ψ(t + a) ≤ ψ(t₀ + b) - ψ(t₀ + c)`. -/
theorem digamma_add_sub_digamma_add_bounds {t₀ t c a b : ℝ}
    (ht : t₀ ≤ t) (hc : -t₀ < c) (hca : c ≤ a) (hab : a ≤ b) :
    0 ≤ digamma (t + b) - digamma (t + a) ∧
      digamma (t + b) - digamma (t + a) ≤ digamma (t₀ + b) - digamma (t₀ + c) :=
  ⟨sub_nonneg.mpr (monotoneOn_digamma (mem_Ioi.mpr (by linarith))
    (mem_Ioi.mpr (by linarith)) (by linarith)),
    digamma_add_sub_digamma_add_le ht hc hca (hca.trans hab)⟩

/-- For `-1 < a ≤ 1`, the sequence `k ↦ ψ(k + 1) - ψ(k + a)` is antitone on `k ≥ 1`. -/
theorem antitoneOn_digamma_nat_add_one_sub_digamma_add {a : ℝ} (ha₀ : -1 < a) (ha₁ : a ≤ 1) :
    AntitoneOn (fun k : ℕ ↦ digamma ((k : ℝ) + 1) - digamma ((k : ℝ) + a)) (Set.Ici 1) :=
  fun k₁ hk₁ k₂ hk₂ hk ↦
    antitoneOn_digamma_add_sub_digamma_add ha₁
      (mem_Ioi.mpr (by linarith [ha₀, (Nat.one_le_cast.mpr hk₁ : (1 : ℝ) ≤ k₁)]))
      (mem_Ioi.mpr (by linarith [ha₀, (Nat.one_le_cast.mpr hk₂ : (1 : ℝ) ≤ k₂)]))
      (Nat.cast_le.mpr hk)

/-- Two-sided estimate on `ψ(k + 1) - ψ(k + a)` for `k ≥ 1` and `-1 < c ≤ a ≤ 1`:
`0 ≤ ψ(k + 1) - ψ(k + a) ≤ ψ(2) - ψ(1 + c)`. -/
theorem digamma_nat_add_one_sub_digamma_add_bounds {k : ℕ} (hk : 1 ≤ k) {c a : ℝ}
    (hc : -1 < c) (hca : c ≤ a) (ha : a ≤ 1) :
    0 ≤ digamma ((k : ℝ) + 1) - digamma ((k : ℝ) + a) ∧
      digamma ((k : ℝ) + 1) - digamma ((k : ℝ) + a) ≤ digamma 2 - digamma (1 + c) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h11 : (1 : ℝ) + 1 = 2 := by norm_num
  simpa only [h11] using
    digamma_add_sub_digamma_add_bounds hk' hc hca ha

end Real
