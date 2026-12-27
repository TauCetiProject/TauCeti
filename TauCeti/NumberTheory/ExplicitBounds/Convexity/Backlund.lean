/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Asymptotics.Sum.Rpow
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Quotient
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation
import TauCeti.NumberTheory.LSeries.RiemannZeta.HalfIntegerApprox

/-!
# Backlund's bounds for the Riemann zeta function off the critical strip

For `|t| ≥ 50`, Backlund bounds `ζ(σ + it)` by `log |t|` on the right of the critical strip and,
through the functional equation, by `(|t|/(2π))^(1/2 - σ) log |t|` on its left:

* `TauCeti.norm_riemannZeta_le_log_sub_of_one_le_re`: `‖ζ(s)‖ ≤ log |Im s| - 0.048` for
  `1 ≤ Re s` and `50 ≤ |Im s|`;
* `TauCeti.norm_riemannZeta_le_log_of_one_le_re`: the weaker `‖ζ(s)‖ ≤ log |Im s|` there, the form
  used as the edge bound on the line `Re s = 1`;
* `TauCeti.norm_riemannZeta_le_rpow_mul_log_of_re_nonpos`:
  `‖ζ(s)‖ ≤ (|Im s|/(2π))^(1/2 - Re s) log |Im s|` for `-1/2 ≤ Re s ≤ 0` and `50 ≤ |Im s|`.

These are the edge bounds between which the convexity bound inside the strip is interpolated;
with it they are the input to Backlund's argument lemma for explicit bounds on the argument `S(T)`
of `ζ`.

The first bound is proved from the approximation of `ζ(s)` by its partial sum up to the
half-integer `a = ⌊|t|/4⌋ + 1/2` (`TauCeti.riemannZeta_eq_partialSum_halfInteger`), rather than
from Backlund's Euler–Maclaurin expansion: the partial sum is at most `1 + log (|t|/4)`, and at
this cutoff the normalized frequency `|t|/(2πa)` lies in `[1/2, 2/3]`, so the cosecant correction
and the remainder are small. The bound on the left of the strip combines the first with the
functional equation and Rademacher's bound for the gamma quotient
(`TauCeti.norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le`).

## References

* R. Backlund, *Über die Nullstellen der Riemannschen Zetafunktion*, Acta Math. 41 (1918),
  345–375, equations (53)–(54) and (76).
* T. S. Trudgian, *An improved upper bound for the argument of the Riemann zeta-function on the
  critical line II*, J. Number Theory 134 (2014), 280–292, which quotes (53) as
  `|ζ(1 + it)| ≤ log t`.
-/

public section

open Complex

namespace TauCeti

/-- For `1/2 ≤ |ϑ| ≤ 2/3`, `|sin (πϑ)| ≥ 2/3`: by Jordan's inequality,
`|sin (πϑ)| = sin (π(1 - |ϑ|)) ≥ 2(1 - |ϑ|)`. -/
private theorem two_div_three_le_sin_pi_mul_abs {ϑ : ℝ} (hϑ₁ : 1 / 2 ≤ |ϑ|) (hϑ₂ : |ϑ| ≤ 2 / 3) :
    2 / 3 ≤ Real.sin (Real.pi * |ϑ|) := by
  rw [← Real.sin_pi_sub, ← mul_one_sub]
  have hJ := Real.mul_le_sin (x := Real.pi * (1 - |ϑ|))
    (mul_nonneg Real.pi_pos.le (by linarith)) (by nlinarith [Real.pi_pos])
  have : 2 / Real.pi * (Real.pi * (1 - |ϑ|)) = 2 * (1 - |ϑ|) := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- The remainder constant of the half-integer approximation is at most `9σ/8 + 11/10` when the
normalized frequency `ϑ` satisfies `1/2 ≤ |ϑ| ≤ 2/3`. -/
private theorem dirichletCutoffErrorConstant_le {σ ϑ : ℝ} (hσ : 0 ≤ σ) (hϑ₁ : 1 / 2 ≤ |ϑ|)
    (hϑ₂ : |ϑ| ≤ 2 / 3) :
    dirichletCutoffErrorConstant σ ϑ ≤ 9 / 8 * σ + 11 / 10 := by
  have hϑ0 : ϑ ≠ 0 := fun h ↦ by norm_num [h] at hϑ₁
  rw [dirichletCutoffErrorConstant_def, ite_eq_right hϑ0]
  have hsin := two_div_three_le_sin_pi_mul_abs hϑ₁ hϑ₂
  have hsq : Real.sin (Real.pi * ϑ) ^ 2 = Real.sin (Real.pi * |ϑ|) ^ 2 := by
    rcases abs_cases ϑ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    rw [mul_neg, Real.sin_neg, neg_sq]
  have hsin_sq : 4 / 9 ≤ Real.sin (Real.pi * ϑ) ^ 2 := by
    rw [hsq]; nlinarith
  have hfirst : 1 / Real.sin (Real.pi * ϑ) ^ 2 - 1 / (Real.pi * ϑ) ^ 2 ≤ 9 / 4 := by
    have h1 : 1 / Real.sin (Real.pi * ϑ) ^ 2 ≤ 9 / 4 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 0 ≤ 1 / (Real.pi * ϑ) ^ 2 := by positivity
    linarith
  -- the cubic term: `1/(1 - |ϑ|)^3 ≤ 27` and `Re ζ(3) ≤ 2`
  have hcube : 1 / (1 - |ϑ|) ^ 3 ≤ 27 := by
    rw [div_le_iff₀ (by have : 0 < 1 - |ϑ| := by linarith
                        positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) (by linarith : 1 / 3 ≤ 1 - |ϑ|) 3]
  have hz3 : (riemannZeta 3).re ≤ 2 := riemannZeta_re_le_two (by norm_num)
  have hpi : 9.8 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  have hsecond : |ϑ| / (2 * Real.pi ^ 2) * (1 / (1 - |ϑ|) ^ 3 + (2 * (riemannZeta 3).re - 1)) ≤
      11 / 10 := by
    calc |ϑ| / (2 * Real.pi ^ 2) * (1 / (1 - |ϑ|) ^ 3 + (2 * (riemannZeta 3).re - 1))
        ≤ (2 / 3) / (2 * Real.pi ^ 2) * 30 := by
          gcongr
          · have h3 : 0 < 1 - |ϑ| := by linarith
            have hζ3 := riemannZeta_re_pos_of_two_le_re (s := 3) (by norm_num)
            have h1 : 1 ≤ 1 / (1 - |ϑ|) ^ 3 := by
              rw [le_div_iff₀ (by positivity), one_mul]
              exact pow_le_one₀ h3.le (by linarith [abs_nonneg ϑ])
            linarith
          · linarith
      _ ≤ 11 / 10 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  nlinarith

/-- Inequalities satisfied by the half-integer cutoff `a = ⌊T/4⌋ + 1/2` when `T ≥ 50`. -/
private theorem halfInteger_cutoff_bounds {T : ℝ} (hT : 50 ≤ T) :
    T / 4 - 1 / 2 < (⌊T / 4⌋₊ : ℝ) + 1 / 2 ∧ (⌊T / 4⌋₊ : ℝ) + 1 / 2 ≤ T / 4 + 1 / 2 := by
  have h1 := Nat.lt_floor_add_one (T / 4)
  have h2 := Nat.floor_le (by linarith : 0 ≤ T / 4)
  constructor <;> linarith

/-- For `T ≥ 50` and `T/4 - 1/2 < a ≤ T/4 + 1/2`, the normalized frequency `T/(2πa)` lies in
`[1/2, 2/3]`. -/
private theorem div_two_pi_mul_mem_Icc {T a : ℝ} (hT : 50 ≤ T) (ha₁ : T / 4 - 1 / 2 < a)
    (ha₂ : a ≤ T / 4 + 1 / 2) :
    1 / 2 ≤ T / (2 * Real.pi * a) ∧ T / (2 * Real.pi * a) ≤ 2 / 3 := by
  have hpi₁ := Real.pi_gt_d2
  have hpi₂ := Real.pi_lt_d2
  have ha0 : 0 < a := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- For `1 ≤ Re s`, `12 ≤ a` and `1/2 ≤ |ϑ| ≤ 2/3`, the cosecant correction
`(i/2)(1/sin(πϑ) - 1/(πϑ)) a^(-s)` of the half-integer approximation has norm at most `1/11`. -/
private theorem norm_halfInteger_correction_le {s : ℂ} {a ϑ : ℝ} (hσ : 1 ≤ s.re) (ha : 12 ≤ a)
    (hϑ₁ : 1 / 2 ≤ |ϑ|) (hϑ₂ : |ϑ| ≤ 2 / 3) :
    ‖I / 2 * ((1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ) : ℝ) : ℂ) * (a : ℂ) ^ (-s)‖ ≤
      1 / 11 := by
  have ha0 : 0 < a := by linarith
  have hsin : 2 / 3 ≤ |Real.sin (Real.pi * ϑ)| := by
    have h := two_div_three_le_sin_pi_mul_abs hϑ₁ hϑ₂
    rcases abs_cases ϑ with ⟨hϑa, -⟩ | ⟨hϑa, -⟩ <;> rw [hϑa] at h
    · exact h.trans (le_abs_self _)
    · rw [mul_neg, Real.sin_neg] at h; exact h.trans (neg_le_abs _)
  have hcsc : |1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ)| ≤ 3 / 2 + 2 / Real.pi := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_one, div_le_iff₀ (by linarith)]; linarith
    · rw [abs_div, abs_one, abs_mul, abs_of_pos Real.pi_pos, div_le_div_iff₀ (by
        have : 0 < |ϑ| := by linarith
        positivity) Real.pi_pos]
      nlinarith [Real.pi_pos]
  have hpow : a ^ (-s.re) ≤ a ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [Real.rpow_neg_one] at hpow
  simp only [norm_mul, norm_div, norm_I, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
    norm_cpow_eq_rpow_re_of_pos ha0, neg_re]
  calc 1 / 2 * |1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ)| * a ^ (-s.re)
      ≤ 1 / 2 * (3 / 2 + 2 / Real.pi) * a⁻¹ := by gcongr
    _ ≤ 1 / 11 := by
        have h2pi : 2 / Real.pi ≤ 2 / 3 := by gcongr; linarith [Real.pi_gt_three]
        rw [← div_eq_mul_inv, div_le_div_iff₀ ha0 (by norm_num)]
        nlinarith

/-- For `1 ≤ σ`, `12 ≤ a` and `1/2 ≤ |ϑ| ≤ 2/3`, the remainder bound of the half-integer
approximation is at most `(9/8 + 11/10)/144`. -/
private theorem dirichletCutoffErrorConstant_div_rpow_le {σ a ϑ : ℝ} (hσ : 1 ≤ σ) (ha : 12 ≤ a)
    (hϑ₁ : 1 / 2 ≤ |ϑ|) (hϑ₂ : |ϑ| ≤ 2 / 3) :
    dirichletCutoffErrorConstant σ ϑ / a ^ (σ + 1) ≤ (9 / 8 + 11 / 10) / 144 := by
  have ha0 : 0 < a := by linarith
  have hC := dirichletCutoffErrorConstant_le (σ := σ) (by linarith) hϑ₁ hϑ₂
  -- `σ ≤ e^(σ - 1) ≤ a^(σ - 1)`, so the factor `σ` is absorbed by `a^(σ + 1) = a^(σ - 1) a²`
  have hexp : σ ≤ a ^ (σ - 1) := by
    calc σ ≤ Real.exp (σ - 1) := by linarith [Real.add_one_le_exp (σ - 1)]
      _ = Real.exp 1 ^ (σ - 1) := by rw [← Real.exp_one_rpow]
      _ ≤ a ^ (σ - 1) :=
          Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) (by linarith)
  have hsplit : a ^ (σ + 1) = a ^ (σ - 1) * a ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add ha0]; ring_nf
  rw [hsplit, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h144 : 144 ≤ a ^ 2 := by nlinarith
  calc dirichletCutoffErrorConstant σ ϑ * 144 ≤ (9 / 8 + 11 / 10) * a ^ (σ - 1) * 144 := by
        gcongr; linarith
    _ ≤ (9 / 8 + 11 / 10) * (a ^ (σ - 1) * a ^ 2) := by
        rw [mul_assoc]; gcongr

/-- For `1 ≤ Re s`, `1 ≤ a` and `Im s ≠ 0`, the pole term `a^(1 - s)/(s - 1)` of the half-integer
approximation has norm at most `1/|Im s|`. -/
private theorem norm_cpow_one_sub_div_sub_one_le {s : ℂ} {a : ℝ} (hσ : 1 ≤ s.re) (ha : 1 ≤ a)
    (ht : 0 < |s.im|) : ‖(a : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 / |s.im| := by
  rw [norm_div, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  have hT : |s.im| ≤ ‖s - 1‖ := by
    simpa using abs_im_le_norm (s - 1)
  have hpow : a ^ (1 - s).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha (by simp; linarith)
  calc a ^ (1 - s).re / ‖s - 1‖ ≤ 1 / ‖s - 1‖ := by gcongr
    _ ≤ 1 / |s.im| := by gcongr

/-- **Backlund's bound on the right of the critical strip**: for `1 ≤ Re s` and `50 ≤ |Im s|`,
`‖ζ(s)‖ ≤ log |Im s| - 0.048`. -/
theorem norm_riemannZeta_le_log_sub_of_one_le_re {s : ℂ} (hσ : 1 ≤ s.re) (ht : 50 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ Real.log |s.im| - 0.048 := by
  set T := |s.im|
  obtain ⟨ha₁, ha₂⟩ := halfInteger_cutoff_bounds ht
  set N := ⌊T / 4⌋₊
  set a : ℝ := (N : ℝ) + 1 / 2 with ha_def
  have ha12 : 12 ≤ a := by linarith
  have hcut : |s.im| / (2 * Real.pi) < (N : ℝ) + 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  obtain ⟨E, hE, hEle⟩ := riemannZeta_eq_partialSum_halfInteger (by linarith)
    (ne_one_of_one_le_abs_im (by linarith)) N hcut
  rw [← ha_def] at hE hEle
  -- the normalized frequency `ϑ = Im s/(2πa)` satisfies `1/2 ≤ |ϑ| ≤ 2/3`
  set ϑ := s.im / (2 * Real.pi * a) with hϑ_def
  have hϑ : |ϑ| = T / (2 * Real.pi * a) := by
    rw [hϑ_def, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * a)]
  obtain ⟨hϑ₁, hϑ₂⟩ := div_two_pi_mul_mem_Icc ht ha₁ ha₂
  rw [← hϑ] at hϑ₁ hϑ₂
  -- the partial sum is at most `1 + log N ≤ 1 + log (T/4)`
  have hsum : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 1 + Real.log (T / 4) := by
    refine (norm_sum_Icc_cpow_neg_le_mul_one_add_log zero_le_one fun n hn _ ↦
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)).trans ?_
    rw [one_mul]
    gcongr
    · exact_mod_cast Nat.floor_pos.mpr (by linarith)
    · exact Nat.floor_le (by linarith)
  have hpole := norm_cpow_one_sub_div_sub_one_le hσ (by linarith : 1 ≤ a) (by linarith : 0 < T)
  have hcorr := norm_halfInteger_correction_le hσ ha12 hϑ₁ hϑ₂
  have hrem := hEle.trans (dirichletCutoffErrorConstant_div_rpow_le hσ ha12 hϑ₁ hϑ₂)
  -- assemble: `1 - log 4 + 1/50 + 1/11 + 2.225/144 ≤ -0.048`
  rw [hE]
  have hlog : Real.log (T / 4) = Real.log T - 2 * Real.log 2 := by
    rw [Real.log_div (by linarith) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have hlog2 := Real.log_two_gt_d9
  have hT1 : 1 / T ≤ 1 / 50 := by gcongr
  calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) -
        I / 2 * ((1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ) : ℝ) : ℂ) * (a : ℂ) ^ (-s) + E‖
      ≤ ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ + ‖(a : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖I / 2 * ((1 / Real.sin (Real.pi * ϑ) - 1 / (Real.pi * ϑ) : ℝ) : ℂ) * (a : ℂ) ^ (-s)‖ +
          ‖E‖ := by
        refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
          (add_le_add_left (norm_add_le _ _) _)) _) |>.trans_eq ?_
        ring
    _ ≤ 1 + Real.log (T / 4) + 1 / T + 1 / 11 + (9 / 8 + 11 / 10) / 144 := by
        gcongr
    _ ≤ Real.log T - 0.048 := by
        rw [hlog]; linarith

/-- **Backlund's bound on the line one**: for `1 ≤ Re s` and `50 ≤ |Im s|`,
`‖ζ(s)‖ ≤ log |Im s|`. -/
theorem norm_riemannZeta_le_log_of_one_le_re {s : ℂ} (hσ : 1 ≤ s.re) (ht : 50 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ Real.log |s.im| :=
  (norm_riemannZeta_le_log_sub_of_one_le_re hσ ht).trans (by norm_num)

/-- For `-1/2 ≤ Re s ≤ 0` and `T = |Im s| > 0`, the gamma-quotient factor
`(‖1 + s‖/(2π))^(1/2 - Re s)` exceeds `(T/(2π))^(1/2 - Re s)` by a factor of at most
`1 + 1/T²`. -/
private theorem rpow_norm_one_add_div_two_pi_le {s : ℂ} (hσ₀ : -1 / 2 ≤ s.re) (hσ₁ : s.re ≤ 0)
    (hT : 0 < |s.im|) :
    (‖1 + s‖ / (2 * Real.pi)) ^ (1 / 2 - s.re) ≤
      (|s.im| / (2 * Real.pi)) ^ (1 / 2 - s.re) * (1 + 1 / |s.im| ^ 2) := by
  set T := |s.im| with hT_def
  have hratio : 1 ≤ ‖1 + s‖ / T := by
    rw [le_div_iff₀ hT, one_mul]
    simpa [T] using abs_im_le_norm (1 + s)
  have hnormsq : ‖1 + s‖ ^ 2 ≤ 1 + T ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add]
    have : s.im * s.im = T ^ 2 := by rw [hT_def, sq_abs, sq]
    nlinarith
  -- `‖1 + s‖/T ≥ 1` and the exponent `1/2 - Re s` is at most `2`
  have hfactor : (‖1 + s‖ / T) ^ (1 / 2 - s.re) ≤ 1 + 1 / T ^ 2 := by
    calc (‖1 + s‖ / T) ^ (1 / 2 - s.re) ≤ (‖1 + s‖ / T) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hratio (by linarith)
      _ = ‖1 + s‖ ^ 2 / T ^ 2 := by rw [Real.rpow_two, div_pow]
      _ ≤ (1 + T ^ 2) / T ^ 2 := by gcongr
      _ = 1 + 1 / T ^ 2 := by field_simp; ring
  have hsplit : ‖1 + s‖ / (2 * Real.pi) = T / (2 * Real.pi) * (‖1 + s‖ / T) := by
    field_simp
  rw [hsplit, Real.mul_rpow (by positivity) (by positivity)]
  gcongr

/-- For `T ≥ 50`, `(log T - 0.048)(1 + 1/T²) ≤ log T`, since `log T/T² ≤ 1/T ≤ 0.048`. -/
private theorem log_sub_mul_one_add_one_div_sq_le {T : ℝ} (hT : 50 ≤ T) :
    (Real.log T - 0.048) * (1 + 1 / T ^ 2) ≤ Real.log T := by
  have hT0 : 0 < T := by linarith
  have hlogT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have hdiv : Real.log T / T ^ 2 ≤ 0.048 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h0 : 0 ≤ 0.048 / T ^ 2 := by positivity
  calc (Real.log T - 0.048) * (1 + 1 / T ^ 2)
      = Real.log T - 0.048 + Real.log T / T ^ 2 - 0.048 / T ^ 2 := by ring
    _ ≤ Real.log T := by linarith

/-- **Backlund's bound on the left of the critical strip**: for `-1/2 ≤ Re s ≤ 0` and
`50 ≤ |Im s|`, `‖ζ(s)‖ ≤ (|Im s|/(2π))^(1/2 - Re s) log |Im s|`. -/
theorem norm_riemannZeta_le_rpow_mul_log_of_re_nonpos {s : ℂ} (hσ₀ : -1 / 2 ≤ s.re)
    (hσ₁ : s.re ≤ 0) (ht : 50 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ (|s.im| / (2 * Real.pi)) ^ (1 / 2 - s.re) * Real.log |s.im| := by
  set T := |s.im|
  have hT0 : 0 < T := by linarith
  have hs₀ : s ≠ 0 := fun h ↦ by simp [T, h] at ht; linarith
  have hre : (1 - s).re = 1 - s.re := by simp
  have hΓ₀ : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hre]; linarith)
  -- `ζ(1 - s)` lies on the right of the strip, at the same height
  have him : |(1 - s).im| = T := by simp [T]
  have hζ : ‖riemannZeta (1 - s)‖ ≤ Real.log T - 0.048 := by
    simpa only [him] using
      norm_riemannZeta_le_log_sub_of_one_le_re (s := 1 - s) (by rw [hre]; linarith) (him ▸ ht)
  -- Rademacher's bound for the gamma quotient of the functional equation
  have hΓ := norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le (s := s) (a := 0) le_rfl zero_le_one
    hσ₀ (by linarith)
  simp only [ofReal_zero, add_zero] at hΓ
  have hlog : 0 ≤ Real.log T - 0.048 := by
    have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    linarith [Real.log_two_gt_d9]
  rw [riemannZeta_eq_riemannZeta_one_sub_mul_Gammaℝ_div hs₀ hΓ₀, norm_mul]
  calc ‖riemannZeta (1 - s)‖ * ‖Gammaℝ (1 - s) / Gammaℝ s‖
      ≤ (Real.log T - 0.048) * ((T / (2 * Real.pi)) ^ (1 / 2 - s.re) * (1 + 1 / T ^ 2)) :=
        mul_le_mul hζ (hΓ.trans (rpow_norm_one_add_div_two_pi_le hσ₀ hσ₁ hT0)) (norm_nonneg _)
          hlog
    _ = (T / (2 * Real.pi)) ^ (1 / 2 - s.re) * ((Real.log T - 0.048) * (1 + 1 / T ^ 2)) := by
        ring
    _ ≤ (T / (2 * Real.pi)) ^ (1 / 2 - s.re) * Real.log T := by
        gcongr; exact log_sub_mul_one_add_one_div_sq_le ht

end TauCeti
