/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Resonance.Factor
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Matching trigonometric resonance data at a point

Near a resonance the Hermite–Biehler functions `E` and `E~` of a Dirac system are close, at a real
point, to the trigonometric forms `α γ(Im θ) sin θ / √w` and `α γ(Im θ) cos (θ - Φ) / √w~`, where
`γ` is `TauCeti.resonanceFactor`, `|α| = 1` and `cos Φ = √(w w~)`. This file shows that, after a
change of `θ` and `α` proportional to the error, the two values have exactly this form, with the
same `w`, `w~` and `Φ`. The only property of `E` and `E~` that is used is the determinant identity
`E conj E~ - E~ conj E = 2i` at the point; it fixes the modulus of the common factor as
`γ(Im θ')`, for the new height `Im θ'`.

The proof is explicit. For `c ≠ 0` the pair `(c sin θ, c cos (θ - Φ))` determines `c e^{iθ}` and
`c e^{-iθ}` linearly, because `cos Φ ≠ 0`. A small change of these two nonzero numbers multiplies
them by `e^δ` and `e^η` with small `δ`, `η`, and hence changes `θ` by `(δ - η) / 2i` and multiplies
`c` by `e^{(δ + η) / 2}`.

## Main results

* `TauCeti.exists_eq_resonanceFactor_mul_sin_and_cos_of_norm_sub_le`: matching for two complex
  numbers, with explicit constants.
* `TauCeti.exists_forall_eq_resonanceFactor_mul_sin_and_cos`: matching for the values of two
  functions at a real point `s`, in terms of the zeros `x - iy` and `x~ - iy` of the two forms and
  a time `t`, with constants that depend only on `w`, `w~` and an upper bound for `t y`.

## References

* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793, Lemma 8.
* L. Mauth, *On pointwise convergence of the non-linear Fourier transform*, arXiv:2210.12286,
  Lemma 45.
-/

public section

open Complex
open scoped ComplexConjugate

namespace TauCeti

/-- A number close to `z₀ ≠ 0` is `z₀ e^δ` for a small `δ`. -/
private theorem exists_eq_mul_exp_of_norm_sub_le {z z₀ : ℂ} {r m : ℝ} (hm : 0 < m)
    (hz₀ : 2 * m ≤ ‖z₀‖) (h : ‖z - z₀‖ ≤ r) (hr : r ≤ m) :
    ∃ δ : ℂ, z = z₀ * exp δ ∧ ‖δ‖ ≤ 3 / 4 * (r / m) := by
  have hpos : 0 < ‖z₀‖ := by linarith
  have hne : z₀ ≠ 0 := norm_pos_iff.1 hpos
  have hx : ‖(z - z₀) / z₀‖ ≤ r / (2 * m) := by
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans h) h (by positivity) hz₀
  have hx2 : ‖(z - z₀) / z₀‖ ≤ 1 / 2 := hx.trans <| by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h1 : 1 + (z - z₀) / z₀ ≠ 0 := fun h0 ↦ by
    rw [← neg_eq_of_add_eq_zero_right h0, norm_neg, norm_one] at hx2
    norm_num at hx2
  refine ⟨log (1 + (z - z₀) / z₀), ?_, (norm_log_one_add_half_le_self hx2).trans ?_⟩
  · rw [exp_log h1]
    field_simp
    ring
  · calc 3 / 2 * ‖(z - z₀) / z₀‖ ≤ 3 / 2 * (r / (2 * m)) := by gcongr
      _ = 3 / 4 * (r / m) := by ring

/-- For `cos Φ ≠ 0`, the two numbers `c e^{iθ}` and `c e^{-iθ}` in terms of `u = c sin θ` and
`v = c cos (θ - Φ)`. -/
private theorem div_cos_add_and_sub_eq_mul_exp {Φ : ℝ} (hΦ : Real.cos Φ ≠ 0) (c θ : ℂ) :
    (c * cos (θ - Φ) - c * sin θ * Real.sin Φ) / Real.cos Φ + c * sin θ * I = c * exp (θ * I) ∧
    (c * cos (θ - Φ) - c * sin θ * Real.sin Φ) / Real.cos Φ - c * sin θ * I =
      c * exp (-(θ * I)) := by
  have h : (c * cos (θ - Φ) - c * sin θ * Real.sin Φ) / Real.cos Φ = c * cos θ := by
    rw [div_eq_iff (by exact_mod_cast hΦ), cos_sub, ofReal_sin, ofReal_cos]
    ring
  rw [h, ← neg_mul, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
  constructor <;> ring

/-- The two numbers of `div_cos_add_and_sub_eq_mul_exp` depend on `(u, v)` with a Lipschitz
bound. -/
private theorem norm_div_cos_add_and_sub_sub_le {Φ r r' ε : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hΦ : Real.cos Φ = r * r') {u v u₀ v₀ : ℂ} (hu : ‖u - u₀‖ ≤ r * ε) (hv : ‖v - v₀‖ ≤ r' * ε) :
    ‖((v - u * Real.sin Φ) / Real.cos Φ + u * I) -
        ((v₀ - u₀ * Real.sin Φ) / Real.cos Φ + u₀ * I)‖ ≤ (r⁻¹ + r'⁻¹ + r) * ε ∧
      ‖((v - u * Real.sin Φ) / Real.cos Φ - u * I) -
        ((v₀ - u₀ * Real.sin Φ) / Real.cos Φ - u₀ * I)‖ ≤ (r⁻¹ + r'⁻¹ + r) * ε := by
  have hcos : 0 < Real.cos Φ := hΦ ▸ mul_pos hr hr'
  have h1 : ‖(v - v₀) - (u - u₀) * Real.sin Φ‖ ≤ r' * ε + r * ε := by
    refine (norm_sub_le _ _).trans (add_le_add hv ?_)
    rw [norm_mul, norm_real]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one Φ)).trans hu
  have hp : ‖((v - v₀) - (u - u₀) * Real.sin Φ) / Real.cos Φ‖ ≤ (r⁻¹ + r'⁻¹) * ε := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hcos.le, div_le_iff₀ hcos, hΦ]
    refine h1.trans_eq ?_
    field_simp
  have hsum : ‖((v - v₀) - (u - u₀) * Real.sin Φ) / Real.cos Φ‖ + ‖(u - u₀) * I‖ ≤
      (r⁻¹ + r'⁻¹ + r) * ε := by
    rw [norm_mul, norm_I, mul_one, add_mul _ r]
    exact add_le_add hp hu
  constructor
  · refine le_trans (le_of_eq_of_le ?_ (norm_add_le _ _)) hsum
    congr 1
    ring
  · refine le_trans (le_of_eq_of_le ?_ (norm_sub_le _ _)) hsum
    congr 1
    ring

/-- The determinant identity in terms of the two numbers of `div_cos_add_and_sub_eq_mul_exp`. -/
private theorem norm_sq_sub_norm_sq_eq_four {Φ : ℝ} (hΦ : Real.cos Φ ≠ 0) {u v : ℂ}
    (h : u * conj v - v * conj u = 2 * I * Real.cos Φ) :
    ‖(v - u * Real.sin Φ) / Real.cos Φ - u * I‖ ^ 2 -
      ‖(v - u * Real.sin Φ) / Real.cos Φ + u * I‖ ^ 2 = 4 := by
  have hΦ' : (Real.cos Φ : ℂ) ≠ 0 := by exact_mod_cast hΦ
  set p : ℂ := (v - u * Real.sin Φ) / Real.cos Φ with hp
  have hv : v = p * Real.cos Φ + u * Real.sin Φ := by
    rw [hp]
    field_simp
    ring
  have h' : u * conj p - p * conj u = 2 * I := by
    refine mul_right_cancel₀ hΦ' ?_
    rw [← h, hv]
    simp only [map_add, map_mul, conj_ofReal]
    ring
  have hC : ((‖p - u * I‖ ^ 2 - ‖p + u * I‖ ^ 2 : ℝ) : ℂ) = 4 := by
    push_cast
    rw [← mul_conj', ← mul_conj']
    simp only [map_add, map_sub, map_mul, conj_I]
    linear_combination (-2 * I) * h' - 4 * I_sq
  exact_mod_cast hC

/-- If `(g e^y)² - (g e^{-y})² = 4` with `g ≥ 0`, then `y > 0` and `g = γ(y)`. -/
private theorem pos_and_resonanceFactor_eq {g y : ℝ} (hg : 0 ≤ g)
    (h : (g * Real.exp y) ^ 2 - (g * Real.exp (-y)) ^ 2 = 4) :
    0 < y ∧ resonanceFactor y = g := by
  have hs : g ^ 2 * Real.sinh (2 * y) = 2 := by
    rw [Real.sinh_eq, show 2 * y = y + y by ring, neg_add, Real.exp_add, Real.exp_add]
    linear_combination h / 2
  have hpos : 0 < Real.sinh (2 * y) := by
    by_contra hn
    nlinarith [mul_nonneg (sq_nonneg g) (neg_nonneg.2 (not_lt.1 hn))]
  have hy : 0 < y := by linarith [Real.sinh_pos_iff.1 hpos]
  refine ⟨hy, (sq_eq_sq₀ (resonanceFactor_nonneg y) hg).1 ?_⟩
  rw [resonanceFactor_sq hy.le, div_eq_iff hpos.ne', hs]

/-- For `|α| = 1` and `Im θ > 0`, both numbers `α γ(Im θ) e^{±iθ}` have modulus at least
`2 e^{-2 Im θ}`. -/
private theorem two_mul_exp_le_norm {α θ : ℂ} (hα : ‖α‖ = 1) (hθ : 0 < θ.im) :
    2 * Real.exp (-2 * θ.im) ≤ ‖α * resonanceFactor θ.im * exp (θ * I)‖ ∧
      2 * Real.exp (-2 * θ.im) ≤ ‖α * resonanceFactor θ.im * exp (-(θ * I))‖ := by
  have hA : 2 * Real.exp (-2 * θ.im) ≤ ‖α * resonanceFactor θ.im * exp (θ * I)‖ := by
    rw [norm_mul, norm_mul, hα, norm_real, Real.norm_of_nonneg (resonanceFactor_nonneg _), one_mul,
      norm_exp, show -2 * θ.im = -θ.im + (θ * I).re by simp; ring, Real.exp_add, ← mul_assoc]
    gcongr
    exact two_mul_exp_neg_le_resonanceFactor hθ
  refine ⟨hA, hA.trans ?_⟩
  rw [norm_mul, norm_mul (α * _), norm_exp, norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  rw [neg_re, mul_I_re, neg_neg]
  linarith

/-- The change of the parameters is controlled by the two exponents. -/
private theorem norm_add_norm_mul_exp_sub_le {α : ℂ} (hα : ‖α‖ = 1) (δ η : ℂ) :
    ‖(η - δ) / 2 * I‖ + ‖α * exp (((δ + η) / 2).im * I) - α‖ ≤ ‖δ‖ + ‖η‖ := by
  have h1 : ‖(η - δ) / 2 * I‖ ≤ (‖δ‖ + ‖η‖) / 2 := by
    rw [norm_mul, norm_I, mul_one, norm_div, norm_ofNat, add_comm ‖δ‖]
    gcongr
    exact norm_sub_le _ _
  have h2 : ‖α * exp (((δ + η) / 2).im * I) - α‖ ≤ (‖δ‖ + ‖η‖) / 2 := by
    rw [← mul_sub_one, norm_mul, hα, one_mul, mul_comm]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ((abs_im_le_norm _).trans ?_)
    rw [norm_div, norm_ofNat]
    gcongr
    exact norm_add_le _ _
  linarith

/-- The new parameters. If the pair `(u, v)` has the numbers `α γ(Im θ) e^{iθ} e^δ` and
`α γ(Im θ) e^{-iθ} e^η` and satisfies the determinant identity, then `(u, v)` is a trigonometric
form with angle `θ + (δ - η) / 2i`. -/
private theorem exists_form_of_eq_mul_exp {Φ : ℝ} (hΦ : Real.cos Φ ≠ 0) {u v α θ δ η : ℂ}
    (hα : ‖α‖ = 1) (hθ : 0 < θ.im) (h : u * conj v - v * conj u = 2 * I * Real.cos Φ)
    (hδ : (v - u * Real.sin Φ) / Real.cos Φ + u * I =
      α * resonanceFactor θ.im * exp (θ * I) * exp δ)
    (hη : (v - u * Real.sin Φ) / Real.cos Φ - u * I =
      α * resonanceFactor θ.im * exp (-(θ * I)) * exp η) :
    ∃ θ' α' : ℂ, 0 < θ'.im ∧ ‖α'‖ = 1 ∧ u = α' * resonanceFactor θ'.im * sin θ' ∧
      v = α' * resonanceFactor θ'.im * cos (θ' - Φ) ∧
      ‖θ' - θ‖ + ‖α' - α‖ ≤ ‖δ‖ + ‖η‖ := by
  have hΦ' : (Real.cos Φ : ℂ) ≠ 0 := by exact_mod_cast hΦ
  set γ := resonanceFactor θ.im
  have hγ : 0 < γ := resonanceFactor_pos hθ
  set s : ℂ := (δ + η) / 2 with hs
  set d : ℂ := (η - δ) / 2 * I with hd
  set c : ℂ := α * γ * exp s with hc
  have hA : (v - u * Real.sin Φ) / Real.cos Φ + u * I = c * exp ((θ + d) * I) := by
    rw [hδ, hc, mul_assoc _ (exp _), mul_assoc _ (exp _), ← exp_add, ← exp_add]
    congr 2
    rw [hs, hd]
    linear_combination (-(η - δ) / 2) * I_sq
  have hB : (v - u * Real.sin Φ) / Real.cos Φ - u * I = c * exp (-((θ + d) * I)) := by
    rw [hη, hc, mul_assoc _ (exp _), mul_assoc _ (exp _), ← exp_add, ← exp_add]
    congr 2
    rw [hs, hd]
    linear_combination ((η - δ) / 2) * I_sq
  have hcn : ‖c‖ = γ * Real.exp s.re := by
    rw [hc, norm_mul, norm_mul, hα, one_mul, norm_real, Real.norm_of_nonneg hγ.le, norm_exp]
  -- The determinant identity gives the height and the modulus of the common factor.
  obtain ⟨hy, hfac⟩ := pos_and_resonanceFactor_eq (g := ‖c‖) (y := (θ + d).im) (norm_nonneg c) (by
    have h4 := norm_sq_sub_norm_sq_eq_four hΦ h
    rw [hA, hB, norm_mul c, norm_mul c, norm_exp, norm_exp] at h4
    simpa [add_comm] using h4)
  have hform : α * exp (s.im * I) * resonanceFactor (θ + d).im = c := by
    rw [hfac, hcn, hc]
    nth_rw 3 [← re_add_im s]
    rw [exp_add]
    push_cast
    ring
  obtain ⟨hA', hB'⟩ := div_cos_add_and_sub_eq_mul_exp hΦ c (θ + d)
  have hu : u = c * sin (θ + d) := by
    refine mul_right_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) ?_
    linear_combination hA - hB - hA' + hB'
  refine ⟨θ + d, α * exp (s.im * I), hy, ?_, by rw [hform, hu], ?_, ?_⟩
  · rw [norm_mul, hα, one_mul, norm_exp_ofReal_mul_I]
  · rw [hform]
    have h2 := hA.trans hA'.symm
    rw [← hu, add_left_inj, div_left_inj₀ hΦ', sub_left_inj] at h2
    exact h2
  · rw [add_sub_cancel_left]
    exact norm_add_norm_mul_exp_sub_le hα δ η

/-- **Matching at a point.** Let `w, w' > 0` and `cos Φ = √(w w')`, let `|α| = 1` and `Im θ > 0`,
and let `e`, `e'` be complex numbers with `e conj e' - e' conj e = 2i`, within `ε` of
`α γ(Im θ) sin θ / √w` and `α γ(Im θ) cos (θ - Φ) / √w'`. If
`(1 / √w + 1 / √w' + √w) ε ≤ e^{-2 Im θ}`, then `e` and `e'` are exactly of this form for some
parameters `θ'`, `α'` with `Im θ' > 0`, `|α'| = 1` and
`|θ' - θ| + |α' - α| ≤ (3 / 2) (1 / √w + 1 / √w' + √w) e^{2 Im θ} ε`. The factor `γ(Im θ')` is the
one at the new height. -/
theorem exists_eq_resonanceFactor_mul_sin_and_cos_of_norm_sub_le {w w' Φ ε : ℝ} {α θ e e' : ℂ}
    (hw : 0 < w) (hw' : 0 < w') (hΦ : Real.cos Φ = √(w * w')) (hα : ‖α‖ = 1) (hθ : 0 < θ.im)
    (hdet : e * conj e' - e' * conj e = 2 * I)
    (he : ‖e - α * resonanceFactor θ.im * sin θ / √w‖ ≤ ε)
    (he' : ‖e' - α * resonanceFactor θ.im * cos (θ - Φ) / √w'‖ ≤ ε)
    (hε : ((√w)⁻¹ + (√w')⁻¹ + √w) * ε ≤ Real.exp (-2 * θ.im)) :
    ∃ θ' α' : ℂ, 0 < θ'.im ∧ ‖α'‖ = 1 ∧
      e = α' * resonanceFactor θ'.im * sin θ' / √w ∧
      e' = α' * resonanceFactor θ'.im * cos (θ' - Φ) / √w' ∧
      ‖θ' - θ‖ + ‖α' - α‖ ≤
        3 / 2 * (((√w)⁻¹ + (√w')⁻¹ + √w) * Real.exp (2 * θ.im) * ε) := by
  set γ := resonanceFactor θ.im
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have hs' : 0 < √w' := Real.sqrt_pos.2 hw'
  have hsC : (√w : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsC' : (√w' : ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
  rw [Real.sqrt_mul hw.le] at hΦ
  have hcos : 0 < Real.cos Φ := hΦ ▸ mul_pos hs hs'
  -- Work with the numerators `√w e` and `√w' e'`.
  have hu : ‖√w * e - α * γ * sin θ‖ ≤ √w * ε := by
    rw [show √w * e - α * γ * sin θ = √w * (e - α * γ * sin θ / √w) by field_simp, norm_mul,
      norm_real, Real.norm_of_nonneg hs.le]
    gcongr
  have hv : ‖√w' * e' - α * γ * cos (θ - Φ)‖ ≤ √w' * ε := by
    rw [show √w' * e' - α * γ * cos (θ - Φ) = √w' * (e' - α * γ * cos (θ - Φ) / √w') by field_simp,
      norm_mul, norm_real, Real.norm_of_nonneg hs'.le]
    gcongr
  obtain ⟨hA, hB⟩ := norm_div_cos_add_and_sub_sub_le hs hs' hΦ hu hv
  obtain ⟨hA₀, hB₀⟩ := div_cos_add_and_sub_eq_mul_exp hcos.ne' (α * γ) θ
  rw [hA₀] at hA
  rw [hB₀] at hB
  obtain ⟨hA₁, hB₁⟩ := two_mul_exp_le_norm hα hθ
  obtain ⟨δ, hδ, hδ'⟩ := exists_eq_mul_exp_of_norm_sub_le (Real.exp_pos _) hA₁ hA hε
  obtain ⟨η, hη, hη'⟩ := exists_eq_mul_exp_of_norm_sub_le (Real.exp_pos _) hB₁ hB hε
  have hdet' : √w * e * conj (√w' * e') - √w' * e' * conj (√w * e) = 2 * I * Real.cos Φ := by
    rw [hΦ]
    simp only [map_mul, conj_ofReal, ofReal_mul]
    linear_combination (√w * √w' : ℂ) * hdet
  obtain ⟨θ', α', hθ', hα', h1, h2, h3⟩ := exists_form_of_eq_mul_exp hcos.ne' hα hθ hdet' hδ hη
  refine ⟨θ', α', hθ', hα', ?_, ?_, h3.trans ((add_le_add hδ' hη').trans_eq ?_)⟩
  · rw [← h1, mul_div_cancel_left₀ _ hsC]
  · rw [← h2, mul_div_cancel_left₀ _ hsC']
  · rw [neg_mul, Real.exp_neg, div_inv_eq_mul]
    ring

/-- **Matching at a real point.** Let `w, w' > 0` and `C` be real numbers. There are `ε₀ > 0` and
`D`, depending only on `C`, `w` and `w'`, with the following property. Let `t`, `s` be real,
and let `E`, `E'` be functions with `E(s) conj E'(s) - E'(s) conj E(s) = 2i` which at `s` are at
distance less than `ε < ε₀` from `α γ(ty) sin (t (z - (x - iy))) / √w` and
`α γ(ty) cos (t (z - (x' - iy))) / √w'`, where `0 < ty < 2C`, `cos (t (x' - x)) = √(w w')` and
`|α| = 1`. Then the values at `s` are exactly of this form for parameters `x₁, x₁', y₁, α₁` with
`x₁' - x₁ = x' - x`, `t y₁ > 0`, `|α₁| = 1` and
`|t x₁ - t x| + |t x₁' - t x'| + |t y₁ - t y| + |α₁ - α| < D ε`.

An approximation on a box `TauCeti.resonanceBox s r` with `r ≥ 0` gives the one at `s`. -/
theorem exists_forall_eq_resonanceFactor_mul_sin_and_cos {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (C : ℝ) :
    ∃ ε₀ D : ℝ, 0 < ε₀ ∧ ∀ {t s x x' y ε : ℝ} {α : ℂ} {E E' : ℂ → ℂ},
      E s * conj (E' s) - E' s * conj (E s) = 2 * I → ε < ε₀ → 0 < t * y → t * y < 2 * C →
      Real.cos (t * (x' - x)) = √(w * w') → ‖α‖ = 1 →
      ‖E s - α * resonanceFactor (t * y) * sin (t * (s - (x - y * I))) / √w‖ < ε →
      ‖E' s - α * resonanceFactor (t * y) * cos (t * (s - (x' - y * I))) / √w'‖ < ε →
      ∃ (x₁ x₁' y₁ : ℝ) (α₁ : ℂ), 0 < t * y₁ ∧ ‖α₁‖ = 1 ∧ x₁' - x₁ = x' - x ∧
        |t * x₁ - t * x| + |t * x₁' - t * x'| + |t * y₁ - t * y| + ‖α₁ - α‖ < D * ε ∧
        E s = α₁ * resonanceFactor (t * y₁) * sin (t * (s - (x₁ - y₁ * I))) / √w ∧
        E' s = α₁ * resonanceFactor (t * y₁) * cos (t * (s - (x₁' - y₁ * I))) / √w' := by
  set L := (√w)⁻¹ + (√w')⁻¹ + √w
  have hL : 0 < L := by positivity
  refine ⟨Real.exp (-(4 * C)) / L, 5 * (L * Real.exp (4 * C)), by positivity, ?_⟩
  intro t s x x' y ε α E E' hdet hε hy hyC hΦ hα hE hE'
  have ht : t ≠ 0 := left_ne_zero_of_mul hy.ne'
  have hε0 : 0 < ε := (norm_nonneg _).trans_lt hE
  have him : (t * (s - (x - y * I)) : ℂ).im = t * y := by simp
  have hsub (x₁ y₁ : ℝ) : (t * (s - (x₁ - y₁ * I)) : ℂ) - ((t * (x' - x) : ℝ) : ℂ) =
      t * (s - ((x₁ + (x' - x) : ℝ) - y₁ * I)) := by
    push_cast
    ring
  obtain ⟨θ', α', hθ', hα', h1, h2, h3⟩ := exists_eq_resonanceFactor_mul_sin_and_cos_of_norm_sub_le
    (θ := t * (s - (x - y * I))) (Φ := t * (x' - x)) (ε := ε) hw hw' hΦ hα (by rwa [him]) hdet
    (by rw [him]; exact hE.le) (by rw [him, hsub, add_sub_cancel]; exact hE'.le) (by
      rw [him]
      calc L * ε ≤ Real.exp (-(4 * C)) := by rw [mul_comm, ← le_div_iff₀ hL]; exact hε.le
        _ ≤ _ := Real.exp_le_exp.2 (by linarith))
  rw [him] at h3
  -- The new parameters are read from the real and imaginary parts of the new angle.
  have hθ : θ' = t * (s - ((s - θ'.re / t : ℝ) - (θ'.im / t : ℝ) * I)) := by
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    push_cast
    field_simp
    linear_combination -(re_add_im θ')
  have him' : t * (θ'.im / t) = θ'.im := mul_div_cancel₀ _ ht
  have hre := abs_re_le_norm (θ' - t * (s - (x - y * I)))
  have him2 := abs_im_le_norm (θ' - t * (s - (x - y * I)))
  rw [sub_im, him] at him2
  refine ⟨s - θ'.re / t, s - θ'.re / t + (x' - x), θ'.im / t, α', by rwa [him'], hα', by ring,
    ?_, ?_, ?_⟩
  · have e1 : |t * (s - θ'.re / t) - t * x| = |(θ' - t * (s - (x - y * I))).re| := by
      rw [← abs_neg]
      congr 1
      simp
      field_simp
      ring
    have e2 : t * (s - θ'.re / t + (x' - x)) - t * x' = t * (s - θ'.re / t) - t * x := by ring
    rw [e2, e1, him']
    have hexp : L * Real.exp (2 * (t * y)) * ε ≤ L * Real.exp (4 * C) * ε := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hL.le) hε0.le
      exact Real.exp_le_exp.2 (by linarith)
    have : 0 < L * Real.exp (4 * C) * ε := by positivity
    linarith [norm_nonneg (α' - α)]
  · rw [him', ← hθ, ← h1]
  · rw [him', ← hsub, ← hθ, ← h2]

end TauCeti
