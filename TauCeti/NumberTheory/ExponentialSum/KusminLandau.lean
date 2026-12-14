/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.NumberTheory.ExponentialSum.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Sign

/-!
# The Kusmin–Landau exponential-sum inequality

This file proves the sharp Kusmin–Landau inequality for exponential sums `∑ e(f(n))` whose phase
has monotone first differences or monotone derivative bounded away from the integers.

Let `u r = e(g r) = exp(2πi g(r))` for `0 ≤ r ≤ M + 1` with consecutive differences
`Δ r = g (r + 1) - g r ∈ (0, 1)`. The algebraic identity

  `u (r + 1) + u r = -i · cot (π Δ r) · (u (r + 1) - u r)`

and summation by parts yield

  `2 ∑_{r = 0}^{M + 1} u r = (1 - i c_M) u_{M+1} + (1 + i c_0) u_0`
    `+ i ∑_{r = 0}^{M - 1} (c_{r+1} - c_r) u_{r+1}`,

where `c_r = cot (π Δ r)`. When `Δ` is nondecreasing, `c` is nonincreasing, so the variation sum
telescopes to `c_0 - c_M`, while `‖1 ± i c_r‖ = 1 / sin (π Δ r)`. Using the half-angle identities
`1 / sin u + cot u = cot (u / 2)` and `1 / sin u - cot u = cot ((π - u) / 2)` gives the sharp
asymmetric estimate

  `‖∑ e(f(n))‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`

whenever `α ≤ Δ_n - k ≤ 1 - β` (`0 < α`, `0 < β`, `α + β ≤ 1`), for both monotone and antitone
differences (the antitone case reduces by negating the phase). The mean-value theorem transfers
this to differentiable phases with monotone or antitone derivative, yielding Landau's sharp bound
`cot (π θ / 2) ≤ 2 / (π θ)` (`ariasdereyna2024` Lemma 1 and Remark 2) and the asymmetric bound
`(U + V) / π` of Hiary–Patel–Yang (`hiarypatelyang2024` Lemma 2.3).

## Main results

* `TauCeti.cot_pi_mul_div_two_le`: `Real.cot (π * θ / 2) ≤ 2 / (π * θ)` for `0 < θ < 2`.
* `TauCeti.norm_intervalExpSum_le_cot_of_monotoneOn_diff` and
  `TauCeti.norm_intervalExpSum_le_cot_of_antitoneOn_diff`: sharp discrete asymmetric Kusmin–Landau
  bounds for `TauCeti.intervalExpSum`.
* `TauCeti.norm_intervalExpSum_le_cot_of_hasDerivAt`: asymmetric cotangent form for differentiable
  phases with monotone or antitone derivative.
* `TauCeti.norm_intervalExpSum_le_cot` and `TauCeti.norm_sum_Ioc_expTwoPiI_le_cot`: Landau's sharp
  symmetric Kusmin–Landau bound `cot (π * θ / 2)` on `[a, b]` and `(X, X + Y]`.
* `TauCeti.norm_sum_Ioc_expTwoPiI_le_two_div_pi_mul`: the `2 / (π * θ)` corollary on `(X, X + Y]`.
* `TauCeti.norm_intervalExpSum_le_add_div_pi` and `TauCeti.norm_sum_Ico_expTwoPiI_le_add_div_pi`:
  the asymmetric `(U + V) / π` Kusmin–Landau bound on `[a, b]` and `[a, b)`.

## References

* E. Landau, *Über eine trigonometrische Ungleichung*, Math. Z. **37** (1933), 36.
* J. Arias de Reyna, *Explicit van der Corput's d-th derivative estimate*, arXiv:2407.02094
  (2024), Lemma 1 and Remark 2.
* G. A. Hiary, D. Patel and A. Yang, *An improved explicit estimate for `ζ(1/2 + it)`*,
  J. Number Theory **256** (2024), 195–217, Lemma 2.3.
-/

public section

noncomputable section

open Complex Set
open scoped Real

namespace TauCeti

/-! ### Cotangent identities and inequalities -/

/-- For `0 < θ < 2`, `cot (π * θ / 2) ≤ 2 / (π * θ)`. -/
theorem cot_pi_mul_div_two_le {θ : ℝ} (hθ₀ : 0 < θ) (hθ₂ : θ < 2) :
    Real.cot (π * θ / 2) ≤ 2 / (π * θ) := by
  have hu₀ : 0 < π * θ / 2 := by positivity
  have hpiθ : 0 < π * θ := by positivity
  rcases lt_trichotomy θ 1 with hlt | rfl | hgt
  · have hu : π * θ / 2 < π / 2 := by nlinarith [Real.pi_pos]
    have htan : π * θ / 2 ≤ Real.tan (π * θ / 2) := Real.le_tan hu₀.le hu
    rw [Real.cot_eq_cos_div_sin, ← inv_div, ← Real.tan_eq_sin_div_cos]
    calc (Real.tan (π * θ / 2))⁻¹ ≤ (π * θ / 2)⁻¹ := inv_anti₀ hu₀ htan
      _ = 2 / (π * θ) := by field_simp
  · rw [mul_one, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    positivity
  · have hu : π * θ / 2 ∈ Ioo 0 π := ⟨hu₀, by nlinarith [Real.pi_pos]⟩
    have hneg : Real.cot (π * θ / 2) < 0 :=
      (Real.cot_neg_iff_of_mem_Ioo hu).2 (by nlinarith [Real.pi_pos])
    exact hneg.le.trans (by positivity)

/-- `Real.cot` is antitone on `(0, π)`. -/
private theorem antitoneOn_cot_Ioo : AntitoneOn Real.cot (Ioo 0 π) := by
  intro x hx y hy hxy
  have hsx : 0 < Real.sin x := Real.sin_pos_of_mem_Ioo hx
  have hsy : 0 < Real.sin y := Real.sin_pos_of_mem_Ioo hy
  have hdiff : 0 ≤ Real.sin (y - x) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [hx.1, hy.2]⟩
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ← sub_nonneg,
    div_sub_div _ _ hsx.ne' hsy.ne']
  refine div_nonneg ?_ (mul_pos hsx hsy).le
  simpa [Real.sin_sub, mul_comm] using hdiff

/-- Half-angle identity `1 / sin u + cot u = cot (u / 2)` on `(0, π)`. -/
private theorem one_div_sin_add_cot {u : ℝ} (hu : u ∈ Ioo 0 π) :
    1 / Real.sin u + Real.cot u = Real.cot (u / 2) := by
  have hs : Real.sin (u / 2) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2, Real.pi_pos]⟩).ne'
  have hc : Real.cos (u / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2]⟩).ne'
  have h2u : u = 2 * (u / 2) := by ring
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ← add_div]
  nth_rw 1 2 [h2u]
  rw [Real.sin_two_mul, Real.cos_two_mul]
  have hsq : 1 + (2 * Real.cos (u / 2) ^ 2 - 1) = 2 * Real.cos (u / 2) ^ 2 := by ring
  rw [hsq]
  field_simp

/-- Half-angle identity `1 / sin u - cot u = cot ((π - u) / 2)` on `(0, π)`. -/
private theorem one_div_sin_sub_cot {u : ℝ} (hu : u ∈ Ioo 0 π) :
    1 / Real.sin u - Real.cot u = Real.cot ((π - u) / 2) := by
  have hpu : π - u ∈ Ioo 0 π := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h := one_div_sin_add_cot hpu
  have hcot_pi : Real.cot (π - u) = -Real.cot u := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div,
      ← Real.cot_eq_cos_div_sin]
  rw [Real.sin_pi_sub, hcot_pi, ← sub_eq_add_neg] at h
  exact h

/-- For `0 < α`, `0 < β`, `α + β ≤ 1`, we have `1 ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
private theorem one_le_avg_cot_pi_mul_div_two {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1) :
    1 ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  set u := π * α / 2
  set v := π * β / 2
  have hu_pos : 0 < u := by positivity
  have hv_pos : 0 < v := by positivity
  have huv : u + v ≤ π / 2 := by
    simp only [u, v]
    nlinarith [Real.pi_pos]
  have hpu : π / 2 - u ∈ Ioo 0 π := ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hv_mem : v ∈ Ioo 0 π := ⟨hv_pos, by linarith [Real.pi_pos]⟩
  have hcot_v : Real.cot (π / 2 - u) ≤ Real.cot v := antitoneOn_cot_Ioo hv_mem hpu (by linarith)
  have hcot_comp : Real.cot (π / 2 - u) = Real.sin u / Real.cos u := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hsu : 0 < Real.sin u := Real.sin_pos_of_mem_Ioo ⟨hu_pos, by linarith [Real.pi_pos]⟩
  have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsum : 2 ≤ Real.cot u + Real.sin u / Real.cos u := by
    rw [Real.cot_eq_cos_div_sin, div_add_div _ _ hsu.ne' hcu.ne', ← sq, ← sq,
      Real.cos_sq_add_sin_sq]
    have h2 : 2 * (Real.sin u * Real.cos u) = Real.sin (2 * u) := by
      rw [Real.sin_two_mul]; ring
    rw [le_div_iff₀ (mul_pos hsu hcu), h2]
    exact Real.sin_le_one (2 * u)
  linarith [hcot_v, hcot_comp, hsum]

/-! ### Complex cotangent identity and Abel summation -/

/-- For `δ = y - x` with `sin (π δ) ≠ 0`, `e(y) + e(x) = -I · cot (π δ) · (e(y) - e(x))`. -/
private theorem expTwoPiI_add_eq_neg_I_mul_cot_mul_sub {x y : ℝ}
    (hsin : Real.sin (π * (y - x)) ≠ 0) :
    expTwoPiI y + expTwoPiI x =
      -I * (Real.cot (π * (y - x)) : ℂ) * (expTwoPiI y - expTwoPiI x) := by
  set δ := y - x
  have hy : y = x + δ := by simp [δ]
  rw [hy, expTwoPiI_add]
  have hfac : expTwoPiI x * expTwoPiI δ + expTwoPiI x =
      expTwoPiI x * (expTwoPiI δ + 1) := by ring
  rw [hfac, show expTwoPiI x * expTwoPiI δ - expTwoPiI x =
      expTwoPiI x * (expTwoPiI δ - 1) by ring]
  have hcore : expTwoPiI δ + 1 = -I * (Real.cot (π * δ) : ℂ) * (expTwoPiI δ - 1) := by
    rw [expTwoPiI_def, show (2 * π * I * (δ : ℂ)) = ((2 * (π * δ) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cot_eq_cos_div_sin, Complex.ofReal_div, Real.cos_two_mul, Real.sin_two_mul]
    have hs : (Real.sin (π * δ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsin
    have hpyth : (Real.sin (π * δ) : ℂ) ^ 2 + (Real.cos (π * δ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq (π * δ)
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
      Complex.ofReal_one]
    field_simp [hs]
    linear_combination 2 * (Real.cos (π * δ) : ℂ) * I * hpyth +
      2 * (Real.cos (π * δ) : ℂ) ^ 2 * (Real.sin (π * δ) : ℂ) * Complex.I_sq
  rw [hcore]
  ring

/-- For `u ∈ (0, π)`, `‖1 - I * cot u‖ = 1 / sin u`. -/
private theorem norm_one_sub_I_mul_cot {u : ℝ} (hu : u ∈ Ioo 0 π) :
    ‖(1 : ℂ) - I * (Real.cot u : ℂ)‖ = 1 / Real.sin u := by
  have hsin : 0 < Real.sin u := Real.sin_pos_of_mem_Ioo hu
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
    Complex.one_im, Complex.mul_im, one_mul, zero_sub, mul_neg, neg_mul, neg_neg]
  rw [Real.cot_eq_cos_div_sin]
  field_simp [hsin.ne']
  have hpyth := Real.sin_sq_add_cos_sq u
  nlinarith

/-- For `u ∈ (0, π)`, `‖1 + I * cot u‖ = 1 / sin u`. -/
private theorem norm_one_add_I_mul_cot {u : ℝ} (hu : u ∈ Ioo 0 π) :
    ‖(1 : ℂ) + I * (Real.cot u : ℂ)‖ = 1 / Real.sin u := by
  have hconj : (1 : ℂ) + I * (Real.cot u : ℂ) =
      starRingEnd ℂ ((1 : ℂ) - I * (Real.cot u : ℂ)) := by
    simp only [map_sub, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      sub_neg_eq_add]
  rw [hconj, Complex.norm_conj]
  exact norm_one_sub_I_mul_cot hu

/-- Twice a sum of `M + 2` terms equals the endpoints plus the sum of consecutive pairs. -/
private theorem two_mul_sum_range_eq (u : ℕ → ℂ) (M : ℕ) :
    2 * ∑ r ∈ Finset.range (M + 2), u r =
      u 0 + u (M + 1) + ∑ r ∈ Finset.range (M + 1), (u (r + 1) + u r) := by
  induction M with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ M ih =>
    rw [Finset.sum_range_succ u (M + 2),
      Finset.sum_range_succ (fun r ↦ u (r + 1) + u r) (M + 1)]
    linear_combination ih

/-- Discrete Abel summation identity on `Finset.range (M + 1)`. -/
private theorem sum_range_mul_sub_eq (c : ℕ → ℂ) (u : ℕ → ℂ) (M : ℕ) :
    ∑ r ∈ Finset.range (M + 1), c r * (u (r + 1) - u r) =
      c M * u (M + 1) - c 0 * u 0 - ∑ r ∈ Finset.range M, (c (r + 1) - c r) * u (r + 1) := by
  induction M with
  | zero =>
    simp
    ring
  | succ M ih =>
    rw [Finset.sum_range_succ _ (M + 1), ih, Finset.sum_range_succ _ M]
    ring

/-- Complex Abel-summation identity for `2 ∑_{r < M + 2} e(g r)` in terms of `c r = cot (π Δ r)`
where `Δ r = g (r + 1) - g r ∈ (0, 1)`. -/
private theorem two_mul_sum_range_expTwoPiI_eq {g : ℕ → ℝ} {M : ℕ}
    (hΔ : ∀ r < M + 1, π * (g (r + 1) - g r) ∈ Ioo 0 π) :
    let u : ℕ → ℂ := fun r ↦ expTwoPiI (g r)
    let c : ℕ → ℝ := fun r ↦ Real.cot (π * (g (r + 1) - g r))
    2 * ∑ r ∈ Finset.range (M + 2), u r =
      (1 - I * (c M : ℂ)) * u (M + 1) + (1 + I * (c 0 : ℂ)) * u 0 +
        I * ∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1) := by
  intro u c
  have hpair : ∑ r ∈ Finset.range (M + 1), (u (r + 1) + u r) =
      -I * ∑ r ∈ Finset.range (M + 1), (c r : ℂ) * (u (r + 1) - u r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hsin : Real.sin (π * (g (r + 1) - g r)) ≠ 0 :=
      (Real.sin_pos_of_mem_Ioo (hΔ r (Finset.mem_range.mp hr))).ne'
    have h := expTwoPiI_add_eq_neg_I_mul_cot_mul_sub (x := g r) (y := g (r + 1)) hsin
    simpa only [u, c, mul_assoc] using h
  have habel := sum_range_mul_sub_eq (fun r ↦ (c r : ℂ)) u M
  simp only [← Complex.ofReal_sub] at habel
  rw [two_mul_sum_range_eq u M, hpair, habel]
  ring

/-- Telescoping variation bound for nonincreasing cotangent weights `c r = cot (π (g (r+1) - g r))`
multiplied by unit-modulus phases `e(g (r + 1))`. -/
private theorem norm_sum_range_cot_diff_mul_le {g : ℕ → ℝ} {M : ℕ}
    (hΔ : ∀ r < M + 1, π * (g (r + 1) - g r) ∈ Ioo 0 π)
    (hmono : ∀ r < M, g (r + 1) - g r ≤ g (r + 2) - g (r + 1)) :
    let c : ℕ → ℝ := fun r ↦ Real.cot (π * (g (r + 1) - g r))
    ‖∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * expTwoPiI (g (r + 1))‖ ≤ c 0 - c M := by
  intro c
  have hstep : ∀ r ∈ Finset.range M,
      ‖((c (r + 1) - c r : ℝ) : ℂ) * expTwoPiI (g (r + 1))‖ = c r - c (r + 1) := fun r hr ↦ by
    have hrM : r < M := Finset.mem_range.mp hr
    have hcle : c (r + 1) ≤ c r :=
      antitoneOn_cot_Ioo (hΔ r (by omega)) (hΔ (r + 1) (by omega))
        (mul_le_mul_of_nonneg_left (hmono r hrM) Real.pi_pos.le)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_expTwoPiI, mul_one,
      abs_of_nonpos (sub_nonpos.2 hcle), neg_sub]
  calc ‖∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * expTwoPiI (g (r + 1))‖
      ≤ ∑ r ∈ Finset.range M, ‖((c (r + 1) - c r : ℝ) : ℂ) * expTwoPiI (g (r + 1))‖ :=
        norm_sum_le _ _
    _ = ∑ r ∈ Finset.range M, (c r - c (r + 1)) := Finset.sum_congr rfl hstep
    _ = c 0 - c M := Finset.sum_range_sub' c M

/-- Core Kusmin–Landau bound on `Finset.range (M + 2)` for a phase with nondecreasing differences
in `[α, 1 - β]`. -/
private theorem norm_sum_range_expTwoPiI_le_cot {g : ℕ → ℝ} {α β : ℝ} {M : ℕ}
    (hα : 0 < α) (hβ : 0 < β)
    (hmono : ∀ r < M, g (r + 1) - g r ≤ g (r + 2) - g (r + 1))
    (hbd : ∀ r < M + 1, α ≤ g (r + 1) - g r ∧ g (r + 1) - g r ≤ 1 - β) :
    ‖∑ r ∈ Finset.range (M + 2), expTwoPiI (g r)‖ ≤
      (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  let u : ℕ → ℂ := fun r ↦ expTwoPiI (g r)
  let Δ : ℕ → ℝ := fun r ↦ g (r + 1) - g r
  let c : ℕ → ℝ := fun r ↦ Real.cot (π * Δ r)
  have hΔ_mem : ∀ r < M + 1, π * Δ r ∈ Ioo 0 π := fun r hr ↦ by
    have ⟨h1, h2⟩ := hbd r hr
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hid := two_mul_sum_range_expTwoPiI_eq hΔ_mem
  have hvar := norm_sum_range_cot_diff_mul_le hΔ_mem hmono
  have hnorm2 : 2 * ‖∑ r ∈ Finset.range (M + 2), u r‖ ≤
      (1 / Real.sin (π * Δ 0) + c 0) + (1 / Real.sin (π * Δ M) - c M) := by
    have h2 : 2 * ‖∑ r ∈ Finset.range (M + 2), u r‖ =
        ‖(1 - I * (c M : ℂ)) * u (M + 1) + (1 + I * (c 0 : ℂ)) * u 0 +
          I * ∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1)‖ := by
      rw [← hid, norm_mul, Complex.norm_ofNat]
    have htri : ‖(1 - I * (c M : ℂ)) * u (M + 1) + (1 + I * (c 0 : ℂ)) * u 0 +
          I * ∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1)‖ ≤
        ‖(1 - I * (c M : ℂ)) * u (M + 1)‖ + ‖(1 + I * (c 0 : ℂ)) * u 0‖ +
          ‖I * ∑ r ∈ Finset.range M, ((c (r + 1) - c r : ℝ) : ℂ) * u (r + 1)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [← h2] at htri
    have hnormM : ‖(1 : ℂ) - I * (c M : ℂ)‖ = 1 / Real.sin (π * Δ M) :=
      norm_one_sub_I_mul_cot (hΔ_mem M (Nat.lt_succ_self M))
    have hnorm0 : ‖(1 : ℂ) + I * (c 0 : ℂ)‖ = 1 / Real.sin (π * Δ 0) :=
      norm_one_add_I_mul_cot (hΔ_mem 0 (Nat.succ_pos M))
    have huM : ‖u (M + 1)‖ = 1 := norm_expTwoPiI _
    have hu0 : ‖u 0‖ = 1 := norm_expTwoPiI _
    simp only [norm_mul, Complex.norm_I, one_mul, hnormM, hnorm0, huM, hu0, mul_one] at htri
    linarith [htri, hvar]
  have h0_le : 1 / Real.sin (π * Δ 0) + c 0 ≤ Real.cot (π * α / 2) := by
    rw [one_div_sin_add_cot (hΔ_mem 0 (Nat.succ_pos M))]
    have ⟨h1, h2⟩ := hbd 0 (Nat.succ_pos M)
    exact antitoneOn_cot_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  have hM_le : 1 / Real.sin (π * Δ M) - c M ≤ Real.cot (π * β / 2) := by
    rw [one_div_sin_sub_cot (hΔ_mem M (Nat.lt_succ_self M))]
    have ⟨h1, h2⟩ := hbd M (Nat.lt_succ_self M)
    exact antitoneOn_cot_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos])
  linarith

/-! ### Discrete Kusmin–Landau bounds for `intervalExpSum` -/

/-- Reindex a non-singleton `intervalExpSum f a b` (`⌈a⌉ < ⌊b⌋`) onto `Finset.range (M + 2)` after
subtracting a linear integer multiple `k * x` from the phase. -/
private theorem intervalExpSum_eq_sum_range_shift (f : ℝ → ℝ) (a b : ℝ) (k : ℤ)
    (hlt : ⌈a⌉ < ⌊b⌋) :
    intervalExpSum f a b =
      ∑ r ∈ Finset.range ((⌊b⌋ - ⌈a⌉ - 1).toNat + 2),
        expTwoPiI (f (⌈a⌉ + r : ℤ) - (k : ℝ) * (⌈a⌉ + r : ℤ)) := by
  set m := ⌈a⌉
  set M := (⌊b⌋ - m - 1).toNat
  have hM : (M : ℤ) + 1 = ⌊b⌋ - m := by omega
  rw [← intervalExpSum_add_intCast_mul f (-k) a b, intervalExpSum_def]
  refine Finset.sum_nbij' (fun n : ℤ ↦ (n - m).toNat) (fun r : ℕ ↦ m + r) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · intro r hr
    simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    omega
  · intro r _
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hnm : m + ((n - m).toNat : ℤ) = n := by omega
    rw [hnm]
    simp [sub_eq_add_neg]

/-- **Discrete Kusmin–Landau inequality (monotone differences).** Let `f : ℝ → ℝ`, `a b : ℝ`,
`α β : ℝ`, and `k : ℤ` with `0 < α`, `0 < β`, `α + β ≤ 1`. If the consecutive differences
`n ↦ f (n + 1) - f n` are monotone on `Set.Ico ⌈a⌉ ⌊b⌋` and lie in `[k + α, k + 1 - β]` there,
then `‖intervalExpSum f a b‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
theorem norm_intervalExpSum_le_cot_of_monotoneOn_diff {f : ℝ → ℝ} {a b α β : ℝ} {k : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (hmono : MonotoneOn (fun n : ℤ ↦ f (n + 1) - f n) (Ico ⌈a⌉ ⌊b⌋))
    (hbd : ∀ n : ℤ, n ∈ Ico ⌈a⌉ ⌊b⌋ →
      α ≤ f (n + 1) - f n - k ∧ f (n + 1) - f n - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  have hone : 1 ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 :=
    one_le_avg_cot_pi_mul_div_two hα hβ hαβ
  rcases lt_trichotomy ⌈a⌉ ⌊b⌋ with hlt | heq | hgt
  · set m := ⌈a⌉
    set M := (⌊b⌋ - m - 1).toNat
    have hM : (M : ℤ) + 1 = ⌊b⌋ - m := by omega
    let g : ℕ → ℝ := fun r ↦ f (m + r : ℤ) - (k : ℝ) * (m + r : ℤ)
    have hg_diff : ∀ r : ℕ, g (r + 1) - g r = f ((m + r : ℤ) + 1) - f (m + r : ℤ) - k := by
      intro r
      have hmr : (m + ((r + 1 : ℕ) : ℤ) : ℤ) = (m + (r : ℤ)) + 1 := by omega
      dsimp only [g]
      rw [hmr]
      push_cast
      ring
    rw [intervalExpSum_eq_sum_range_shift f a b k hlt]
    refine norm_sum_range_expTwoPiI_le_cot (g := g) hα hβ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · rw [hg_diff, hg_diff]
      have h1 : (m + r : ℤ) ∈ Ico m ⌊b⌋ := ⟨by omega, by omega⟩
      have h2 : (m + (r + 1 : ℕ) : ℤ) ∈ Ico m ⌊b⌋ := ⟨by omega, by omega⟩
      have hle := hmono h1 h2 (by omega)
      simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one, ← add_assoc] at hle ⊢
      linarith
    · rw [hg_diff]
      have hr' : (m + r : ℤ) ∈ Ico m ⌊b⌋ := ⟨by omega, by omega⟩
      simpa only [Int.cast_add, Int.cast_one] using hbd (m + r) hr'
  · rw [intervalExpSum_def, heq, Finset.Icc_self, Finset.sum_singleton, norm_expTwoPiI]
    exact hone
  · rw [intervalExpSum_def, Finset.Icc_eq_empty_of_lt hgt, Finset.sum_empty, norm_zero]
    linarith

/-- **Discrete Kusmin–Landau inequality (antitone differences).** Companion of
`norm_intervalExpSum_le_cot_of_monotoneOn_diff` when `n ↦ f (n + 1) - f n` is antitone on
`Set.Ico ⌈a⌉ ⌊b⌋`, obtained by negating the phase. -/
theorem norm_intervalExpSum_le_cot_of_antitoneOn_diff {f : ℝ → ℝ} {a b α β : ℝ} {k : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (hanti : AntitoneOn (fun n : ℤ ↦ f (n + 1) - f n) (Ico ⌈a⌉ ⌊b⌋))
    (hbd : ∀ n : ℤ, n ∈ Ico ⌈a⌉ ⌊b⌋ →
      α ≤ f (n + 1) - f n - k ∧ f (n + 1) - f n - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  rw [← norm_intervalExpSum_neg, add_comm (Real.cot (π * α / 2))]
  refine norm_intervalExpSum_le_cot_of_monotoneOn_diff (f := -f) (k := -k - 1) hβ hα (by linarith)
    (fun m hm n hn hmn ↦ ?_) (fun n hn ↦ ?_)
  · simp only [Pi.neg_apply]
    linarith [hanti hm hn hmn]
  · simp only [Pi.neg_apply, Int.cast_sub, Int.cast_neg, Int.cast_one]
    have ⟨h1, h2⟩ := hbd n hn
    constructor <;> linarith

/-! ### First-derivative Kusmin–Landau inequalities -/

/-- Mean-value transfer: for a continuous phase on `[a, b]` with derivative `f'` on `(a, b)`,
each consecutive integer difference `f (n + 1) - f n` on `Ico ⌈a⌉ ⌊b⌋` equals `f' ξ` for some
`ξ ∈ (n, n + 1) ∩ (a, b)`. -/
private theorem mvt_diff_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    {n : ℤ} (hn : n ∈ Ico ⌈a⌉ ⌊b⌋) :
    ∃ ξ ∈ Ioo (n : ℝ) ((n : ℝ) + 1), ξ ∈ Ioo a b ∧ f ((n : ℝ) + 1) - f n = f' ξ := by
  have han : a ≤ n := Int.ceil_le.1 hn.1
  have hnb : (n : ℝ) + 1 ≤ b := by
    have : n + 1 ≤ ⌊b⌋ := Int.add_one_le_iff.2 hn.2
    exact_mod_cast (Int.cast_le.2 this).trans (Int.floor_le b)
  have hsub_cc : Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Icc a b :=
    fun x hx ↦ ⟨han.trans hx.1, hx.2.trans hnb⟩
  have hsub_oo : Ioo (n : ℝ) ((n : ℝ) + 1) ⊆ Ioo a b :=
    fun x hx ↦ ⟨han.trans_lt hx.1, hx.2.trans_le hnb⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : (n : ℝ) < (n : ℝ) + 1)
    (hcont.mono hsub_cc) (fun x hx ↦ hderiv x (hsub_oo hx))
  refine ⟨ξ, hξ, hsub_oo hξ, ?_⟩
  simpa using hslope.symm

/-- **Asymmetric first-derivative Kusmin–Landau inequality on `[a, b]`.** If `f` is continuous on
`[a, b]` and has derivative `f'` on `(a, b)` that is monotone or antitone and satisfies
`k + α ≤ f' x ≤ k + 1 - β` (`0 < α`, `0 < β`, `α + β ≤ 1`), then
`‖intervalExpSum f a b‖ ≤ (cot (π α / 2) + cot (π β / 2)) / 2`. -/
theorem norm_intervalExpSum_le_cot_of_hasDerivAt {f f' : ℝ → ℝ} {a b α β : ℝ} {k : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β ≤ 1)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, α ≤ f' x - k ∧ f' x - k ≤ 1 - β) :
    ‖intervalExpSum f a b‖ ≤ (Real.cot (π * α / 2) + Real.cot (π * β / 2)) / 2 := by
  have hdiff_bd : ∀ n : ℤ, n ∈ Ico ⌈a⌉ ⌊b⌋ →
      α ≤ f ((n : ℝ) + 1) - f n - k ∧ f ((n : ℝ) + 1) - f n - k ≤ 1 - β := fun n hn ↦ by
    obtain ⟨ξ, _, hξab, heq⟩ := mvt_diff_of_hasDerivAt hcont hderiv hn
    simpa only [heq] using hbd ξ hξab
  rcases hmono with hm | ha
  · refine norm_intervalExpSum_le_cot_of_monotoneOn_diff hα hβ hαβ ?_ (by simpa using hdiff_bd)
    intro m hm' n hn' hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    obtain ⟨ξ₁, hξ₁, hξ₁ab, heq₁⟩ := mvt_diff_of_hasDerivAt hcont hderiv hm'
    obtain ⟨ξ₂, hξ₂, hξ₂ab, heq₂⟩ := mvt_diff_of_hasDerivAt hcont hderiv hn'
    have hξle : ξ₁ ≤ ξ₂ := by
      have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 hlt
      linarith [hξ₁.2, hξ₂.1]
    simpa only [Int.cast_add, Int.cast_one, heq₁, heq₂] using hm hξ₁ab hξ₂ab hξle
  · refine norm_intervalExpSum_le_cot_of_antitoneOn_diff hα hβ hαβ ?_ (by simpa using hdiff_bd)
    intro m hm' n hn' hmn
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact le_rfl
    obtain ⟨ξ₁, hξ₁, hξ₁ab, heq₁⟩ := mvt_diff_of_hasDerivAt hcont hderiv hm'
    obtain ⟨ξ₂, hξ₂, hξ₂ab, heq₂⟩ := mvt_diff_of_hasDerivAt hcont hderiv hn'
    have hξle : ξ₁ ≤ ξ₂ := by
      have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_iff.2 hlt
      linarith [hξ₁.2, hξ₂.1]
    simpa only [Int.cast_add, Int.cast_one, heq₁, heq₂] using ha hξ₁ab hξ₂ab hξle

/-- **Landau's sharp Kusmin–Landau inequality on `[a, b]`.** If `f` is continuous on `[a, b]` with
monotone or antitone derivative `f'` on `(a, b)` satisfying `θ ≤ f' x - k ≤ 1 - θ`
(`0 < θ ≤ 1 / 2`), then `‖intervalExpSum f a b‖ ≤ Real.cot (π * θ / 2)`. -/
theorem norm_intervalExpSum_le_cot {f f' : ℝ → ℝ} {a b θ : ℝ} {k : ℤ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1 / 2)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, θ ≤ f' x - k ∧ f' x - k ≤ 1 - θ) :
    ‖intervalExpSum f a b‖ ≤ Real.cot (π * θ / 2) := by
  have h := norm_intervalExpSum_le_cot_of_hasDerivAt hθ₀ hθ₀ (by linarith) hcont hderiv hmono hbd
  linarith

/-- **Landau's sharp Kusmin–Landau inequality on `(X, X + Y]`.** For `0 < θ ≤ 1`, if `f` is
continuous on `(X, X + Y]` with monotone or antitone derivative `f'` on `(X, X + Y)` satisfying
`θ ≤ f' x - k ≤ 1 - θ`, then `‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖ ≤ cot (π * θ / 2)`.

Note that `θ ≤ 1 / 2` is derived automatically whenever `0 < Y` (when `Y ≤ 0` the sum is empty and
`0 ≤ cot (π * θ / 2)` uses `θ ≤ 1`). See Arias de Reyna (2024), Lemma 1. -/
theorem norm_sum_Ioc_expTwoPiI_le_cot {f f' : ℝ → ℝ} {X Y θ : ℝ} {k : ℤ}
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hcont : ContinuousOn f (Ioc X (X + Y)))
    (hderiv : ∀ x ∈ Ioo X (X + Y), HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo X (X + Y)) ∨ AntitoneOn f' (Ioo X (X + Y)))
    (hbd : ∀ x ∈ Ioo X (X + Y), θ ≤ f' x - k ∧ f' x - k ≤ 1 - θ) :
    ‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖ ≤ Real.cot (π * θ / 2) := by
  rcases le_or_gt Y 0 with hY | hY
  · have hfl : ⌊X + Y⌋ ≤ ⌊X⌋ := Int.floor_mono (by linarith)
    rw [Finset.Ioc_eq_empty (not_lt.2 hfl), Finset.sum_empty, norm_zero]
    rcases eq_or_lt_of_le hθ₁ with rfl | hlt
    · rw [mul_one, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    · exact ((Real.cot_pos_iff_of_mem_Ioo ⟨by positivity, by nlinarith [Real.pi_pos]⟩).2
        (by nlinarith [Real.pi_pos])).le
  · have hθhalf : θ ≤ 1 / 2 := by
      have ⟨h1, h2⟩ := hbd (X + Y / 2) ⟨by linarith, by linarith⟩
      linarith
    have hsum : ∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n) =
        intervalExpSum f ((⌊X⌋ + 1 : ℤ) : ℝ) (X + Y) := by
      rw [intervalExpSum_def, Int.ceil_intCast]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have hXlt : X < ((⌊X⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast Int.lt_floor_add_one X
    have hsub_cc : Icc ((⌊X⌋ + 1 : ℤ) : ℝ) (X + Y) ⊆ Ioc X (X + Y) :=
      fun x hx ↦ ⟨hXlt.trans_le hx.1, hx.2⟩
    have hsub_oo : Ioo ((⌊X⌋ + 1 : ℤ) : ℝ) (X + Y) ⊆ Ioo X (X + Y) :=
      fun x hx ↦ ⟨hXlt.trans hx.1, hx.2⟩
    rw [hsum]
    exact norm_intervalExpSum_le_cot hθ₀ hθhalf (hcont.mono hsub_cc)
      (fun x hx ↦ hderiv x (hsub_oo hx))
      (hmono.imp (fun h ↦ h.mono hsub_oo) (fun h ↦ h.mono hsub_oo))
      (fun x hx ↦ hbd x (hsub_oo hx))

/-- **Kusmin–Landau `2 / (π θ)` bound on `(X, X + Y]`.** Combining
`norm_sum_Ioc_expTwoPiI_le_cot` with `cot_pi_mul_div_two_le` removes the upper bound on `θ`:
for every `θ > 0`, `‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖ ≤ 2 / (π * θ)`.
See Arias de Reyna (2024), Remark 2. -/
theorem norm_sum_Ioc_expTwoPiI_le_two_div_pi_mul {f f' : ℝ → ℝ} {X Y θ : ℝ} {k : ℤ}
    (hθ₀ : 0 < θ)
    (hcont : ContinuousOn f (Ioc X (X + Y)))
    (hderiv : ∀ x ∈ Ioo X (X + Y), HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo X (X + Y)) ∨ AntitoneOn f' (Ioo X (X + Y)))
    (hbd : ∀ x ∈ Ioo X (X + Y), θ ≤ f' x - k ∧ f' x - k ≤ 1 - θ) :
    ‖∑ n ∈ Finset.Ioc ⌊X⌋ ⌊X + Y⌋, expTwoPiI (f n)‖ ≤ 2 / (π * θ) := by
  rcases le_or_gt Y 0 with hY | hY
  · have hfl : ⌊X + Y⌋ ≤ ⌊X⌋ := Int.floor_mono (by linarith)
    rw [Finset.Ioc_eq_empty (not_lt.2 hfl), Finset.sum_empty, norm_zero]
    positivity
  · have hθhalf : θ ≤ 1 / 2 := by
      have ⟨h1, h2⟩ := hbd (X + Y / 2) ⟨by linarith, by linarith⟩
      linarith
    exact (norm_sum_Ioc_expTwoPiI_le_cot hθ₀ (by linarith) hcont hderiv hmono hbd).trans
      (cot_pi_mul_div_two_le hθ₀ (by linarith))

/-! ### Hiary–Patel–Yang asymmetric `(U + V) / π` Kusmin–Landau inequalities -/

/-- **Asymmetric Kusmin–Landau `(U + V) / π` bound on `[a, b]`.** For `0 < U`, `0 < V`,
`1 / U + 1 / V ≤ 1`, if `f` is continuous on `[a, b]` with monotone or antitone derivative `f'` on
`(a, b)` satisfying `ℓ + 1 / U ≤ f' x ≤ ℓ + 1 - 1 / V`, then
`‖intervalExpSum f a b‖ ≤ (U + V) / π`. -/
theorem norm_intervalExpSum_le_add_div_pi {f f' : ℝ → ℝ} {a b U V : ℝ} {ℓ : ℤ}
    (hU : 0 < U) (hV : 0 < V) (hUV : 1 / U + 1 / V ≤ 1)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b) ∨ AntitoneOn f' (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, (ℓ : ℝ) + 1 / U ≤ f' x ∧ f' x ≤ (ℓ : ℝ) + 1 - 1 / V) :
    ‖intervalExpSum f a b‖ ≤ (U + V) / π := by
  have hα : 0 < 1 / U := by positivity
  have hβ : 0 < 1 / V := by positivity
  have hcot := norm_intervalExpSum_le_cot_of_hasDerivAt hα hβ hUV hcont hderiv hmono
    (k := ℓ) fun x hx ↦ by
      have ⟨h1, h2⟩ := hbd x hx
      constructor <;> linarith
  have hUcot : Real.cot (π * (1 / U) / 2) ≤ 2 * U / π := by
    have h := cot_pi_mul_div_two_le hα (by linarith)
    calc Real.cot (π * (1 / U) / 2) ≤ 2 / (π * (1 / U)) := h
      _ = 2 * U / π := by field_simp
  have hVcot : Real.cot (π * (1 / V) / 2) ≤ 2 * V / π := by
    have h := cot_pi_mul_div_two_le hβ (by linarith)
    calc Real.cot (π * (1 / V) / 2) ≤ 2 / (π * (1 / V)) := h
      _ = 2 * V / π := by field_simp
  calc ‖intervalExpSum f a b‖ ≤ (Real.cot (π * (1 / U) / 2) + Real.cot (π * (1 / V) / 2)) / 2 :=
        hcot
    _ ≤ (2 * U / π + 2 * V / π) / 2 := by linarith
    _ = (U + V) / π := by ring

/-- **Hiary–Patel–Yang asymmetric Kusmin–Landau inequality on `[a, b)`.** For integers `a, b : ℤ`
and `0 < U`, `0 < V`, if `f` is continuous on `[a, b)` with monotone or antitone derivative `f'` on
`(a, b)` satisfying `ℓ + 1 / U ≤ f' x ≤ ℓ + 1 - 1 / V`, then
`‖∑ n ∈ Finset.Ico a b, expTwoPiI (f n)‖ ≤ (U + V) / π`.

When `a < b`, the condition `1 / U + 1 / V ≤ 1` (hence `1 < U` and `1 < V`) is derived
automatically from evaluating the derivative bound inside `(a, b)`; when `b ≤ a` the sum is empty.
See Hiary–Patel–Yang (2024), Lemma 2.3. -/
theorem norm_sum_Ico_expTwoPiI_le_add_div_pi {f f' : ℝ → ℝ} {a b : ℤ} {U V : ℝ} {ℓ : ℤ}
    (hU : 0 < U) (hV : 0 < V)
    (hcont : ContinuousOn f (Ico (a : ℝ) b))
    (hderiv : ∀ x ∈ Ioo (a : ℝ) b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo (a : ℝ) b) ∨ AntitoneOn f' (Ioo (a : ℝ) b))
    (hbd : ∀ x ∈ Ioo (a : ℝ) b, (ℓ : ℝ) + 1 / U ≤ f' x ∧ f' x ≤ (ℓ : ℝ) + 1 - 1 / V) :
    ‖∑ n ∈ Finset.Ico a b, expTwoPiI (f n)‖ ≤ (U + V) / π := by
  rcases le_or_gt b a with hba | hab
  · rw [Finset.Ico_eq_empty (not_lt.2 hba), Finset.sum_empty, norm_zero]
    positivity
  · have habR : (a : ℝ) < b := by exact_mod_cast hab
    have hUV : 1 / U + 1 / V ≤ 1 := by
      have ⟨h1, h2⟩ := hbd (((a : ℝ) + b) / 2) ⟨by linarith, by linarith⟩
      linarith
    have hsum : ∑ n ∈ Finset.Ico a b, expTwoPiI (f n) = intervalExpSum f a (b - 1 : ℤ) := by
      rw [intervalExpSum_intCast]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    have hsub_cc : Icc (a : ℝ) ((b - 1 : ℤ) : ℝ) ⊆ Ico (a : ℝ) b :=
      fun x hx ↦ ⟨hx.1, hx.2.trans_lt (by push_cast; linarith)⟩
    have hsub_oo : Ioo (a : ℝ) ((b - 1 : ℤ) : ℝ) ⊆ Ioo (a : ℝ) b :=
      fun x hx ↦ ⟨hx.1, hx.2.trans_le (by push_cast; linarith)⟩
    rw [hsum]
    exact norm_intervalExpSum_le_add_div_pi hU hV hUV (hcont.mono hsub_cc)
      (fun x hx ↦ hderiv x (hsub_oo hx))
      (hmono.imp (fun h ↦ h.mono hsub_oo) (fun h ↦ h.mono hsub_oo))
      (fun x hx ↦ hbd x (hsub_oo hx))

end TauCeti
