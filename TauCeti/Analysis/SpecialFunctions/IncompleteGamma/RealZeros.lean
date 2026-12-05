/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Real zeros of Tricomi's function in its argument

For a real parameter `a`, this file locates the real zeros of the argument function
`x ↦ γ*(a, x)` of Tricomi's entire incomplete Gamma function (DLMF §8.13(i)).

For real `a` and `x`, `γ*(a, x)` is real. Its derivative is `∂ₓγ*(a, x) = −a γ*(a + 1, x)` and
the recurrence `γ*(a, x) = x γ*(a + 1, x) + e^{−x} / Γ(a + 1)` holds, so
`d/dx (|x|^a γ*(a, x)) = sign(x) |x|^{a−1} e^{−x} / Γ(a)` for `x ≠ 0`. For `a ∉ −ℕ` the function
`Γ(a) |x|^a γ*(a, x)` is therefore strictly increasing on `(0, ∞)` and strictly decreasing on
`(−∞, 0)`, and `γ*(a, ·)` has at most one zero on each half-line. The signs at the ends come from
the two series DLMF 8.7.1: `e^x γ*(a, x) = ∑ xᵏ / Γ(a + k + 1)` is eventually positive as
`x → ∞`, and `Γ(a) γ*(a, −y) = ∑ yᵏ / (k! (a + k))` is eventually positive as `y → ∞`; at `0`,
`γ*(a, 0) = 1 / Γ(a + 1)`.

## Main results

* `Complex.tricomiIncompleteGamma_ofReal_ne_zero_of_nonneg`: for real `a ≥ 0`, `γ*(a, x) ≠ 0`
  for every real `x`.
* `Complex.existsUnique_neg_tricomiIncompleteGamma_ofReal_eq_zero`: for real `a < 0` with
  `a ∉ −ℕ`, `γ*(a, ·)` has exactly one negative zero.
* `Complex.tricomiIncompleteGamma_ofReal_ne_zero_of_Gamma_neg`: if `Γ(a) < 0`, `γ*(a, ·)` has
  no positive zero.
* `Complex.existsUnique_pos_tricomiIncompleteGamma_ofReal_eq_zero`: for real `a < 0` with
  `Γ(a) > 0`, `γ*(a, ·)` has exactly one positive zero.
* `Complex.tricomiIncompleteGamma_real_zeros_of_odd_band`,
  `Complex.tricomiIncompleteGamma_real_zeros_of_even_band`: DLMF §8.13(i). For `n ≥ 1`, on
  `1 − 2n < a < 2 − 2n` there is exactly one negative zero and no positive one; on
  `−2n < a < 1 − 2n` there is exactly one negative and exactly one positive zero.
* `Complex.tricomiIncompleteGamma_negativeZero_lt_of_lt`: on `−1 < a < 0` the negative zero
  `x₋(a)` is strictly decreasing in `a`.
* `Complex.tricomiIncompleteGamma_negativeZero_mem_Ioo`: DLMF 8.13.1, `1 + 1/a < x₋(a) < ln |a|`
  for `−1 < a < 0`.

At a nonpositive integer `a = −n` the zeros are given directly by `γ*(−n, x) = xⁿ`
(`Complex.tricomiIncompleteGamma_neg_natCast`): for `n ≥ 1` the only zero is `x = 0`, of
multiplicity `n`.

The structure of the argument follows `DLMF/IncompleteGamma/Zeros.lean` of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), adapted to the Tau Ceti API.

## References

* NIST Digital Library of Mathematical Functions, §8.13(i), <https://dlmf.nist.gov/8.13>.
* K. S. Kölbig, *On the zeros of the incomplete gamma function*, Math. Comp. 26 (1972),
  751–755.
-/

public section

noncomputable section

open Filter Set
open scoped Nat

namespace Complex

/-! ### The real function `x ↦ γ*(a, x)` -/

/-- For real `a` and `x`, `γ*(a, x)` vanishes exactly when its real part does. -/
private theorem tricomi_eq_zero_iff_re (a x : ℝ) :
    tricomiIncompleteGamma a x = 0 ↔ (tricomiIncompleteGamma a x).re = 0 := by
  simp [Complex.ext_iff]

/-- The real form of the series DLMF 8.7.1: `γ*(a, x) = ∑ e^{−x} xᵏ / Γ(a + k + 1)`. -/
private theorem hasSum_re_tricomi (a x : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-x) * x ^ k / Real.Gamma (a + k + 1))
      (tricomiIncompleteGamma a x).re := by
  have h : HasSum (fun k : ℕ => ((Real.exp (-x) * x ^ k / Real.Gamma (a + k + 1) : ℝ) : ℂ))
      (tricomiIncompleteGamma a x) := by
    refine (hasSum_tricomiIncompleteGamma a x).congr_fun fun k => ?_
    simp [← Gamma_ofReal]
  simpa only [ofReal_re] using hasSum_re h

/-- The real form of the series DLMF 8.7.1 at `x = −y`, for `a ∉ −ℕ`:
`Γ(a) γ*(a, −y) = ∑ yᵏ / (k! (a + k))`. -/
private theorem hasSum_Gamma_mul_re_tricomi_neg {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n) (y : ℝ) :
    HasSum (fun k : ℕ => y ^ k / (k ! * (a + k)))
      (Real.Gamma a * (tricomiIncompleteGamma a (-y : ℝ)).re) := by
  simpa using hasSum_Gamma_mul_re_tricomiIncompleteGamma_ofReal ha (-y)

/-- The derivative of `x ↦ γ*(a, x)` on the real line: `−a γ*(a + 1, x)`. -/
private theorem hasDerivAt_re_tricomi (a x : ℝ) :
    HasDerivAt (fun y : ℝ => (tricomiIncompleteGamma a y).re)
      (-a * (tricomiIncompleteGamma (a + 1) x).re) x := by
  simpa using (hasDerivAt_tricomiIncompleteGamma a x).real_of_complex

/-- The parameter recurrence on the real line:
`γ*(a, x) − x γ*(a + 1, x) = e^{−x} / Γ(a + 1)`. -/
private theorem re_tricomi_sub_mul (a x : ℝ) :
    (tricomiIncompleteGamma a x).re - x * (tricomiIncompleteGamma (a + 1) x).re =
      Real.exp (-x) / Real.Gamma (a + 1) := by
  have h := congrArg re (tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a x)
  have hΓ : cexp (-x) / Gamma (a + 1) = ((Real.exp (-x) / Real.Gamma (a + 1) : ℝ) : ℂ) := by
    simp [← Gamma_ofReal]
  rw [hΓ, add_re, re_ofReal_mul, ofReal_re] at h
  linarith

/-- The value at `x = 0` on the real line: `γ*(a, 0) = 1 / Γ(a + 1)`. -/
private theorem re_tricomi_zero (a : ℝ) :
    (tricomiIncompleteGamma a (0 : ℝ)).re = (Real.Gamma (a + 1))⁻¹ := by
  rw [ofReal_zero, tricomiIncompleteGamma_zero_right, ← ofReal_one, ← ofReal_add, Gamma_ofReal,
    ← ofReal_inv, ofReal_re]

/-- `γ*(·, x)` is continuous in the argument on the real line. -/
private theorem continuous_re_tricomi (a : ℝ) :
    Continuous fun y : ℝ => (tricomiIncompleteGamma a y).re :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_re_tricomi a x).continuousAt

/-! ### Monotonicity of `Γ(a) |x|^a γ*(a, x)` on each half-line -/

/-- For `s x ≠ 0`, `d/dx ((s x)^a γ*(a, x)) = s (s x)^{a−1} e^{−x} / Γ(a)`. With `s = ±1` this
covers both half-lines. -/
private theorem hasDerivAt_rpow_mul_re_tricomi (a : ℝ) {s x : ℝ} (hsx : s * x ≠ 0) :
    HasDerivAt (fun y : ℝ => (s * y) ^ a * (tricomiIncompleteGamma a y).re)
      (s * (s * x) ^ (a - 1) * Real.exp (-x) * (Real.Gamma a)⁻¹) x := by
  have hpow : HasDerivAt (fun y : ℝ => (s * y) ^ a) (s * a * (s * x) ^ (a - 1)) x := by
    simpa using ((hasDerivAt_id x).const_mul s).rpow_const (p := a) (Or.inl hsx)
  refine (hpow.mul (hasDerivAt_re_tricomi a x)).congr_deriv ?_
  -- `Γ(a)⁻¹ = a Γ(a + 1)⁻¹`, also at the poles, where both sides vanish
  have hΓ : (Real.Gamma a)⁻¹ = a * (Real.Gamma (a + 1))⁻¹ := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [Real.Gamma_add_one ha, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hrpow : (s * x) ^ a = s * x * (s * x) ^ (a - 1) := by
    rw [Real.rpow_sub_one hsx, mul_div_cancel₀ _ hsx]
  have hrec := re_tricomi_sub_mul a x
  rw [div_eq_mul_inv] at hrec
  rw [hΓ, hrpow]
  linear_combination (a * s * (s * x) ^ (a - 1)) * hrec

/-- For `a ∉ −ℕ`, `x ↦ Γ(a) x^a γ*(a, x)` is strictly increasing on `(0, ∞)`. -/
private theorem strictMonoOn_Gamma_mul_rpow_mul_re_tricomi {a : ℝ} (ha : Real.Gamma a ≠ 0) :
    StrictMonoOn (fun y : ℝ => Real.Gamma a * (y ^ a * (tricomiIncompleteGamma a y).re))
      (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
      (fun y : ℝ => Real.Gamma a * (y ^ a * (tricomiIncompleteGamma a y).re))
      (x ^ (a - 1) * Real.exp (-x)) x := fun x (hx : 0 < x) => by
    have h := (hasDerivAt_rpow_mul_re_tricomi a (s := 1) (by simpa using hx.ne')).const_mul
      (Real.Gamma a)
    simp only [one_mul] at h
    exact h.congr_deriv (by field_simp)
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => x ^ (a - 1) * Real.exp (-x))
    (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
  · rw [interior_Ioi] at hx ⊢
    exact (hd x hx).hasDerivWithinAt
  · rw [interior_Ioi] at hx
    exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)

/-- For `a ∉ −ℕ`, `x ↦ Γ(a) (−x)^a γ*(a, x)` is strictly decreasing on `(−∞, 0)`. -/
private theorem strictAntiOn_Gamma_mul_rpow_mul_re_tricomi {a : ℝ} (ha : Real.Gamma a ≠ 0) :
    StrictAntiOn (fun y : ℝ => Real.Gamma a * ((-y) ^ a * (tricomiIncompleteGamma a y).re))
      (Iio 0) := by
  have hd : ∀ x ∈ Iio (0 : ℝ), HasDerivAt
      (fun y : ℝ => Real.Gamma a * ((-y) ^ a * (tricomiIncompleteGamma a y).re))
      (-((-x) ^ (a - 1) * Real.exp (-x))) x := fun x (hx : x < 0) => by
    have h := (hasDerivAt_rpow_mul_re_tricomi a (s := -1) (by simpa using hx.ne)).const_mul
      (Real.Gamma a)
    simp only [neg_one_mul] at h
    exact h.congr_deriv (by field_simp)
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => -((-x) ^ (a - 1) * Real.exp (-x)))
    (convex_Iio 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
  · rw [interior_Iio] at hx ⊢
    exact (hd x hx).hasDerivWithinAt
  · rw [interior_Iio] at hx
    exact neg_neg_of_pos (mul_pos (Real.rpow_pos_of_pos (neg_pos.2 hx) _) (Real.exp_pos _))

/-- A real zero `x₀` of `γ*(a, ·)` lies to the right of every `p < 0` with
`Γ(a) γ*(a, p) > 0`. -/
private theorem lt_of_Gamma_mul_re_tricomi_pos {a p x₀ : ℝ} (hp : p < 0)
    (h₀ : (tricomiIncompleteGamma a x₀).re = 0)
    (hpos : 0 < Real.Gamma a * (tricomiIncompleteGamma a p).re) : p < x₀ := by
  rcases le_or_gt 0 x₀ with hx₀ | hx₀
  · linarith
  have ha : Real.Gamma a ≠ 0 := left_ne_zero_of_mul hpos.ne'
  refine (strictAntiOn_Gamma_mul_rpow_mul_re_tricomi ha).lt_iff_gt hx₀ hp |>.1 ?_
  have := Real.rpow_pos_of_pos (neg_pos.2 hp) a
  simp only [h₀, mul_zero]
  nlinarith

/-- A negative zero `x₀` of `γ*(a, ·)` lies to the left of every `p < 0` with
`Γ(a) γ*(a, p) < 0`. -/
private theorem lt_of_Gamma_mul_re_tricomi_neg {a p x₀ : ℝ} (hp : p < 0) (hx₀ : x₀ < 0)
    (h₀ : (tricomiIncompleteGamma a x₀).re = 0)
    (hneg : Real.Gamma a * (tricomiIncompleteGamma a p).re < 0) : x₀ < p := by
  have ha : Real.Gamma a ≠ 0 := left_ne_zero_of_mul hneg.ne
  refine (strictAntiOn_Gamma_mul_rpow_mul_re_tricomi ha).lt_iff_gt hp hx₀ |>.1 ?_
  have := Real.rpow_pos_of_pos (neg_pos.2 hp) a
  simp only [h₀, mul_zero]
  nlinarith

/-! ### Signs at `±∞` -/

/-- For every real `a`, `γ*(a, x) > 0` for all large `x`. -/
theorem eventually_re_tricomiIncompleteGamma_pos_atTop (a : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 < (tricomiIncompleteGamma a x).re := by
  have hm : ∀ k : ℕ, ⌈|a|⌉₊ ≤ k → 0 < a + k + 1 := fun k hk => by
    have h₁ : (⌈|a|⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith [Nat.le_ceil |a|, neg_abs_le a]
  have h := TauCeti.eventually_pos_of_hasSum_mul_pow (m := ⌈|a|⌉₊)
    (c := fun k => (Real.Gamma (a + k + 1))⁻¹)
    (S := fun x => Real.exp x * (tricomiIncompleteGamma a x).re)
    (fun k hk => (inv_pos.2 (Real.Gamma_pos_of_pos (hm k hk))).le)
    (inv_pos.2 (Real.Gamma_pos_of_pos (hm _ le_rfl))) (Eventually.of_forall fun x => ?_)
  · filter_upwards [h] with x hx
    exact pos_of_mul_pos_right hx (Real.exp_pos x).le
  · refine ((hasSum_re_tricomi a x).mul_left (Real.exp x)).congr_fun fun k => ?_
    rw [← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
      div_eq_inv_mul]

/-- For real `a ∉ −ℕ`, `Γ(a) γ*(a, x) > 0` for all sufficiently negative `x`. -/
theorem eventually_Gamma_mul_re_tricomiIncompleteGamma_pos_atBot {a : ℝ}
    (ha : ∀ n : ℕ, a ≠ -n) :
    ∀ᶠ x : ℝ in atBot, 0 < Real.Gamma a * (tricomiIncompleteGamma a x).re := by
  have hm : ∀ k : ℕ, ⌈|a|⌉₊ + 1 ≤ k → 0 < a + k := fun k hk => by
    have h₁ : ((⌈|a|⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h₁
    linarith [Nat.le_ceil |a|, neg_abs_le a]
  have h := TauCeti.eventually_pos_of_hasSum_mul_pow (m := ⌈|a|⌉₊ + 1)
    (c := fun k => ((k ! : ℝ) * (a + k))⁻¹)
    (S := fun y => Real.Gamma a * (tricomiIncompleteGamma a (-y : ℝ)).re)
    (fun k hk => (inv_pos.2 (mul_pos (by positivity) (hm k hk))).le)
    (inv_pos.2 (mul_pos (by positivity) (hm _ le_rfl)))
    (Eventually.of_forall fun y => (hasSum_Gamma_mul_re_tricomi_neg ha y).congr_fun fun k => by
      rw [div_eq_inv_mul])
  filter_upwards [tendsto_neg_atBot_atTop.eventually h] with x hx
  simpa using hx

/-! ### Real zeros for `a ≥ 0` -/

/-- For real `a ≥ 0`, Tricomi's function `γ*(a, x)` does not vanish at any real `x`
(DLMF §8.13(i)). -/
theorem tricomiIncompleteGamma_ofReal_ne_zero_of_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    tricomiIncompleteGamma a x ≠ 0 := by
  rw [Ne, tricomi_eq_zero_iff_re]
  have hΓ : ∀ k : ℕ, 0 < Real.Gamma (a + k + 1) := fun k =>
    Real.Gamma_pos_of_pos (by positivity)
  rcases le_or_gt 0 x with hx | hx
  · -- all terms of `∑ e^{−x} xᵏ / Γ(a + k + 1)` are nonnegative, the first positive
    refine (lt_of_lt_of_le ?_ (le_hasSum (hasSum_re_tricomi a x) 0 fun k _ => by
      have := hΓ k; positivity)).ne'
    have := hΓ 0
    simpa using div_pos (Real.exp_pos (-x)) this
  rcases ha.eq_or_lt with rfl | ha
  · simp
  -- all terms of `∑ (−x)ᵏ / (k! (a + k)) = Γ(a) γ*(a, x)` are positive
  have hs := hasSum_Gamma_mul_re_tricomi_neg (a := a)
    (fun n h => by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]) (-x)
  rw [neg_neg] at hs
  have h0 : (0 : ℝ) < (-x) ^ 0 / ((0 ! : ℝ) * (a + (0 : ℕ))) := by simpa using ha
  have hpos := lt_of_lt_of_le h0 (le_hasSum hs 0 fun k _ => by
    have := neg_pos.2 hx; positivity)
  exact (pos_of_mul_pos_right hpos (Real.Gamma_pos_of_pos ha).le).ne'

/-! ### Real zeros for `a < 0` -/

/-- For real `a < 0` with `a ∉ −ℕ`, Tricomi's function `γ*(a, ·)` has exactly one negative real
zero (DLMF §8.13(i)). -/
theorem existsUnique_neg_tricomiIncompleteGamma_ofReal_eq_zero {a : ℝ} (ha : a < 0)
    (ha' : ∀ n : ℕ, a ≠ -n) : ∃! x : ℝ, x < 0 ∧ tricomiIncompleteGamma a x = 0 := by
  have hΓ : Real.Gamma a ≠ 0 := fun h =>
    let ⟨n, hn⟩ := (Real.Gamma_eq_zero_iff a).1 h; ha' n hn
  simp only [tricomi_eq_zero_iff_re]
  -- `Γ(a) γ*(a, 0) = Γ(a) / Γ(a + 1) = 1 / a < 0`
  have h0 : Real.Gamma a * (tricomiIncompleteGamma a (0 : ℝ)).re < 0 := by
    rw [re_tricomi_zero, Real.Gamma_add_one ha.ne, mul_inv, ← mul_assoc, mul_comm (Real.Gamma a),
      mul_assoc, mul_inv_cancel₀ hΓ, mul_one]
    exact inv_lt_zero.2 ha
  obtain ⟨X, hX, hX0⟩ :=
    ((eventually_Gamma_mul_re_tricomiIncompleteGamma_pos_atBot ha').and
      (eventually_lt_atBot 0)).exists
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hX0.le
    ((continuous_re_tricomi a).const_mul (Real.Gamma a)).continuousOn ⟨h0, hX⟩
  have hx0' : (tricomiIncompleteGamma a x).re = 0 :=
    (mul_eq_zero.1 hx0).resolve_left hΓ
  refine ⟨x, ⟨hx.2, hx0'⟩, fun y ⟨hy, hy0⟩ =>
    (strictAntiOn_Gamma_mul_rpow_mul_re_tricomi hΓ).injOn hy hx.2 ?_⟩
  simp only [hy0, hx0', mul_zero]

/-- If `Γ(a) < 0` (that is, `−(2n + 1) < a < −2n` for some `n : ℕ`), Tricomi's function
`γ*(a, ·)` has no positive real zero. -/
theorem tricomiIncompleteGamma_ofReal_ne_zero_of_Gamma_neg {a : ℝ} (ha : Real.Gamma a < 0)
    {x : ℝ} (hx : 0 < x) : tricomiIncompleteGamma a x ≠ 0 := by
  rw [Ne, tricomi_eq_zero_iff_re]
  intro h0
  obtain ⟨Y, hY, hxY⟩ :=
    ((eventually_re_tricomiIncompleteGamma_pos_atTop a).and (eventually_gt_atTop x)).exists
  have hm := strictMonoOn_Gamma_mul_rpow_mul_re_tricomi ha.ne hx (hx.trans hxY) hxY
  simp only [h0, mul_zero] at hm
  have := mul_pos (Real.rpow_pos_of_pos (hx.trans hxY) a) hY
  nlinarith

/-- For real `a < 0` with `Γ(a) > 0` (that is, `−2n < a < −2n + 1` for some `n ≥ 1`), Tricomi's
function `γ*(a, ·)` has exactly one positive real zero. -/
theorem existsUnique_pos_tricomiIncompleteGamma_ofReal_eq_zero {a : ℝ} (ha : a < 0)
    (hΓ : 0 < Real.Gamma a) : ∃! x : ℝ, 0 < x ∧ tricomiIncompleteGamma a x = 0 := by
  simp only [tricomi_eq_zero_iff_re]
  have h0 : (tricomiIncompleteGamma a (0 : ℝ)).re < 0 := by
    rw [re_tricomi_zero, Real.Gamma_add_one ha.ne, inv_lt_zero]
    exact mul_neg_of_neg_of_pos ha hΓ
  obtain ⟨Y, hY, hY0⟩ :=
    ((eventually_re_tricomiIncompleteGamma_pos_atTop a).and (eventually_gt_atTop 0)).exists
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hY0.le (continuous_re_tricomi a).continuousOn
    ⟨h0, hY⟩
  refine ⟨x, ⟨hx.1, hx0⟩, fun y ⟨hy, hy0⟩ =>
    (strictMonoOn_Gamma_mul_rpow_mul_re_tricomi hΓ.ne').injOn hy hx.1 ?_⟩
  simp only [hy0, hx0, mul_zero]

/-- **DLMF §8.13(i)** for `1 − 2n < a < 2 − 2n`, `n ≥ 1`: Tricomi's function `γ*(a, ·)` has
exactly one negative real zero and no positive one. -/
theorem tricomiIncompleteGamma_real_zeros_of_odd_band {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha₁ : 1 - 2 * (n : ℝ) < a) (ha₂ : a < 2 - 2 * (n : ℝ)) :
    (∃! x : ℝ, x < 0 ∧ tricomiIncompleteGamma a x = 0) ∧
      ∀ x : ℝ, 0 < x → tricomiIncompleteGamma a x ≠ 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓ : Real.Gamma a < 0 := Real.Gamma_neg_of_mem_Ioo (n := n - 1)
    (by rw [Nat.cast_sub hn, Nat.cast_one]; constructor <;> linarith)
  refine ⟨existsUnique_neg_tricomiIncompleteGamma_ofReal_eq_zero (by linarith) fun m h => ?_,
    fun x hx => tricomiIncompleteGamma_ofReal_ne_zero_of_Gamma_neg hΓ hx⟩
  exact hΓ.ne ((Real.Gamma_eq_zero_iff a).2 ⟨m, h⟩)

/-- **DLMF §8.13(i)** for `−2n < a < 1 − 2n`, `n ≥ 1`: Tricomi's function `γ*(a, ·)` has
exactly one negative and exactly one positive real zero. -/
theorem tricomiIncompleteGamma_real_zeros_of_even_band {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha₁ : -2 * (n : ℝ) < a) (ha₂ : a < 1 - 2 * (n : ℝ)) :
    (∃! x : ℝ, x < 0 ∧ tricomiIncompleteGamma a x = 0) ∧
      ∃! x : ℝ, 0 < x ∧ tricomiIncompleteGamma a x = 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓ : 0 < Real.Gamma a := Real.Gamma_pos_of_mem_Ioo ⟨ha₁, by linarith⟩
  refine ⟨existsUnique_neg_tricomiIncompleteGamma_ofReal_eq_zero (by linarith) fun m h => ?_,
    existsUnique_pos_tricomiIncompleteGamma_ofReal_eq_zero (by linarith) hΓ⟩
  exact hΓ.ne' ((Real.Gamma_eq_zero_iff a).2 ⟨m, h⟩)

/-! ### The negative zero for `−1 < a < 0` -/

/-- For `a > −1`, a real zero `x` of `γ*(a, ·)` forces `a < 0` (by
`tricomiIncompleteGamma_ofReal_ne_zero_of_nonneg`), so that `Γ(a) < 0`, and `x < 0`: there is no
positive zero since `Γ(a) < 0`, and `γ*(a, 0) = 1 / Γ(a + 1) > 0`. -/
private theorem neg_of_re_tricomi_eq_zero {a x : ℝ} (ha : -1 < a)
    (h : (tricomiIncompleteGamma a x).re = 0) : a < 0 ∧ Real.Gamma a < 0 ∧ x < 0 := by
  have ha₀ : a < 0 := lt_of_not_ge fun h' =>
    tricomiIncompleteGamma_ofReal_ne_zero_of_nonneg h' x ((tricomi_eq_zero_iff_re a x).2 h)
  have hΓ : Real.Gamma a < 0 :=
    Real.Gamma_neg_of_mem_Ioo (n := 0) (by constructor <;> simp <;> linarith)
  refine ⟨ha₀, hΓ, lt_of_not_ge fun hx => ?_⟩
  rcases hx.eq_or_lt with rfl | hx
  · rw [re_tricomi_zero] at h
    exact (inv_pos.2 (Real.Gamma_pos_of_pos (by linarith))).ne' h
  · exact tricomiIncompleteGamma_ofReal_ne_zero_of_Gamma_neg hΓ hx
      ((tricomi_eq_zero_iff_re a x).2 h)

/-- On `−1 < a < 0`, the negative zero `x₋(a)` of `γ*(a, ·)` is strictly decreasing in `a`
(DLMF §8.13(i)): if `−1 < a < b` and `x`, `y` are real zeros of `γ*(a, ·)` and `γ*(b, ·)`, then
`y < x`. Such zeros exist only for `b < 0`, and they are then the negative zeros. -/
theorem tricomiIncompleteGamma_negativeZero_lt_of_lt {a b x y : ℝ} (ha : -1 < a) (hab : a < b)
    (hxa : tricomiIncompleteGamma a x = 0) (hyb : tricomiIncompleteGamma b y = 0) : y < x := by
  rw [tricomi_eq_zero_iff_re] at hxa hyb
  obtain ⟨-, -, hx⟩ := neg_of_re_tricomi_eq_zero ha hxa
  obtain ⟨hb, -, hy⟩ := neg_of_re_tricomi_eq_zero (ha.trans hab) hyb
  have hnat : ∀ c : ℝ, -1 < c → c < 0 → ∀ n : ℕ, c ≠ -n := fun c hc₁ hc₂ =>
    Real.ne_neg_natCast_of_mem_Ioo (k := 0) (by constructor <;> simp <;> linarith)
  refine lt_of_Gamma_mul_re_tricomi_neg hx hy hyb ?_
  -- termwise, `∑ (−x)ᵏ / (k! (b + k)) < ∑ (−x)ᵏ / (k! (a + k)) = Γ(a) γ*(a, x) = 0`
  have hsa := hasSum_Gamma_mul_re_tricomi_neg (hnat a ha (hab.trans hb)) (-x)
  have hsb := hasSum_Gamma_mul_re_tricomi_neg (hnat b (ha.trans hab) hb) (-x)
  rw [neg_neg] at hsa hsb
  rw [hxa, mul_zero] at hsa
  have h0 : (-x) ^ 0 / ((0 ! : ℝ) * (b + (0 : ℕ))) < (-x) ^ 0 / ((0 ! : ℝ) * (a + (0 : ℕ))) := by
    simpa using (inv_lt_inv_of_neg hb (hab.trans hb)).2 hab
  refine hasSum_lt (fun k => ?_) h0 hsb hsa
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h0.le
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have := pow_pos (neg_pos.2 hx) k
  have : 0 < a + k := by linarith
  gcongr

/-- The lower bound of DLMF 8.13.1: for `a > −1`, a real zero `x` of `γ*(a, ·)` satisfies
`1 + 1/a < x`. -/
private theorem one_add_inv_lt_of_tricomi_eq_zero {a x : ℝ} (ha₁ : -1 < a)
    (hxa : tricomiIncompleteGamma a x = 0) : 1 + a⁻¹ < x := by
  rw [tricomi_eq_zero_iff_re] at hxa
  obtain ⟨ha₂, -, -⟩ := neg_of_re_tricomi_eq_zero ha₁ hxa
  have hnat : ∀ n : ℕ, a ≠ -n :=
    Real.ne_neg_natCast_of_mem_Ioo (k := 0) (by constructor <;> simp <;> linarith)
  have h1a : 0 < 1 + a := by linarith
  have ha0 : a ≠ 0 := ha₂.ne
  have hS := hasSum_Gamma_mul_re_tricomi_neg hnat
  -- at `y = (1 + a) / (−a)` the first two terms of `∑ yᵏ / (k! (a + k))` cancel
  set y := (1 + a) / -a with hy_def
  have hy : 0 < y := div_pos h1a (neg_pos.2 ha₂)
  have hpt : -y = 1 + a⁻¹ := by
    rw [hy_def]
    field_simp
    ring
  refine hpt ▸ lt_of_Gamma_mul_re_tricomi_pos (by linarith) hxa ?_
  have ht := (hasSum_nat_add_iff' 2).2 (hS y)
  have h01 : ∑ k ∈ Finset.range 2, y ^ k / ((k ! : ℝ) * (a + k)) = 0 := by
    have ha1 : a + 1 ≠ 0 := by linarith
    norm_num [Finset.sum_range_succ, hy_def]
    field_simp
    ring
  rw [h01, sub_zero] at ht
  refine lt_of_lt_of_le ?_ (le_hasSum ht 0 fun k _ => ?_)
  · have : 0 < a + ((0 + 2 : ℕ) : ℝ) := by push_cast; linarith
    positivity
  · have : 0 < a + ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    positivity

/-- The upper bound of DLMF 8.13.1: for `a > −1`, a real zero `x` of `γ*(a, ·)` satisfies
`x < ln |a|`. -/
private theorem lt_log_abs_of_tricomi_eq_zero {a x : ℝ} (ha₁ : -1 < a)
    (hxa : tricomiIncompleteGamma a x = 0) : x < Real.log |a| := by
  rw [tricomi_eq_zero_iff_re] at hxa
  obtain ⟨ha₂, -, hx⟩ := neg_of_re_tricomi_eq_zero ha₁ hxa
  have hnat : ∀ n : ℕ, a ≠ -n :=
    Real.ne_neg_natCast_of_mem_Ioo (k := 0) (by constructor <;> simp <;> linarith)
  have h1a : 0 < 1 + a := by linarith
  have ha0 : a ≠ 0 := ha₂.ne
  have h1a' : 1 + a ≠ 0 := h1a.ne'
  have hS := hasSum_Gamma_mul_re_tricomi_neg hnat
  -- at `y = −ln(−a)`, where `eʸ = −1/a`, compare termwise with `(eʸ − 1) / (1 + a) = −1/a`
  set y := -Real.log (-a) with hy_def
  have hy : 0 < y := neg_pos.2 (Real.log_neg (neg_pos.2 ha₂) (by linarith))
  have hey : Real.exp y = -a⁻¹ := by
    rw [hy_def, Real.exp_neg, Real.exp_log (neg_pos.2 ha₂), inv_neg]
  have hpt : -y = Real.log |a| := by rw [hy_def, neg_neg, abs_of_neg ha₂]
  refine hpt ▸ lt_of_Gamma_mul_re_tricomi_neg (by linarith) hx hxa ?_
  have hexp : HasSum (fun k : ℕ => y ^ k / k !) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hb : HasSum (fun k : ℕ => (1 + a)⁻¹ * (y ^ k / k !) +
      if k = 0 then a⁻¹ - (1 + a)⁻¹ else 0) 0 := by
    convert (hexp.mul_left (1 + a)⁻¹).add (hasSum_ite_eq 0 (a⁻¹ - (1 + a)⁻¹)) using 1
    rw [hey]
    field_simp
    ring
  refine hasSum_lt (i := 2) (fun k => ?_) ?_ (hS y) hb
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [hk.ne', ↓reduceIte, add_zero]
    rw [← div_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h1a (by linarith)) (by positivity)
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, add_zero]
    rw [← div_div, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_right (inv_strictAnti₀ h1a (by push_cast; linarith))
      (by positivity)

/-- **DLMF 8.13.1**: for `−1 < a < 0`, the negative zero `x₋(a)` of `γ*(a, ·)` satisfies
`1 + 1/a < x₋(a) < ln |a|`. For `a > −1` every real zero of `γ*(a, ·)` is of this kind: there
is none for `a ≥ 0`. -/
theorem tricomiIncompleteGamma_negativeZero_mem_Ioo {a x : ℝ} (ha₁ : -1 < a)
    (hxa : tricomiIncompleteGamma a x = 0) : x ∈ Ioo (1 + a⁻¹) (Real.log |a|) :=
  ⟨one_add_inv_lt_of_tricomi_eq_zero ha₁ hxa, lt_log_abs_of_tricomi_eq_zero ha₁ hxa⟩

end Complex
