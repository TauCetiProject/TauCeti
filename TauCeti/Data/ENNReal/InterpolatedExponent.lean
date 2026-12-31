/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Order.Interval.Set.UnorderedInterval
import TauCeti.Basic.ENNReal.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Interpolated exponents in `ℝ≥0∞`

For exponents `s₀, s₁ ∈ (0, ∞]` and `0 ≤ θ ≤ 1`, the interpolated exponent `s` is defined by
`1 / s = (1 - θ) / s₀ + θ / s₁`, written `s⁻¹ = ofReal (1 - θ) * s₀⁻¹ + ofReal θ * s₁⁻¹`. This is
the exponent relation of complex and real interpolation of `Lᵖ` spaces (Riesz–Thorin,
Marcinkiewicz). This file records its elementary arithmetic.

## Main declarations

* `TauCeti.ofReal_one_sub_mul_add_ofReal_mul`: `(1 - θ) x + θ x = x`, so a constant exponent is
  its own interpolated exponent.
* `TauCeti.inv_eq_ofReal_of_inv_eq`: `1 / s` is the real convex combination of `1 / s₀` and
  `1 / s₁`.
* `TauCeti.inv_toReal_eq_of_inv_eq`: the same relation between the real exponents, and
  `TauCeti.inv_eq_of_inv_toReal_eq` its converse for nonzero exponents.
* `TauCeti.exists_inv_eq_ofReal_mul_inv_of_inv_eq`: for `s < ∞`, `1 / s₀ = r(0) / s` and
  `1 / s₁ = r(1) / s` for an affine `r ≥ 0` on `[0, 1]` with `r(θ) = 1`.
* `TauCeti.mem_uIcc_of_inv_eq`: `s` lies between `s₀` and `s₁`.
* `TauCeti.mem_Icc_and_inv_eq_of_le_of_le`: conversely, every `s₀ ≤ s ≤ s₁` with `s₀ ≠ 0` is
  interpolated with the explicit parameter `θ = (1 / s₀ - 1 / s) / (1 / s₀ - 1 / s₁) ∈ [0, 1]`,
  and `TauCeti.exists_inv_eq_of_mem_Ioo` gives `0 < θ < 1` for `s` strictly between `s₀` and
  `s₁`.
* `TauCeti.eq_top_iff_of_inv_eq`: for `0 < θ < 1`, `s = ∞` exactly when `s₀ = s₁ = ∞`; the
  forward implication is given as the disjunction `s ≠ ∞ ∨ s₀ = ∞ ∧ s₁ = ∞` in
  `TauCeti.ne_top_or_eq_top_of_inv_eq`. So `s` is finite when
  `s₀` is (`TauCeti.ne_top_of_inv_eq`), and then, for nonzero endpoints, has positive
  real part (`TauCeti.toReal_pos_of_inv_eq`).
* `TauCeti.one_sub_mul_toReal_div_add_mul_toReal_div_eq_one`: for finite `s`, the ratios
  `s / s₀` and `s / s₁` average to one, `(1 - θ) (s / s₀) + θ (s / s₁) = 1`;
  `TauCeti.exists_nonneg_mul_ofReal_eq_of_inv_eq` gives, for `0 < θ < 1` and also for `s = ∞`,
  ratios `r₀, r₁ ≥ 0` that average to one and satisfy `sⱼ rⱼ = s` whenever `rⱼ ≠ 0`, where `rⱼ = 0`
  only for `sⱼ = ∞`.
* `TauCeti.mem_Icc_and_ne_top_of_inv_eq`: for `s₀ ≤ s₁`, `s₀ < ∞` and `0 < θ < 1`, `s` lies in
  `[s₀, s₁]` and is finite.
* `TauCeti.eq_ofReal_toReal_div_of_inv_eq_mul_inv`: for `s₁ = ∞`, `θ < 1` and `s₀ < ∞`, the
  interpolated exponent is `s = s₀ / (1 - θ)`.
* `TauCeti.exists_mul_ofReal_eq_of_inv_eq`: for `0 < θ < 1` and finite nonzero `s₀`, `s₁`, the
  ratios `r₀ = s / s₀` and `r₁ = s / s₁` are positive reals with `(1 - θ) r₀ + θ r₁ = 1`.
* `TauCeti.one_le_of_inv_eq`: interpolating exponents in `[1, ∞]` stays in `[1, ∞]`, and
  `TauCeti.one_le_toReal_of_inv_eq` its real form `1 ≤ s.toReal` when `0 < θ < 1` and `s₀` or `s₁`
  is finite.
* `TauCeti.inv_conjExponent_eq_of_inv_eq`: for exponents in `[1, ∞]`, the conjugate exponents
  interpolate in the same way.
* `TauCeti.exists_slope_of_inv_eq`: for `0 < θ < 1`, the exponents `(1 - t) / s₀ + t / s₁` along
  `0 ≤ t ≤ 1` are `(1 + (t - θ) κ) / s` for a fixed slope `κ`, with nonnegative factor.
* `TauCeti.exists_inv_eq_of_inv_lt_inv_add`: a finite exponent `q ≥ 1` with `p ≤ q` and
  `1/p - 1/q < ν` is interpolated, with `θ < 1`, between `p` and a finite `s ≥ 1` with
  `1/p - 1/s < ν`.
* `TauCeti.exists_inv_eq_and_mem_Icc_two_of_two_lt`: for `2 < p` and `0 < θ < 1`, the exponent
  `q` with `1/q = θ/2 + (1 - θ)/p` lies in `[2, p]`, with `1/q - 1/p = θ (1/2 - 1/p) < θ`.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {s₀ s₁ s : ℝ≥0∞} {θ : ℝ}

/-- For `0 ≤ θ ≤ 1`, the convex combination `(1 - θ) x + θ x` of `x ∈ ℝ≥0∞` with itself is `x`.
At `x = p⁻¹` this says that a constant exponent `p` is its own interpolated exponent. -/
theorem ofReal_one_sub_mul_add_ofReal_mul (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ≥0∞) :
    ENNReal.ofReal (1 - θ) * x + ENNReal.ofReal θ * x = x := by
  rw [← add_mul, ofReal_sub_add_ofReal hθ.1 hθ.2, ENNReal.ofReal_one, one_mul]

/-- An interpolated exponent `1 / s = (1 - θ) / s₀ + θ / s₁` is the reciprocal of a real number in
the closed interval between the reciprocals of the endpoints. -/
theorem inv_eq_ofReal_of_inv_eq (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    s⁻¹ = ENNReal.ofReal ((1 - θ) * (s₀⁻¹).toReal + θ * (s₁⁻¹).toReal) := by
  have h₀ : s₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₀
  have h₁ : s₁⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₁
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  rw [ENNReal.ofReal_add (mul_nonneg hθ1 ENNReal.toReal_nonneg)
    (mul_nonneg hθ.1 ENNReal.toReal_nonneg), ENNReal.ofReal_mul hθ1, ENNReal.ofReal_mul hθ.1,
    ENNReal.ofReal_toReal h₀, ENNReal.ofReal_toReal h₁, hs]

/-- An interpolated exponent `1 / s = (1 - θ) / s₀ + θ / s₁` satisfies the same relation between
the real exponents `s.toReal`, `s₀.toReal` and `s₁.toReal`, with `∞` read as `0`. -/
theorem inv_toReal_eq_of_inv_eq (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    s.toReal⁻¹ = (1 - θ) * s₀.toReal⁻¹ + θ * s₁.toReal⁻¹ := by
  have h := congrArg ENNReal.toReal (inv_eq_ofReal_of_inv_eq hs₀ hs₁ hθ hs)
  have h1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  have h2 : 0 ≤ θ := hθ.1
  rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_inv] at h

/-- Conversely to `TauCeti.inv_toReal_eq_of_inv_eq`, nonzero exponents whose real exponents
satisfy `1 / s = (1 - θ) / s₀ + θ / s₁`, with `∞` read as `0`, satisfy the same relation in
`ℝ≥0∞`. -/
theorem inv_eq_of_inv_toReal_eq (hs : s ≠ 0) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (h : s.toReal⁻¹ = (1 - θ) * s₀.toReal⁻¹ + θ * s₁.toReal⁻¹) :
    s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹ := by
  have hinv (x : ℝ≥0∞) (hx : x ≠ 0) : x⁻¹ = ENNReal.ofReal x.toReal⁻¹ := by
    rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hx)]
  have h1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  rw [hinv s hs, hinv s₀ hs₀, hinv s₁ hs₁, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hθ.1,
    ← ENNReal.ofReal_add (mul_nonneg h1 (inv_nonneg.2 ENNReal.toReal_nonneg))
      (mul_nonneg hθ.1 (inv_nonneg.2 ENNReal.toReal_nonneg)), h]

/-- For a finite interpolated exponent `1 / s = (1 - θ) / s₀ + θ / s₁`, there is a slope `k` with
`1 / s₀ = (1 - θ k) / s` and `1 / s₁ = (1 + (1 - θ) k) / s`, both factors nonnegative. These are
the exponents on the boundary lines of the analytic family `|f| ^ ((z - θ) k) f`, equal to `f ∈ Lˢ`
at `z = θ`, used in complex interpolation. -/
theorem exists_inv_eq_ofReal_mul_inv_of_inv_eq (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hs_top : s ≠ ∞)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    ∃ k : ℝ, 0 ≤ 1 - θ * k ∧ 0 ≤ 1 + (1 - θ) * k ∧
      s₀⁻¹ = ENNReal.ofReal (1 - θ * k) * s⁻¹ ∧ s₁⁻¹ = ENNReal.ofReal (1 + (1 - θ) * k) * s⁻¹ := by
  have hs' := inv_eq_ofReal_of_inv_eq hs₀ hs₁ hθ hs
  have hs_inv : s⁻¹ ≠ ∞ := hs' ▸ ENNReal.ofReal_ne_top
  -- with `a₀ = 1 / s₀`, `a₁ = 1 / s₁` and `a = 1 / s = (1 - θ) a₀ + θ a₁ > 0`, take
  -- `k = (a₁ - a₀) / a`, so that `1 - θ k = a₀ / a` and `1 + (1 - θ) k = a₁ / a`
  set a := (s⁻¹).toReal with ha_def
  have ha₀ : 0 ≤ (s₀⁻¹).toReal := ENNReal.toReal_nonneg
  have ha₁ : 0 ≤ (s₁⁻¹).toReal := ENNReal.toReal_nonneg
  have ha : a = (1 - θ) * (s₀⁻¹).toReal + θ * (s₁⁻¹).toReal := by
    rw [ha_def, hs', ENNReal.toReal_ofReal (by nlinarith [hθ.1, hθ.2])]
  have hapos : 0 < a := ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hs_top) hs_inv
  have hq (q : ℝ≥0∞) (hq0 : q ≠ 0) : q⁻¹ = ENNReal.ofReal ((q⁻¹).toReal / a) * s⁻¹ := by
    rw [← ENNReal.ofReal_toReal hs_inv, ← ENNReal.ofReal_mul (by positivity),
      div_mul_cancel₀ _ hapos.ne', ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hq0)]
  have hr₀ : 1 - θ * (((s₁⁻¹).toReal - (s₀⁻¹).toReal) / a) = (s₀⁻¹).toReal / a := by
    field_simp
    linarith
  have hr₁ : 1 + (1 - θ) * (((s₁⁻¹).toReal - (s₀⁻¹).toReal) / a) = (s₁⁻¹).toReal / a := by
    field_simp
    linarith
  refine ⟨((s₁⁻¹).toReal - (s₀⁻¹).toReal) / a, ?_, ?_, ?_, ?_⟩
  · rw [hr₀]
    positivity
  · rw [hr₁]
    positivity
  · rw [hr₀]
    exact hq s₀ hs₀
  · rw [hr₁]
    exact hq s₁ hs₁

/-- An interpolated exponent lies between the two endpoint exponents. -/
theorem mem_uIcc_of_inv_eq (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    s ∈ Set.uIcc s₀ s₁ := by
  have h1 (x : ℝ≥0∞) := (ofReal_one_sub_mul_add_ofReal_mul hθ x).symm
  have hs' : s⁻¹ ∈ Set.uIcc s₀⁻¹ s₁⁻¹ := by
    rw [hs]
    refine ⟨(h1 _).trans_le ?_, le_trans ?_ (h1 _).ge⟩ <;> gcongr <;> simp
  simpa using ENNReal.inv_strictAnti.antitone.mapsTo_uIcc hs'

/-- An exponent `s₀ ≤ s ≤ s₁` with `s₀ ≠ 0` is interpolated with the explicit parameter
`θ = (1 / s₀ - 1 / s) / (1 / s₀ - 1 / s₁)`: this `θ` lies in `[0, 1]` and
`1 / s = (1 - θ) / s₀ + θ / s₁`. For `s₀ = s₁` the parameter is `0 / 0 = 0`. -/
theorem mem_Icc_and_inv_eq_of_le_of_le (hs₀ : s₀ ≠ 0) (h₀ : s₀ ≤ s) (h₁ : s ≤ s₁) :
    (s₀⁻¹.toReal - s⁻¹.toReal) / (s₀⁻¹.toReal - s₁⁻¹.toReal) ∈ Set.Icc (0 : ℝ) 1 ∧
      s⁻¹ = ENNReal.ofReal (1 - (s₀⁻¹.toReal - s⁻¹.toReal) / (s₀⁻¹.toReal - s₁⁻¹.toReal)) *
          s₀⁻¹ +
        ENNReal.ofReal ((s₀⁻¹.toReal - s⁻¹.toReal) / (s₀⁻¹.toReal - s₁⁻¹.toReal)) * s₁⁻¹ := by
  have hs₀' : s₀⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hs₀
  have hs' : s⁻¹ ≠ ∞ := ne_top_of_le_ne_top hs₀' (ENNReal.inv_le_inv.2 h₀)
  have hs₁' : s₁⁻¹ ≠ ∞ := ne_top_of_le_ne_top hs' (ENNReal.inv_le_inv.2 h₁)
  have hle₀ : s⁻¹.toReal ≤ s₀⁻¹.toReal := ENNReal.toReal_mono hs₀' (ENNReal.inv_le_inv.2 h₀)
  have hle₁ : s₁⁻¹.toReal ≤ s⁻¹.toReal := ENNReal.toReal_mono hs' (ENNReal.inv_le_inv.2 h₁)
  rcases (h₀.trans h₁).eq_or_lt with h₀₁ | h₀₁
  · obtain rfl : s₀ = s := le_antisymm h₀ (h₀₁ ▸ h₁)
    subst h₀₁
    simp
  have hd : 0 < s₀⁻¹.toReal - s₁⁻¹.toReal :=
    sub_pos.2 (ENNReal.toReal_strict_mono hs₀' (ENNReal.inv_lt_inv.2 h₀₁))
  set θ := (s₀⁻¹.toReal - s⁻¹.toReal) / (s₀⁻¹.toReal - s₁⁻¹.toReal) with hθ_def
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hd.le, div_le_one_of_le₀ (by linarith) hd.le⟩
  refine ⟨hθ, inv_eq_of_inv_toReal_eq (ENNReal.inv_ne_top.1 hs') hs₀
    (ENNReal.inv_ne_top.1 hs₁') hθ ?_⟩
  simp only [← ENNReal.toReal_inv] at hθ_def hd ⊢
  rw [hθ_def]
  field_simp
  ring

/-- Every exponent strictly between `s₀ ≠ 0` and `s₁` is an interpolated exponent
`1 / s = (1 - θ) / s₀ + θ / s₁` for some `0 < θ < 1`: the explicit parameter of
`TauCeti.mem_Icc_and_inv_eq_of_le_of_le` is neither `0` nor `1`. -/
theorem exists_inv_eq_of_mem_Ioo (hs₀ : s₀ ≠ 0) (hs : s ∈ Set.Ioo s₀ s₁) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹ := by
  obtain ⟨hθ, h⟩ := mem_Icc_and_inv_eq_of_le_of_le hs₀ hs.1.le hs.2.le
  refine ⟨_, ⟨hθ.1.lt_of_ne fun h0 ↦ ?_, hθ.2.lt_of_ne fun h1 ↦ ?_⟩, h⟩
  · rw [← h0] at h
    simp only [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, add_zero,
      inv_inj] at h
    exact hs.1.ne' h
  · rw [h1] at h
    simp only [sub_self, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul, zero_add,
      inv_inj] at h
    exact hs.2.ne h

/-- For `0 < θ < 1`, an interpolated exponent is infinite exactly when both endpoint exponents
are. -/
theorem eq_top_iff_of_inv_eq (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    s = ∞ ↔ s₀ = ∞ ∧ s₁ = ∞ := by
  rw [← ENNReal.inv_eq_zero, hs]
  simp [hθ.1.not_ge, hθ.2.not_ge]

/-- For `0 < θ < 1`, an interpolated exponent is finite unless both endpoint exponents are
infinite. -/
theorem ne_top_or_eq_top_of_inv_eq (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    s ≠ ∞ ∨ s₀ = ∞ ∧ s₁ = ∞ :=
  or_iff_not_imp_left.2 fun h ↦ (eq_top_iff_of_inv_eq hθ hs).1 (not_not.1 h)

/-- For `0 < θ < 1`, an interpolated exponent is finite when the endpoint exponent `s₀` is. -/
theorem ne_top_of_inv_eq (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hs₀ : s₀ ≠ ∞)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) : s ≠ ∞ :=
  fun h ↦ hs₀ ((eq_top_iff_of_inv_eq hθ hs).1 h).1

/-- For `0 < θ < 1`, an interpolated exponent between nonzero endpoints, with `s₀` finite, has
positive real part. -/
theorem toReal_pos_of_inv_eq (hs₀0 : s₀ ≠ 0) (hs₁0 : s₁ ≠ 0) (hs₀ : s₀ ≠ ∞)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) : 0 < s.toReal :=
  ENNReal.toReal_pos ((lt_inf_iff.2 ⟨pos_iff_ne_zero.2 hs₀0, pos_iff_ne_zero.2 hs₁0⟩).trans_le
    (mem_uIcc_of_inv_eq (Set.Ioo_subset_Icc_self hθ) hs).1).ne' (ne_top_of_inv_eq hθ hs₀ hs)

/-- For a finite interpolated exponent `1 / s = (1 - θ) / s₀ + θ / s₁` with nonzero endpoints, the
ratios `s / s₀` and `s / s₁` of the real exponents, with `∞` read as `0`, average to one:
`(1 - θ) (s / s₀) + θ (s / s₁) = 1`. -/
theorem one_sub_mul_toReal_div_add_mul_toReal_div_eq_one (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) (hst : s ≠ ∞) :
    (1 - θ) * (s.toReal / s₀.toReal) + θ * (s.toReal / s₁.toReal) = 1 := by
  have hs0 : s ≠ 0 := fun h ↦ by
    rw [h, ENNReal.inv_zero] at hs
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hs₀),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 hs₁)⟩ hs.symm
  calc (1 - θ) * (s.toReal / s₀.toReal) + θ * (s.toReal / s₁.toReal)
      = s.toReal * ((1 - θ) * s₀.toReal⁻¹ + θ * s₁.toReal⁻¹) := by ring
    _ = 1 := by
      rw [← inv_toReal_eq_of_inv_eq hs₀ hs₁ hθ hs,
        mul_inv_cancel₀ (ENNReal.toReal_pos hs0 hst).ne']

/-- **Balancing exponents.** For `0 < θ < 1` and an interpolated exponent
`1 / s = (1 - θ) / s₀ + θ / s₁` with nonzero endpoints, there are `r₀, r₁ ≥ 0` with
`(1 - θ) r₀ + θ r₁ = 1` and `sⱼ rⱼ = s` whenever `rⱼ ≠ 0`, where `rⱼ` vanishes only for `sⱼ = ∞`:
take `rⱼ = s / sⱼ` for `s < ∞`, and `r₀ = r₁ = 1` for `s = ∞`. -/
theorem exists_nonneg_mul_ofReal_eq_of_inv_eq (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    ∃ r₀ r₁ : ℝ,
      (1 - θ) * r₀ + θ * r₁ = 1 ∧ 0 ≤ r₀ ∧ 0 ≤ r₁ ∧
      (r₀ ≠ 0 → s₀ * ENNReal.ofReal r₀ = s) ∧ (r₁ ≠ 0 → s₁ * ENNReal.ofReal r₁ = s) ∧
      (r₀ = 0 → s₀ = ∞) ∧ (r₁ = 0 → s₁ = ∞) := by
  by_cases hst : s = ∞
  · obtain ⟨h₀, h₁⟩ := (eq_top_iff_of_inv_eq hθ hs).1 hst
    exact ⟨1, 1, by ring, zero_le_one, zero_le_one, by simp [h₀, hst], by simp [h₁, hst],
      by simp, by simp⟩
  have hmul (q : ℝ≥0∞) (hq : q ≠ 0) (h : s.toReal / q.toReal ≠ 0) :
      q * ENNReal.ofReal (s.toReal / q.toReal) = s := by
    have hqt : q ≠ ∞ := by rintro rfl; simp at h
    calc q * ENNReal.ofReal (s.toReal / q.toReal)
        = ENNReal.ofReal (q.toReal * (s.toReal / q.toReal)) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hqt]
      _ = s := by
          rw [mul_div_cancel₀ _ (ENNReal.toReal_pos hq hqt).ne', ENNReal.ofReal_toReal hst]
  have hzero (q : ℝ≥0∞) (hq : q ≠ 0) (h : s.toReal / q.toReal = 0) : q = ∞ := by
    rcases div_eq_zero_iff.1 h with h | h
    · simpa [h] using one_sub_mul_toReal_div_add_mul_toReal_div_eq_one hs₀ hs₁
        ⟨hθ.1.le, hθ.2.le⟩ hs hst
    · exact (ENNReal.toReal_eq_zero_iff q |>.1 h).resolve_left hq
  exact ⟨s.toReal / s₀.toReal, s.toReal / s₁.toReal,
    one_sub_mul_toReal_div_add_mul_toReal_div_eq_one hs₀ hs₁ ⟨hθ.1.le, hθ.2.le⟩ hs hst,
    by positivity, by positivity, hmul s₀ hs₀, hmul s₁ hs₁, hzero s₀ hs₀, hzero s₁ hs₁⟩

/-- For `s₀ ≤ s₁` with `s₀` finite and `0 < θ < 1`, the interpolated exponent
`1 / s = (1 - θ) / s₀ + θ / s₁` lies in `[s₀, s₁]` and is finite. -/
theorem mem_Icc_and_ne_top_of_inv_eq (h : s₀ ≤ s₁) (hs₀ : s₀ ≠ ∞) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    s ∈ Set.Icc s₀ s₁ ∧ s ≠ ∞ :=
  ⟨Set.uIcc_of_le h ▸ mem_uIcc_of_inv_eq (Set.Ioo_subset_Icc_self hθ) hs,
    fun h' => hs₀ ((eq_top_iff_of_inv_eq hθ hs).1 h').1⟩

/-- With an infinite second endpoint the interpolated exponent is explicit: for `θ < 1` and
`s₀ < ∞`, `1 / s = (1 - θ) / s₀` gives `s = s₀ / (1 - θ)`. -/
theorem eq_ofReal_toReal_div_of_inv_eq_mul_inv (hs₀ : s₀ ≠ ∞) (hθ : θ < 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹) : s = ENNReal.ofReal (s₀.toReal / (1 - θ)) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ
  rw [← inv_inv s, hs,
    ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.2 h1θ).ne') (.inl ENNReal.ofReal_ne_top), inv_inv,
    ENNReal.ofReal_div_of_pos h1θ, ENNReal.ofReal_toReal hs₀, div_eq_mul_inv, mul_comm]

/-- For `0 < θ < 1` and finite nonzero endpoint exponents, the ratios `r₀ = s / s₀` and
`r₁ = s / s₁` of the interpolated exponent `1 / s = (1 - θ) / s₀ + θ / s₁` are positive reals with
`(1 - θ) r₀ + θ r₁ = 1`. -/
theorem exists_mul_ofReal_eq_of_inv_eq (hs₀0 : s₀ ≠ 0) (hs₁0 : s₁ ≠ 0) (hs₀ : s₀ ≠ ∞)
    (hs₁ : s₁ ≠ ∞) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧ (1 - θ) * r₀ + θ * r₁ = 1 ∧
      s₀ * ENNReal.ofReal r₀ = s ∧ s₁ * ENNReal.ofReal r₁ = s := by
  have hθ' := Set.Ioo_subset_Icc_self hθ
  have hst : s ≠ ∞ := fun h ↦ hs₀ ((eq_top_iff_of_inv_eq hθ hs).1 h).1
  have hs0 : s ≠ 0 := ENNReal.inv_ne_top.1
    ((inv_eq_ofReal_of_inv_eq hs₀0 hs₁0 hθ' hs).trans_ne ENNReal.ofReal_ne_top)
  have hS := ENNReal.toReal_pos hs0 hst
  have key := inv_toReal_eq_of_inv_eq hs₀0 hs₁0 hθ' hs
  have hratio {s' : ℝ≥0∞} (hs' : s' ≠ ∞) (hS' : 0 < s'.toReal) :
      s' * ENNReal.ofReal (s.toReal / s'.toReal) = s := by
    rw [← ENNReal.ofReal_toReal hs', ← ENNReal.ofReal_mul hS'.le, ENNReal.toReal_ofReal hS'.le,
      mul_div_cancel₀ _ hS'.ne', ENNReal.ofReal_toReal hst]
  have hS₀ := ENNReal.toReal_pos hs₀0 hs₀
  have hS₁ := ENNReal.toReal_pos hs₁0 hs₁
  refine ⟨s.toReal / s₀.toReal, s.toReal / s₁.toReal, by positivity, by positivity, ?_,
    hratio hs₀ hS₀, hratio hs₁ hS₁⟩
  calc (1 - θ) * (s.toReal / s₀.toReal) + θ * (s.toReal / s₁.toReal)
      = s.toReal * ((1 - θ) * s₀.toReal⁻¹ + θ * s₁.toReal⁻¹) := by ring
    _ = 1 := by rw [← key, mul_inv_cancel₀ hS.ne']

/-- Interpolating between exponents in `[1, ∞]` gives an exponent in `[1, ∞]`. -/
theorem one_le_of_inv_eq (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) : 1 ≤ s :=
  (le_inf hs₀ hs₁).trans (mem_uIcc_of_inv_eq hθ hs).1

/-- For `0 < θ < 1` and exponents `s₀, s₁ ≥ 1`, at least one of them finite, the interpolated
exponent is a finite exponent `s ≥ 1`, so its real value is at least `1`. -/
theorem one_le_toReal_of_inv_eq (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁) (hfin : s₀ ≠ ∞ ∨ s₁ ≠ ∞)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) : 1 ≤ s.toReal := by
  have hs_top : s ≠ ∞ := fun h ↦
    hfin.elim (· ((eq_top_iff_of_inv_eq hθ hs).1 h).1) (· ((eq_top_iff_of_inv_eq hθ hs).1 h).2)
  simpa using ENNReal.toReal_mono hs_top
    (one_le_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs)

/-- For exponents `s₀, s₁ ≥ 1`, the conjugate exponents interpolate in the same way as the exponents
themselves. -/
theorem inv_conjExponent_eq_of_inv_eq (hs₀ : 1 ≤ s₀) (hs₁ : 1 ≤ s₁)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    s.conjExponent⁻¹ =
      ENNReal.ofReal (1 - θ) * s₀.conjExponent⁻¹ + ENNReal.ofReal θ * s₁.conjExponent⁻¹ := by
  have hs1 := one_le_of_inv_eq hs₀ hs₁ hθ hs
  rw [← (ENNReal.HolderConjugate.conjExponent hs1).one_sub_inv,
    ← (ENNReal.HolderConjugate.conjExponent hs₀).one_sub_inv,
    ← (ENNReal.HolderConjugate.conjExponent hs₁).one_sub_inv]
  refine ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hs1).ne') ?_
  calc 1 = ENNReal.ofReal (1 - θ) * (1 - s₀⁻¹ + s₀⁻¹) + ENNReal.ofReal θ * (1 - s₁⁻¹ + s₁⁻¹) := by
        rw [tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hs₀),
          tsub_add_cancel_of_le (ENNReal.inv_le_one.2 hs₁), mul_one, mul_one,
          ofReal_sub_add_ofReal hθ.1 hθ.2, ENNReal.ofReal_one]
    _ = _ := by rw [hs]; ring

/-- **The exponent along the segment.** Let `1 / s = (1 - θ) / s₀ + θ / s₁` with `0 < θ < 1`.
There is a slope `κ` such that for every `0 ≤ t ≤ 1` the factor `1 + (t - θ) κ` is nonnegative and
`(1 + (t - θ) κ) / s = (1 - t) / s₀ + t / s₁`. The factor equals `1` at `t = θ`; it is the real
part of the exponent of the analytic families in three-lines proofs of complex interpolation. -/
theorem exists_slope_of_inv_eq (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hs : s⁻¹ = ENNReal.ofReal (1 - θ) * s₀⁻¹ + ENNReal.ofReal θ * s₁⁻¹) :
    ∃ κ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 + (t - θ) * κ ∧
      ENNReal.ofReal (1 + (t - θ) * κ) * s⁻¹ =
        ENNReal.ofReal (1 - t) * s₀⁻¹ + ENNReal.ofReal t * s₁⁻¹ := by
  rw [inv_eq_ofReal_of_inv_eq hs₀ hs₁ (Set.Ioo_subset_Icc_self hθ) hs]
  obtain ⟨hθ0, hθ1⟩ := hθ
  -- Work with the real reciprocals `a₀ = 1 / s₀`, `a₁ = 1 / s₁` and `a = 1 / s`.
  set a₀ := (s₀⁻¹).toReal
  set a₁ := (s₁⁻¹).toReal
  have ha₀ : 0 ≤ a₀ := ENNReal.toReal_nonneg
  have ha₁ : 0 ≤ a₁ := ENNReal.toReal_nonneg
  have e₀ : s₀⁻¹ = ENNReal.ofReal a₀ := (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hs₀)).symm
  have e₁ : s₁⁻¹ = ENNReal.ofReal a₁ := (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hs₁)).symm
  rw [e₀, e₁]
  set a := (1 - θ) * a₀ + θ * a₁
  have ha : 0 ≤ a := add_nonneg (mul_nonneg (sub_pos.2 hθ1).le ha₀) (mul_nonneg hθ0.le ha₁)
  -- The factor times `a` is the convex combination of `a₀` and `a₁`. If `a = 0`, both vanish.
  have key (t : ℝ) : (1 + (t - θ) * ((a₁ - a₀) / a)) * a = (1 - t) * a₀ + t * a₁ := by
    rcases ha.eq_or_lt with ha | ha
    · obtain ⟨h₀, h₁⟩ : a₀ = 0 ∧ a₁ = 0 := by
        constructor <;> nlinarith [mul_nonneg (sub_pos.2 hθ1).le ha₀, mul_nonneg hθ0.le ha₁]
      simp [← ha, h₀, h₁]
    · field_simp
      ring
  refine ⟨(a₁ - a₀) / a, fun t ht => ?_⟩
  have ht₁ : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hβ : 0 ≤ 1 + (t - θ) * ((a₁ - a₀) / a) := by
    rcases ha.eq_or_lt with ha | ha
    · simp [← ha]
    · nlinarith [key t, mul_nonneg ht₁ ha₀, mul_nonneg ht.1 ha₁]
  refine ⟨hβ, ?_⟩
  rw [← ENNReal.ofReal_mul hβ, key, ENNReal.ofReal_add (mul_nonneg ht₁ ha₀) (mul_nonneg ht.1 ha₁),
    ENNReal.ofReal_mul ht₁, ENNReal.ofReal_mul ht.1]

/-- Let `p ≤ q` with `1 ≤ q < ∞`, and let `ν` with `1/p - 1/q < ν`. Then `q` is interpolated
between `p` and a finite exponent still in this range: there are a finite `s ≥ 1` with
`1/p - 1/s < ν` and `0 ≤ θ < 1` with `1/q = (1 - θ)/p + θ/s`. With `ν = 1/n` this chooses the
auxiliary exponent for compactness of subcritical Sobolev embeddings by interpolation. -/
theorem exists_inv_eq_of_inv_lt_inv_add {p q ν : ℝ≥0∞} (hq₁ : 1 ≤ q) (hq : q ≠ ∞)
    (hpq : p ≤ q) (h : p⁻¹ < q⁻¹ + ν) :
    ∃ s : ℝ≥0∞, ∃ θ : ℝ, 1 ≤ s ∧ s ≠ ∞ ∧ p⁻¹ < s⁻¹ + ν ∧ 0 ≤ θ ∧ θ < 1 ∧
      q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * s⁻¹ := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le hq₁).ne'
  have hp : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  -- `p ≠ 0`, since otherwise `1/p = ∞` could not be less than `1/q + ν`.
  have hp₀ : p ≠ 0 := by
    rintro rfl
    simp at h
  wlog hν : ν ≠ ∞ generalizing ν
  · have hp' : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp₀
    have hq' : q⁻¹ ≠ 0 := (ENNReal.inv_pos.2 hq).ne'
    obtain ⟨s, θ, hs₁, hs, -, hθ₀, hθ₁, hsθ⟩ :=
      this (ν := p⁻¹) (add_comm p⁻¹ q⁻¹ ▸ ENNReal.lt_add_right hp' hq') hp'
    exact ⟨s, θ, hs₁, hs, by rw [not_not.1 hν, add_top]; exact hp'.lt_top, hθ₀, hθ₁, hsθ⟩
  -- Work with the real reciprocals `a = 1/p`, `b = 1/q` and `ν`.
  have hinv {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ∞) : r⁻¹ = ENNReal.ofReal r.toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hr hr'), ENNReal.ofReal_toReal hr']
  rw [hinv hp₀ hp, hinv hq₀ hq, ← ENNReal.ofReal_toReal hν] at h ⊢
  set a := p.toReal⁻¹
  set b := q.toReal⁻¹
  set ν := ν.toReal
  have hb0 : 0 < b := inv_pos.2 (ENNReal.toReal_pos hq₀ hq)
  have hb1 : b ≤ 1 := inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hq hq₁)
  have hν0 : 0 ≤ ν := ENNReal.toReal_nonneg
  have hba : b ≤ a := inv_anti₀ (ENNReal.toReal_pos hp₀ hp) (ENNReal.toReal_mono hq hpq)
  rw [← ENNReal.ofReal_add hb0.le hν0,
    ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg hb0 hν0)] at h
  -- The reciprocal `c = 1/s` lies strictly between `max (a - ν) 0` and `b`.
  set c := (b + max (a - ν) 0) / 2
  have hmb : max (a - ν) 0 < b := max_lt (by linarith) hb0
  have hc0 : 0 < c := by have := le_max_right (a - ν) 0; simp only [c]; linarith
  have hcb : c < b := by simp only [c]; linarith
  have hac : a < c + ν := by have := le_max_left (a - ν) 0; simp only [c]; linarith
  have hs : (ENNReal.ofReal c⁻¹)⁻¹ = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_inv_of_pos (inv_pos.2 hc0), inv_inv]
  have hac' : 0 < a - c := by linarith
  have hθ0 : 0 ≤ (a - b) / (a - c) := div_nonneg (by linarith) hac'.le
  have hθ1 : (a - b) / (a - c) < 1 := (div_lt_one hac').2 (by linarith)
  have hθ : (a - b) / (a - c) * (a - c) = a - b := div_mul_cancel₀ _ hac'.ne'
  refine ⟨ENNReal.ofReal c⁻¹, (a - b) / (a - c),
    ENNReal.one_le_ofReal.2 ((one_le_inv₀ hc0).2 (by linarith)), ENNReal.ofReal_ne_top, ?_,
    hθ0, hθ1, ?_⟩
  · rwa [hs, ← ENNReal.ofReal_add hc0.le hν0,
      ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg hc0 hν0)]
  · rw [hs, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hθ0 hc0.le)]
    congr 1
    linear_combination hθ

/-- **An exponent in `[2, p]`.** For `2 < p` and `0 < θ < 1`, the exponent `q` with
`1/q = θ/2 + (1 - θ)/p` lies in `[2, p]`, and `δ = 1/q - 1/p = θ (1/2 - 1/p)` satisfies `δ < θ`.
Through `q` the `L^q` norm of a function is interpolated between its `L²` and `Lᵖ` norms,
`‖f‖_q ≤ ‖f‖₂^θ ‖f‖_p^(1-θ)`, while `δ` measures the gain of integrability from `q` to `p`;
`δ < θ` keeps it below the Sobolev threshold `1/n` once `θ ≤ 1/n`. -/
theorem exists_inv_eq_and_mem_Icc_two_of_two_lt {p : ℝ≥0∞} (hp : 2 < p) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) :
    ∃ q : ℝ≥0∞, q⁻¹ = ENNReal.ofReal θ * 2⁻¹ + ENNReal.ofReal (1 - θ) * p⁻¹ ∧
      q ∈ Set.Icc 2 p ∧ q.toReal⁻¹ - p.toReal⁻¹ = θ * (2⁻¹ - p.toReal⁻¹) ∧
      θ * (2⁻¹ - p.toReal⁻¹) < θ := by
  have hθI : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1.le⟩
  set q : ℝ≥0∞ := (ENNReal.ofReal θ * 2⁻¹ + ENNReal.ofReal (1 - θ) * p⁻¹)⁻¹
  have hqinv : q⁻¹ = ENNReal.ofReal θ * 2⁻¹ + ENNReal.ofReal (1 - θ) * p⁻¹ := inv_inv _
  have hqinv' : q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    rw [hqinv, add_comm]
  have hq2p : q ∈ Set.Icc 2 p := by
    have h := mem_uIcc_of_inv_eq hθI hqinv'
    rwa [Set.uIcc_of_ge hp.le] at h
  have hqδ : q.toReal⁻¹ - p.toReal⁻¹ = θ * (2⁻¹ - p.toReal⁻¹) := by
    have h := inv_eq_ofReal_of_inv_eq (zero_lt_two.trans hp).ne' two_ne_zero hθI hqinv'
    rw [← ENNReal.toReal_inv q, h, ENNReal.toReal_ofReal (add_nonneg
      (mul_nonneg (by linarith) ENNReal.toReal_nonneg) (mul_nonneg hθ0.le ENNReal.toReal_nonneg))]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hp0 : 0 ≤ p.toReal⁻¹ := by positivity
  refine ⟨q, hqinv, hq2p, hqδ, ?_⟩
  nlinarith

end TauCeti
