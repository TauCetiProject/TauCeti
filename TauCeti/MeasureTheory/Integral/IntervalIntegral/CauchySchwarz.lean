/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The Cauchy–Schwarz inequality for interval integrals

For a function `g` on `[a, b]` whose square is integrable,
`∫ₐᵇ g ≤ √(b - a) √(∫ₐᵇ g²)` (`TauCeti.integral_le_sqrt_mul_sqrt_integral_sq`). This is the
estimate that turns an `L²` bound on a derivative into a uniform Hölder modulus of continuity
`|f(t₂) - f(t₁)| ≤ √(t₂ - t₁) ‖f'‖_{L²}`, as in the Sobolev embedding `W^{1,2} ⊆ C^{1/2}` in one
dimension.

It is the set-integral Cauchy–Schwarz inequality
`TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq` on `(a, b]`, restated for interval
integrals and with square roots taken.

Its consequence `TauCeti.integral_norm_sq_le_of_forall_norm_le_mul` passes from a pointwise bound
`‖w t‖ ≤ B ∫₀ᵈ ‖f‖` on `[0, d]` to the `L²` bound `∫₀ᵈ ‖w‖² ≤ d² B² ∫₀ᵈ ‖f‖²`, as used for the
`L²` estimates of linear differential equations.

More generally, Hölder's inequality on an interval bounds `∫ₐᵇ ‖u‖` by
`(b - a) ^ (1 - 1 / α) (∫ₐᵇ ‖u‖ ^ α) ^ (1 / α)` for `1 ≤ α` and `‖u‖ ^ α` integrable
(`TauCeti.intervalIntegral_norm_le_rpow_mul`), as in the one-dimensional interpolation inequalities
of Gagliardo and Nirenberg.

`MeasureTheory.Lp.norm_intervalIntegral_le_sqrt_mul_norm` bounds the integral of an `L²`
function on a subinterval by its full `L²` norm times the square root of the subinterval length.
-/

public section

open Set MeasureTheory

namespace TauCeti

/-- Weighted Cauchy–Schwarz on `(a, b)`: if `v` is almost everywhere strongly measurable,
`w` is positive almost everywhere, and `w * v²` and `w⁻¹` are interval integrable, then
`v` is interval integrable and
the square of its integral is bounded by the product of those two integrals. -/
theorem intervalIntegrable_and_sq_integral_le_weighted {a b : ℝ} (hab : a ≤ b)
    {v w : ℝ → ℝ} (hv : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hpos : ∀ᵐ s ∂(volume.restrict (Ioo a b)), 0 < w s)
    (hE : IntervalIntegrable (fun s ↦ w s * v s ^ 2) volume a b)
    (hinv : IntervalIntegrable (fun s ↦ (w s)⁻¹) volume a b) :
    IntervalIntegrable v volume a b ∧
      (∫ s in a..b, v s) ^ 2 ≤ (∫ s in a..b, w s * v s ^ 2) * (∫ s in a..b, (w s)⁻¹) := by
  obtain ⟨hint, hle⟩ := hv.integrable_and_sq_integral_le_weighted hpos
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hE)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hinv)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hint, ?_⟩
  simpa only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] using hle

/-- **The Cauchy–Schwarz inequality on an interval.** For a function `g` on `[a, b]` with `g²`
integrable, `∫ₐᵇ g ≤ √(b - a) √(∫ₐᵇ g²)`. -/
theorem integral_le_sqrt_mul_sqrt_integral_sq {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b) :
    ∫ t in a..b, g t ≤ √(b - a) * √(∫ t in a..b, g t ^ 2) := by
  have h := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume) g (Ioc a b)
    measure_Ioc_lt_top.ne hg2.1
  rw [Real.volume_real_Ioc_of_le hab, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hab] at h
  rw [← Real.sqrt_mul (sub_nonneg.2 hab)]
  exact Real.le_sqrt_of_sq_le h

/-- **Hölder's inequality on an interval.** For `a ≤ b`, `1 ≤ α` and `‖u‖ ^ α` integrable on
`[a, b]`, `∫ₐᵇ ‖u‖ ≤ (b - a) ^ (1 - 1 / α) (∫ₐᵇ ‖u‖ ^ α) ^ (1 / α)`. For `α = 2` this is
`TauCeti.integral_le_sqrt_mul_sqrt_integral_sq` for `‖u‖`. -/
theorem intervalIntegral_norm_le_rpow_mul {F : Type*} [NormedAddCommGroup F] {u : ℝ → F}
    {a b : ℝ} (hab : a ≤ b) {α : ℝ} (hα : 1 ≤ α)
    (hu : IntervalIntegrable (fun t ↦ ‖u t‖ ^ α) volume a b) :
    ∫ t in a..b, ‖u t‖ ≤ (b - a) ^ (1 - α⁻¹) * (∫ t in a..b, ‖u t‖ ^ α) ^ α⁻¹ := by
  have hα0 : 0 < α := by linarith
  have hαi : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  -- If `‖u‖` is not integrable, the left side is `0`.
  have h₁ : ENNReal.ofReal (∫ t in a..b, ‖u t‖) ≤ ∫⁻ t in Ioc a b, ENNReal.ofReal ‖u t‖ := by
    rw [intervalIntegral.integral_of_le hab]
    by_cases hi : IntegrableOn (fun t ↦ ‖u t‖) (Ioc a b)
    · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ norm_nonneg _)).le
    · rw [integral_undef hi, ENNReal.ofReal_zero]
      exact zero_le
  have hα' : ENNReal.ofReal (∫ t in a..b, ‖u t‖ ^ α) =
      ∫⁻ t in Ioc a b, ENNReal.ofReal (‖u t‖ ^ α) := by
    rw [intervalIntegral.integral_of_le hab]
    exact ofReal_integral_eq_lintegral_ofReal hu.1 (ae_of_all _ fun _ ↦ by positivity)
  have hpow (t : ℝ) :
      ENNReal.ofReal (‖u t‖ ^ α) ^ α⁻¹ * 1 ^ (1 - α⁻¹) = ENNReal.ofReal ‖u t‖ := by
    rw [ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (inv_nonneg.2 hα0.le), Real.rpow_rpow_inv (norm_nonneg _) hα0.ne']
  -- Hölder's inequality in `ℝ≥0∞` with the exponents `α⁻¹` and `1 - α⁻¹`, against `1`.
  have h : ∫⁻ t in Ioc a b, ENNReal.ofReal ‖u t‖ ≤
      (∫⁻ t in Ioc a b, ENNReal.ofReal (‖u t‖ ^ α)) ^ α⁻¹ *
        ENNReal.ofReal (b - a) ^ (1 - α⁻¹) := by
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (Ioc a b))
      (f := fun t ↦ ENNReal.ofReal (‖u t‖ ^ α)) (g := 1) hu.1.aemeasurable.ennreal_ofReal
      aemeasurable_const (inv_nonneg.2 hα0.le) (sub_nonneg.2 hαi) (by ring)
    simpa only [Pi.one_apply, hpow, setLIntegral_one, Real.volume_Ioc] using h
  have hIα : 0 ≤ ∫ t in a..b, ‖u t‖ ^ α :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm,
    ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hIα (inv_nonneg.2 hα0.le),
    ← ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hαi), hα']
  exact h₁.trans h

end TauCeti

open scoped ENNReal in
/-- The integral of a square-integrable function over a subinterval is bounded by the
original interval's `L²` norm times the square root of the subinterval length. -/
theorem MeasureTheory.Lp.norm_intervalIntegral_le_sqrt_mul_norm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b s t : ℝ} (v : Lp F 2 (volume.restrict (Icc a b)))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖∫ r in s..t, v r‖ ≤ Real.sqrt (t - s) * ‖v‖ := by
  have hsub : Ioc s t ⊆ Icc a b := fun r hr ↦ ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
  have h2 : IntervalIntegrable (fun r ↦ ‖v r‖ ^ 2) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2
      (IntegrableOn.mono_set ((Lp.memLp v).integrable_norm_pow two_ne_zero) hsub)
  have hnorm : Real.sqrt (∫ r in s..t, ‖v r‖ ^ 2) ≤ ‖v‖ := by
    rw [intervalIntegral.integral_of_le hst, ← Real.sqrt_sq (norm_nonneg v)]
    exact Real.sqrt_le_sqrt (Lp.setIntegral_norm_sq_le_norm_sq v hsub)
  calc
    ‖∫ r in s..t, v r‖ ≤ ∫ r in s..t, ‖v r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hst
    _ ≤ Real.sqrt (t - s) * Real.sqrt (∫ r in s..t, ‖v r‖ ^ 2) :=
      TauCeti.integral_le_sqrt_mul_sqrt_integral_sq hst h2
    _ ≤ Real.sqrt (t - s) * ‖v‖ := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)

namespace TauCeti

/-- **From a pointwise to an `L²` bound.** For `‖f‖²` integrable on `[0, d]`, if
`‖w t‖ ≤ B ∫₀ᵈ ‖f‖` for every `t ∈ [0, d]`, then `∫₀ᵈ ‖w‖² ≤ d² B² ∫₀ᵈ ‖f‖²`, by the
Cauchy–Schwarz inequality `(∫₀ᵈ ‖f‖)² ≤ d ∫₀ᵈ ‖f‖²`. -/
theorem integral_norm_sq_le_of_forall_norm_le_mul {X : Type*} [NormedAddCommGroup X] {d B : ℝ}
    (hd : 0 ≤ d) {w f : ℝ → X} (hf : IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 d)
    (h : ∀ t ∈ Icc 0 d, ‖w t‖ ≤ B * ∫ s in 0..d, ‖f s‖) :
    ∫ t in 0..d, ‖w t‖ ^ 2 ≤ d ^ 2 * B ^ 2 * ∫ t in 0..d, ‖f t‖ ^ 2 := by
  by_cases hw : IntervalIntegrable (fun t ↦ ‖w t‖ ^ 2) volume 0 d
  swap
  · rw [intervalIntegral.integral_undef hw]
    have := intervalIntegral.integral_nonneg (μ := volume) hd fun t _ ↦ sq_nonneg ‖f t‖
    positivity
  set F := ∫ s in 0..d, ‖f s‖
  have hCS : F ^ 2 ≤ d * ∫ s in 0..d, ‖f s‖ ^ 2 := by
    have h := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (μ := volume) (fun s ↦ ‖f s‖) (Ioc 0 d) measure_Ioc_lt_top.ne hf.1
    rwa [Real.volume_real_Ioc_of_le hd, sub_zero, ← intervalIntegral.integral_of_le hd,
      ← intervalIntegral.integral_of_le hd] at h
  calc ∫ t in 0..d, ‖w t‖ ^ 2 ≤ ∫ _ in 0..d, (B * F) ^ 2 :=
        intervalIntegral.integral_mono_on hd hw intervalIntegrable_const
          fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2
    _ = d * B ^ 2 * F ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ d * B ^ 2 * (d * ∫ s in 0..d, ‖f s‖ ^ 2) := by gcongr
    _ = d ^ 2 * B ^ 2 * ∫ s in 0..d, ‖f s‖ ^ 2 := by ring

end TauCeti
