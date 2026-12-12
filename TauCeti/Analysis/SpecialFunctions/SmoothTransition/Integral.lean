/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The primitive of the smooth transition function

For the smooth transition function `ψ = Real.smoothTransition`, which vanishes on `(-∞, 0]` and is
one on `[1, ∞)`, its primitive `G(t) = ∫₀ᵗ ψ` (`TauCeti.smoothTransitionIntegral`) is a smooth
function that vanishes on `(-∞, 0]` and has slope one on `[1, ∞)`, where it is `t - 1 + G(1)`; it
is nondecreasing, since `ψ ≥ 0`, and convex, since `ψ` is nondecreasing. It interpolates between
the constant `0` and the identity up to a shift: `t - 1 ≤ G(t) ≤ max t 0`. Composed with a
coordinate, it gives exponents whose derivative is a cutoff: an exponential weight `exp (λ G(s))`
has logarithmic derivative `λ ψ(s)`, which is zero for `s ≤ 0` and `λ` for `s ≥ 1`. Such weights
conjugate an operator `d/ds + λ ψ(s)` to `d/ds`.

## Main declarations

* `TauCeti.smoothTransitionIntegral`: the primitive `G(t) = ∫₀ᵗ ψ`.
* `TauCeti.hasDerivAt_smoothTransitionIntegral` and `TauCeti.deriv_smoothTransitionIntegral`:
  `G' = ψ`.
* `TauCeti.contDiff_smoothTransitionIntegral`: `G` is smooth.
* `TauCeti.smoothTransitionIntegral_of_nonpos`, `TauCeti.smoothTransitionIntegral_eq_zero_iff`:
  `G` vanishes exactly on `(-∞, 0]`.
* `TauCeti.smoothTransitionIntegral_of_one_le`: `G(t) = t - 1 + G(1)` on `[1, ∞)`.
* `TauCeti.monotone_smoothTransitionIntegral` and `TauCeti.convexOn_smoothTransitionIntegral`:
  `G` is nondecreasing and convex.
* `TauCeti.smoothTransitionIntegral_nonneg`, `TauCeti.sub_one_le_smoothTransitionIntegral` and
  `TauCeti.smoothTransitionIntegral_le_max`: `max (t - 1) 0 ≤ G(t) ≤ max t 0`.
-/

public section

open Set

namespace TauCeti

/-- The primitive `G(t) = ∫₀ᵗ ψ` of the smooth transition function `ψ`. It vanishes on `(-∞, 0]`
and has slope `1` on `[1, ∞)`. -/
noncomputable def smoothTransitionIntegral (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition s

theorem smoothTransitionIntegral_def (t : ℝ) :
    smoothTransitionIntegral t = ∫ s in (0 : ℝ)..t, Real.smoothTransition s :=
  (rfl)

/-- The derivative of the primitive is the smooth transition function. -/
theorem hasDerivAt_smoothTransitionIntegral (t : ℝ) :
    HasDerivAt smoothTransitionIntegral (Real.smoothTransition t) t :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem differentiable_smoothTransitionIntegral : Differentiable ℝ smoothTransitionIntegral :=
  fun t ↦ (hasDerivAt_smoothTransitionIntegral t).differentiableAt

theorem continuous_smoothTransitionIntegral : Continuous smoothTransitionIntegral :=
  differentiable_smoothTransitionIntegral.continuous

@[simp]
theorem deriv_smoothTransitionIntegral : deriv smoothTransitionIntegral = Real.smoothTransition :=
  funext fun t ↦ (hasDerivAt_smoothTransitionIntegral t).deriv

/-- The primitive is smooth, since its derivative `ψ` is. -/
theorem contDiff_smoothTransitionIntegral {n : ℕ∞} : ContDiff ℝ n smoothTransitionIntegral :=
  (contDiff_infty_iff_deriv.2 ⟨differentiable_smoothTransitionIntegral, by
    rw [deriv_smoothTransitionIntegral]
    exact Real.smoothTransition.contDiff⟩).of_le (mod_cast le_top)

/-- The primitive vanishes on `(-∞, 0]`, where the smooth transition does. -/
theorem smoothTransitionIntegral_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    smoothTransitionIntegral t = 0 := by
  have h : EqOn Real.smoothTransition (fun _ ↦ (0 : ℝ)) (uIcc 0 t) := fun s hs ↦ by
    rw [uIcc_of_ge ht] at hs
    exact Real.smoothTransition.zero_of_nonpos hs.2
  rw [smoothTransitionIntegral, intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

/-- The primitive is positive on `(0, ∞)`, where the smooth transition is. -/
theorem smoothTransitionIntegral_pos {t : ℝ} (ht : 0 < t) : 0 < smoothTransitionIntegral t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (Real.smoothTransition.continuous.intervalIntegrable 0 t)
    (fun _ hs ↦ Real.smoothTransition.pos_of_pos hs.1) ht

/-- The primitive vanishes exactly on `(-∞, 0]`. -/
@[simp]
theorem smoothTransitionIntegral_eq_zero_iff {t : ℝ} : smoothTransitionIntegral t = 0 ↔ t ≤ 0 :=
  ⟨fun h ↦ not_lt.1 fun ht ↦ (smoothTransitionIntegral_pos ht).ne' h,
    smoothTransitionIntegral_of_nonpos⟩

/-- On `[1, ∞)`, where the smooth transition is `1`, the primitive is `t - 1 + G(1)`. -/
theorem smoothTransitionIntegral_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    smoothTransitionIntegral t = t - 1 + smoothTransitionIntegral 1 := by
  have hint (a b : ℝ) : IntervalIntegrable Real.smoothTransition MeasureTheory.volume a b :=
    Real.smoothTransition.continuous.intervalIntegrable a b
  have h1 : EqOn Real.smoothTransition (fun _ ↦ (1 : ℝ)) (uIcc 1 t) := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs
    exact Real.smoothTransition.one_of_one_le hs.1
  rw [smoothTransitionIntegral, smoothTransitionIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 1) (hint 1 t),
    intervalIntegral.integral_congr h1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- Symmetry of the transition gives its primitive the value `1 / 2` at `1`. -/
@[simp]
theorem smoothTransitionIntegral_one_half : smoothTransitionIntegral 1 = 1 / 2 := by
  have hreflect :
      (∫ x in (0 : ℝ)..1, Real.smoothTransition (1 - x)) =
        ∫ x in (0 : ℝ)..1, Real.smoothTransition x := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) Real.smoothTransition 1)
  simp_rw [Real.smoothTransition.one_sub] at hreflect
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Real.smoothTransition.continuous.intervalIntegrable _ _)] at hreflect
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hreflect
  rw [smoothTransitionIntegral_def]
  linarith

/-- The primitive is nondecreasing, since `ψ ≥ 0`. -/
theorem monotone_smoothTransitionIntegral : Monotone smoothTransitionIntegral :=
  monotone_of_deriv_nonneg differentiable_smoothTransitionIntegral fun t ↦ by
    rw [deriv_smoothTransitionIntegral]
    exact Real.smoothTransition.nonneg t

/-- The primitive is convex, since its derivative `ψ` is nondecreasing. -/
theorem convexOn_smoothTransitionIntegral : ConvexOn ℝ univ smoothTransitionIntegral :=
  Monotone.convexOn_univ_of_deriv differentiable_smoothTransitionIntegral
    (deriv_smoothTransitionIntegral ▸ Real.smoothTransition.monotone)

theorem smoothTransitionIntegral_nonneg (t : ℝ) : 0 ≤ smoothTransitionIntegral t := by
  rcases le_total t 0 with ht | ht
  · rw [smoothTransitionIntegral_of_nonpos ht]
  · exact intervalIntegral.integral_nonneg ht fun s _ ↦ Real.smoothTransition.nonneg s

/-- Since `ψ = 1` on `[1, ∞)`, the primitive grows at unit speed there. -/
theorem sub_one_le_smoothTransitionIntegral (t : ℝ) : t - 1 ≤ smoothTransitionIntegral t := by
  rcases le_total t 1 with h | h
  · linarith [smoothTransitionIntegral_nonneg t]
  · rw [smoothTransitionIntegral_of_one_le h]
    linarith [smoothTransitionIntegral_nonneg 1]

/-- Since `ψ ≤ 1`, the primitive is at most `max t 0`. -/
theorem smoothTransitionIntegral_le_max (t : ℝ) : smoothTransitionIntegral t ≤ max t 0 := by
  rcases le_total t 0 with ht | ht
  · rw [smoothTransitionIntegral_of_nonpos ht]
    exact le_max_right t 0
  calc smoothTransitionIntegral t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht
          (Real.smoothTransition.continuous.intervalIntegrable _ _) intervalIntegrable_const
          fun s _ ↦ Real.smoothTransition.le_one s
    _ = t := by simp
    _ ≤ max t 0 := le_max_left t 0

end TauCeti
