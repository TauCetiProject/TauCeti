/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Cauchy integral kernel on accretive Lipschitz curves

For a complex curve `z : ℝ → ℂ`, the **Cauchy kernel** in parameter coordinates is

`cauchyCurveKernel z x y = (z x - z y)⁻¹`.

When `z` is **accretive and Lipschitz** — meaning `δ * (y - x) ≤ (z y - z x).re` for `x ≤ y` and
`‖z x - z y‖ ≤ M * dist x y` for some `δ > 0` and `M ≥ 0` (for instance, the Lipschitz graph
`z x = x + I * h x` with `h : ℝ → ℝ` `L`-Lipschitz, where `δ = 1` and `M = √(1 + L²)`) — the
kernel satisfies:

* **Size estimate**: `‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y` for `x ≠ y`.
* **Smoothness estimate**: for `2 * dist y y' < dist x y`,
  `‖K x y - K x y'‖ + ‖K y x - K y' x‖ ≤ (4 * M / δ²) * dist y y' / dist x y²`.
* **Standard kernel membership**: any bounded operator `T` on `L²(ℝ, F)` represented off compact
  supports by `cauchyCurveKernel z` satisfies
  `TauCeti.HasStandardKernel T (cauchyCurveKernel z) C 1`
  with `C = max δ⁻¹ (4 * M / δ²)`.
* **Logarithmic primitive and inner-boundary cancellation**: because `z y - z x` (for `y > x`) and
  `z x - z y` (for `y < x`) stay in the right half-plane `{w : ℂ | 0 < w.re} ⊆ Complex.slitPlane`,
  `Complex.log` provides an exact branch-cut-free primitive for `z' y * cauchyCurveKernel z x y`.
  The symmetric annular integral over `[x - R, x - ε] ∪ [x + ε, x + R]` evaluates in closed form as
  an outer boundary term plus an inner boundary term, and the inner boundary term
  `log (z (x + ε) - z x) - log (z x - z (x - ε))` tends to `0` as `ε → 0⁺` at every point where
  `z` has derivative `d` with `0 < d.re`.

## Main declarations

* `TauCeti.cauchyCurveKernel`: the Cauchy kernel `(z x - z y)⁻¹` along a curve `z : ℝ → ℂ`.
* `TauCeti.mul_dist_le_norm_sub_of_accretive`: accretivity implies the lower bilipschitz bound.
* `TauCeti.norm_cauchyCurveKernel_le`: the standard kernel size estimate.
* `TauCeti.norm_cauchyCurveKernel_sub_add_le`: the two-variable standard smoothness estimate.
* `TauCeti.hasStandardKernel_cauchyCurveKernel`: `TauCeti.HasStandardKernel` membership.
* `TauCeti.intervalIntegral_cauchyCurveKernel_mul_deriv_right`,
  `TauCeti.intervalIntegral_cauchyCurveKernel_mul_deriv_left`,
  `TauCeti.intervalIntegral_cauchyCurveKernel_mul_deriv_annulus`: exact logarithmic primitives.
* `TauCeti.tendsto_log_sub_log_of_hasDerivAt`: inner-boundary logarithmic cancellation as `ε → 0⁺`.

## References

* R. R. Coifman, A. McIntosh, and Y. Meyer, *L'intégrale de Cauchy définit un opérateur borné sur
  `L²` pour les courbes lipschitziennes*, Ann. of Math. (2) **116** (1982), 361–387.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*,
  Princeton University Press, 1993, Chapter VII.
-/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace TauCeti

/-- The **Cauchy kernel** along a curve `z : ℝ → ℂ` in parameter coordinates:
`cauchyCurveKernel z x y = (z x - z y)⁻¹`. -/
noncomputable def cauchyCurveKernel (z : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (z x - z y)⁻¹

theorem cauchyCurveKernel_def (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z x y = (z x - z y)⁻¹ :=
  (rfl)

@[simp]
theorem cauchyCurveKernel_self (z : ℝ → ℂ) (x : ℝ) :
    cauchyCurveKernel z x x = 0 := by
  simp [cauchyCurveKernel_def]

/-- The Cauchy kernel is antisymmetric: `K(y, x) = -K(x, y)`. -/
theorem cauchyCurveKernel_swap (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel z y x = -cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel_def, cauchyCurveKernel_def, ← inv_neg, neg_sub]

/-- Scaling the curve by `c : ℂ` divides the Cauchy kernel by `c`. -/
theorem cauchyCurveKernel_const_mul (c : ℂ) (z : ℝ → ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun t ↦ c * z t) x y = c⁻¹ * cauchyCurveKernel z x y := by
  rw [cauchyCurveKernel_def, cauchyCurveKernel_def, ← mul_sub, mul_inv]

/-- On a linear curve `z t = c * t`, the Cauchy kernel is `c⁻¹ * (x - y)⁻¹`. -/
theorem cauchyCurveKernel_linear (c : ℂ) (x y : ℝ) :
    cauchyCurveKernel (fun t : ℝ ↦ c * (t : ℂ)) x y = c⁻¹ * ((x : ℂ) - y)⁻¹ := by
  rw [cauchyCurveKernel_const_mul, cauchyCurveKernel_def]

/-- On a linear graph `z t = t + I * (L * t)`, the Cauchy kernel is `(1 + I * L)⁻¹ * (x - y)⁻¹`. -/
theorem cauchyCurveKernel_linear_graph (L : ℝ) (x y : ℝ) :
    cauchyCurveKernel (fun t : ℝ ↦ (t : ℂ) + Complex.I * ((L * t : ℝ) : ℂ)) x y =
      (1 + Complex.I * (L : ℂ))⁻¹ * ((x : ℂ) - y)⁻¹ := by
  have hz : (fun t : ℝ ↦ (t : ℂ) + Complex.I * ((L * t : ℝ) : ℂ)) =
      fun t : ℝ ↦ (1 + Complex.I * (L : ℂ)) * (t : ℂ) := by
    ext t; push_cast; ring
  rw [hz, cauchyCurveKernel_linear]

/-- Accretivity `δ * (y - x) ≤ (z y - z x).re` for `x ≤ y` implies the lower bilipschitz bound
`δ * dist x y ≤ ‖z x - z y‖`. -/
theorem mul_dist_le_norm_sub_of_accretive {z : ℝ → ℂ} {δ : ℝ}
    (hz : ∀ ⦃x y : ℝ⦄, x ≤ y → δ * (y - x) ≤ (z y - z x).re) (x y : ℝ) :
    δ * dist x y ≤ ‖z x - z y‖ := by
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy), norm_sub_rev]
    exact (hz hxy).trans (Complex.re_le_norm _)
  · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
    exact (hz hyx).trans (Complex.re_le_norm _)

/-- A Lipschitz graph `z t = t + I * h t` with `h : ℝ → ℝ` `L`-Lipschitz is accretive with
`δ = 1` and Lipschitz with constant `√(1 + L²)`. -/
theorem lipschitzGraph_accretive_and_lipschitz {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    (∀ ⦃x y : ℝ⦄, x ≤ y → (1 : ℝ) * (y - x) ≤
        (((y : ℂ) + Complex.I * (h y : ℂ)) - ((x : ℂ) + Complex.I * (h x : ℂ))).re) ∧
    (∀ x y : ℝ, ‖((x : ℂ) + Complex.I * (h x : ℂ)) - ((y : ℂ) + Complex.I * (h y : ℂ))‖ ≤
        Real.sqrt (1 + (L : ℝ) ^ 2) * dist x y) := by
  refine ⟨fun x y _ ↦ ?_, fun x y ↦ ?_⟩
  · simp [Complex.sub_re, Complex.add_re, Complex.mul_re]
  · have hdiff : ((x : ℂ) + Complex.I * (h x : ℂ)) - ((y : ℂ) + Complex.I * (h y : ℂ)) =
        ((x - y : ℝ) : ℂ) + Complex.I * ((h x - h y : ℝ) : ℂ) := by push_cast; ring
    rw [hdiff]
    have hnorm : ‖((x - y : ℝ) : ℂ) + Complex.I * ((h x - h y : ℝ) : ℂ)‖ =
        Real.sqrt ((x - y) ^ 2 + (h x - h y) ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, one_mul,
        add_zero, zero_add, sq]
    rw [hnorm, ← Real.sqrt_sq dist_nonneg, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hlip : |h x - h y| ≤ (L : ℝ) * |x - y| := by
      simpa only [Real.dist_eq] using hh.dist_le_mul x y
    have hsq : (h x - h y) ^ 2 ≤ (L : ℝ) ^ 2 * (x - y) ^ 2 := by
      calc (h x - h y) ^ 2 = |h x - h y| ^ 2 := (sq_abs _).symm
        _ ≤ ((L : ℝ) * |x - y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        _ = (L : ℝ) ^ 2 * (x - y) ^ 2 := by rw [mul_pow, sq_abs]
    rw [Real.dist_eq, sq_abs]
    nlinarith

/-- **Size estimate for the Cauchy kernel.** If `δ * dist x y ≤ ‖z x - z y‖` with `0 < δ`, then
`‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y` (both sides vanish on the diagonal). -/
theorem norm_cauchyCurveKernel_le {z : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (x y : ℝ) :
    ‖cauchyCurveKernel z x y‖ ≤ δ⁻¹ / dist x y := by
  -- On the diagonal both sides vanish (Lean's `0⁻¹ = 0` convention).
  rcases eq_or_ne x y with rfl | hxy
  · simp [cauchyCurveKernel_self]
  have hd : 0 < dist x y := dist_pos.2 hxy
  rw [cauchyCurveKernel_def, norm_inv, div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ (mul_pos hδ hd) (hlow x y)

/-- **One-variable smoothness estimate for the Cauchy kernel.** If `δ * dist x y ≤ ‖z x - z y‖`
and `‖z x - z y‖ ≤ M * dist x y`, then whenever `2 * dist y y' < dist x y`,
`‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ ≤
(2 * M / δ ^ 2) * dist y y' / dist x y ^ 2`. -/
theorem norm_cauchyCurveKernel_sub_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    {x y y' : ℝ} (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ ≤
      2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have hd : 0 < dist x y := lt_of_le_of_lt (by positivity) hy
  have hd' : dist x y / 2 < dist x y' := by
    have htri := dist_triangle x y' y
    rw [dist_comm y' y] at htri
    linarith
  have h1 : 0 < ‖z x - z y‖ := (mul_pos hδ hd).trans_le (hlow x y)
  have h2 : 0 < ‖z x - z y'‖ :=
    (mul_pos hδ (by linarith)).trans_le (hlow x y')
  have hne1 : z x - z y ≠ 0 := norm_pos_iff.1 h1
  have hne2 : z x - z y' ≠ 0 := norm_pos_iff.1 h2
  have hsub : cauchyCurveKernel z x y - cauchyCurveKernel z x y' =
      (z y - z y') / ((z x - z y) * (z x - z y')) := by
    simp only [cauchyCurveKernel_def]
    field_simp [hne1, hne2]
    ring
  rw [hsub, norm_div, norm_mul]
  have hden : δ ^ 2 * dist x y ^ 2 / 2 ≤ ‖z x - z y‖ * ‖z x - z y'‖ := by
    have hb1 : δ * dist x y ≤ ‖z x - z y‖ := hlow x y
    have hb2 : δ * (dist x y / 2) ≤ ‖z x - z y'‖ :=
      (mul_le_mul_of_nonneg_left hd'.le hδ.le).trans (hlow x y')
    calc δ ^ 2 * dist x y ^ 2 / 2 = (δ * dist x y) * (δ * (dist x y / 2)) := by ring
      _ ≤ ‖z x - z y‖ * ‖z x - z y'‖ :=
          mul_le_mul hb1 hb2 (by positivity) (norm_nonneg _)
  calc ‖z y - z y'‖ / (‖z x - z y‖ * ‖z x - z y'‖)
      ≤ (M * dist y y') / (δ ^ 2 * dist x y ^ 2 / 2) :=
        div_le_div₀ (by have := (norm_nonneg (z y - z y')).trans (hup y y'); positivity)
          (hup y y') (by positivity) hden
    _ = 2 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by ring

/-- **Two-variable smoothness estimate for the Cauchy kernel**, matching
`TauCeti.HasStandardKernel.norm_sub_add_norm_sub_le`. -/
theorem norm_cauchyCurveKernel_sub_add_le {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    {x y y' : ℝ} (hy : 2 * dist y y' < dist x y) :
    ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ +
        ‖cauchyCurveKernel z y x - cauchyCurveKernel z y' x‖ ≤
      4 * M / δ ^ 2 * dist y y' / dist x y ^ 2 := by
  have h1 := norm_cauchyCurveKernel_sub_le hδ hlow hup hy
  have h2 : ‖cauchyCurveKernel z y x - cauchyCurveKernel z y' x‖ =
      ‖cauchyCurveKernel z x y - cauchyCurveKernel z x y'‖ := by
    rw [cauchyCurveKernel_swap z y x, cauchyCurveKernel_swap z y' x, neg_sub_neg, norm_sub_rev]
  rw [h2]
  exact (add_le_add h1 h1).trans_eq (by ring)

/-- **Standard kernel membership.** Any bounded linear operator `T` on `L²(ℝ, F)` represented off
compact supports by the Cauchy kernel of a bilipschitz curve `z` is a Calderón–Zygmund operator
with smoothness exponent `1` and constant `max δ⁻¹ (4 * M / δ²)`. -/
theorem hasStandardKernel_cauchyCurveKernel {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F]
    {T : Lp F 2 (volume : Measure ℝ) →L[ℂ] Lp F 2 (volume : Measure ℝ)}
    {z : ℝ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hlow : ∀ x y, δ * dist x y ≤ ‖z x - z y‖) (hup : ∀ x y, ‖z x - z y‖ ≤ M * dist x y)
    (hrep : ∀ (f : Lp F 2 (volume : Measure ℝ)) (s : Set ℝ), IsCompact s →
      (∀ᵐ x, x ∉ s → f x = 0) → ∀ᵐ x, x ∉ s → T f x = ∫ y, cauchyCurveKernel z x y • f y) :
    HasStandardKernel T (cauchyCurveKernel z)
      ⟨max δ⁻¹ (4 * M / δ ^ 2), le_max_of_le_left (inv_nonneg.2 hδ.le)⟩ 1 where
  exponent_pos := zero_lt_one
  norm_le x y _ := by
    have h := norm_cauchyCurveKernel_le hδ hlow x y
    simp only [Module.finrank_self, pow_one]
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) dist_nonneg)
  norm_sub_add_norm_sub_le x y y' hy := by
    have h := norm_cauchyCurveKernel_sub_add_le hδ hlow hup hy
    have hd : 0 < dist x y := lt_of_le_of_lt (by positivity) hy
    simp only [Module.finrank_self, Nat.cast_one, Real.rpow_one]
    have hpow : dist x y ^ ((1 : ℝ) + 1) = dist x y ^ 2 := by
      rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    refine h.trans ?_
    gcongr
    exact le_max_right _ _
  ae_apply_eq_integral := hrep

section LogarithmicPrimitive

/-- **Right-side logarithmic primitive** for `z' y * cauchyCurveKernel z x y`: on
`uIcc (x + ε) (x + R)`, when `0 < (z y - z x).re` throughout the interval,
`∫ y in (x + ε)..(x + R), z' y * cauchyCurveKernel z x y =
log (z (x + ε) - z x) - log (z (x + R) - z x)`. -/
theorem intervalIntegral_cauchyCurveKernel_mul_deriv_right {z z' : ℝ → ℂ} {x ε R : ℝ}
    (hre : ∀ y ∈ uIcc (x + ε) (x + R), 0 < (z y - z x).re)
    (hderiv : ∀ y ∈ uIcc (x + ε) (x + R), HasDerivAt z (z' y) y)
    (hint : IntervalIntegrable (fun y ↦ z' y * cauchyCurveKernel z x y) volume (x + ε) (x + R)) :
    ∫ y in (x + ε)..(x + R), z' y * cauchyCurveKernel z x y =
      Complex.log (z (x + ε) - z x) - Complex.log (z (x + R) - z x) := by
  have hF : ∀ y ∈ uIcc (x + ε) (x + R),
      HasDerivAt (fun t ↦ -Complex.log (z t - z x)) (z' y * cauchyCurveKernel z x y) y := by
    intro y hy
    have hsub : HasDerivAt (fun t ↦ z t - z x) (z' y) y := (hderiv y hy).sub_const (z x)
    have hlog :=
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inl (hre y hy)))).scomp y hsub
    refine hlog.neg.congr_deriv ?_
    rw [cauchyCurveKernel_def, smul_eq_mul, neg_mul_eq_mul_neg, ← inv_neg, neg_sub]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring

/-- **Left-side logarithmic primitive** for `z' y * cauchyCurveKernel z x y`: on
`uIcc (x - R) (x - ε)`, when `0 < (z x - z y).re` throughout the interval,
`∫ y in (x - R)..(x - ε), z' y * cauchyCurveKernel z x y =
log (z x - z (x - R)) - log (z x - z (x - ε))`. -/
theorem intervalIntegral_cauchyCurveKernel_mul_deriv_left {z z' : ℝ → ℂ} {x ε R : ℝ}
    (hre : ∀ y ∈ uIcc (x - R) (x - ε), 0 < (z x - z y).re)
    (hderiv : ∀ y ∈ uIcc (x - R) (x - ε), HasDerivAt z (z' y) y)
    (hint : IntervalIntegrable (fun y ↦ z' y * cauchyCurveKernel z x y) volume (x - R) (x - ε)) :
    ∫ y in (x - R)..(x - ε), z' y * cauchyCurveKernel z x y =
      Complex.log (z x - z (x - R)) - Complex.log (z x - z (x - ε)) := by
  have hF : ∀ y ∈ uIcc (x - R) (x - ε),
      HasDerivAt (fun t ↦ -Complex.log (z x - z t)) (z' y * cauchyCurveKernel z x y) y := by
    intro y hy
    have hsub : HasDerivAt (fun t ↦ z x - z t) (-z' y) y := (hderiv y hy).const_sub (z x)
    have hlog :=
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inl (hre y hy)))).scomp y hsub
    refine hlog.neg.congr_deriv ?_
    rw [cauchyCurveKernel_def, smul_eq_mul, neg_mul, neg_neg]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring

/-- **Symmetric annular logarithmic evaluation.** Combining the left and right logarithmic
primitives evaluates the sum of integrals of `z' y * cauchyCurveKernel z x y` over
`(x - R)..(x - ε)` and `(x + ε)..(x + R)` as an outer boundary term
`log (z x - z (x - R)) - log (z (x + R) - z x)` plus an inner boundary term
`log (z (x + ε) - z x) - log (z x - z (x - ε))`. -/
theorem intervalIntegral_cauchyCurveKernel_mul_deriv_annulus {z z' : ℝ → ℂ} {x ε R : ℝ}
    (hreL : ∀ y ∈ uIcc (x - R) (x - ε), 0 < (z x - z y).re)
    (hreR : ∀ y ∈ uIcc (x + ε) (x + R), 0 < (z y - z x).re)
    (hderivL : ∀ y ∈ uIcc (x - R) (x - ε), HasDerivAt z (z' y) y)
    (hderivR : ∀ y ∈ uIcc (x + ε) (x + R), HasDerivAt z (z' y) y)
    (hintL : IntervalIntegrable (fun y ↦ z' y * cauchyCurveKernel z x y) volume (x - R) (x - ε))
    (hintR : IntervalIntegrable (fun y ↦ z' y * cauchyCurveKernel z x y) volume (x + ε) (x + R)) :
    (∫ y in (x - R)..(x - ε), z' y * cauchyCurveKernel z x y) +
        (∫ y in (x + ε)..(x + R), z' y * cauchyCurveKernel z x y) =
      (Complex.log (z x - z (x - R)) - Complex.log (z (x + R) - z x)) +
        (Complex.log (z (x + ε) - z x) - Complex.log (z x - z (x - ε))) := by
  rw [intervalIntegral_cauchyCurveKernel_mul_deriv_left hreL hderivL hintL,
    intervalIntegral_cauchyCurveKernel_mul_deriv_right hreR hderivR hintR]
  ring

/-- For a positive real `r` and any `w : ℂ` with `0 < w.re`, `log (r * w) = log r + log w`. -/
private theorem complex_log_ofReal_mul {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 0 < w.re) :
    Complex.log ((r : ℂ) * w) = Complex.log (r : ℂ) + Complex.log w := by
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hwne : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg_r : Complex.arg (r : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hr.le
  have hmem : Complex.arg (r : ℂ) + Complex.arg w ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [harg_r, zero_add]
    exact ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
  exact Complex.log_mul hrne hwne hmem

/-- **Inner-boundary logarithmic cancellation as `ε → 0⁺`.** At any point `x` where `z` has
derivative `d` with `0 < d.re`, the inner logarithmic boundary term
`log (z (x + ε) - z x) - log (z x - z (x - ε))` of
`intervalIntegral_cauchyCurveKernel_mul_deriv_annulus` tends to `0` as `ε → 0⁺`. -/
theorem tendsto_log_sub_log_of_hasDerivAt {z : ℝ → ℂ} {d : ℂ} {x : ℝ}
    (hd : HasDerivAt z d x) (hd_re : 0 < d.re) :
    Tendsto (fun ε : ℝ ↦ Complex.log (z (x + ε) - z x) - Complex.log (z x - z (x - ε)))
      (𝓝[>] 0) (𝓝 0) := by
  have hslope0 := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hslope_pos : Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ * (z (x + ε) - z x)) (𝓝[>] 0) (𝓝 d) := by
    have h := hslope0.mono_left (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun ε hε ↦ ne_of_gt hε)
    refine h.congr fun ε ↦ ?_
    simp [Complex.real_smul]
  have hslope_neg : Tendsto (fun ε : ℝ ↦ (ε : ℂ)⁻¹ * (z x - z (x - ε))) (𝓝[>] 0) (𝓝 d) := by
    have hneg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [neg_zero] using
          (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ neg_ne_zero.2 hε.ne')
    refine (hslope0.comp hneg).congr fun ε ↦ ?_
    simp only [Function.comp_apply, Complex.real_smul, ← sub_eq_add_neg]
    push_cast
    rw [inv_neg, neg_mul, ← mul_neg, neg_sub]
  have hcont : ContinuousAt Complex.log d :=
    (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inl hd_re))).continuousAt
  have hdiff : Tendsto (fun ε : ℝ ↦
      Complex.log ((ε : ℂ)⁻¹ * (z (x + ε) - z x)) -
        Complex.log ((ε : ℂ)⁻¹ * (z x - z (x - ε)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using
      (hcont.tendsto.comp hslope_pos).sub (hcont.tendsto.comp hslope_neg)
  have hev_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ((ε : ℂ)⁻¹ * (z (x + ε) - z x)).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hslope_pos).eventually (Ioi_mem_nhds hd_re)
  have hev_neg : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ((ε : ℂ)⁻¹ * (z x - z (x - ε))).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hslope_neg).eventually (Ioi_mem_nhds hd_re)
  refine hdiff.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hev_pos, hev_neg] with ε (hε : 0 < ε) hp hn
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have h1 : Complex.log (z (x + ε) - z x) =
      Complex.log (ε : ℂ) + Complex.log ((ε : ℂ)⁻¹ * (z (x + ε) - z x)) := by
    rw [← complex_log_ofReal_mul hε hp, ← mul_assoc, mul_inv_cancel₀ hεc, one_mul]
  have h2 : Complex.log (z x - z (x - ε)) =
      Complex.log (ε : ℂ) + Complex.log ((ε : ℂ)⁻¹ * (z x - z (x - ε))) := by
    rw [← complex_log_ofReal_mul hε hn, ← mul_assoc, mul_inv_cancel₀ hεc, one_mul]
  rw [h1, h2]
  ring

end LogarithmicPrimitive

end TauCeti
