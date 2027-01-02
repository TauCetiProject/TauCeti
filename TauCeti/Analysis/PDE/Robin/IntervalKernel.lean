/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Robin.HeatKernel
import TauCeti.Analysis.PDE.Robin.SmallTime
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine

/-!
# The Robin heat kernel as a function of the boundary data

`TauCeti.robinHeatKernel φ eig` is the heat kernel of `∂_t = ½ ∂²_x` on `[0, L]` with the boundary
conditions `u'(0) = μ u(0)` and `u'(L) = ν u(L)`, written as a series in a chosen Robin eigenbasis.
Its values at positive times and at points of `[0, L]` do not depend on the eigenbasis. This file
defines the kernel `TauCeti.intervalRobinHeatKernel L μ ν` that depends only on the length and the
boundary data: it has these values, and it is zero at the other arguments. So it is a measurable
function on `ℝ × ℝ × ℝ`, as needed for the kernel of a stochastic convolution.

The bounds of this file are uniform in the starting point: the kernel is bounded on
`[t₁, t₂] × ℝ × ℝ` for `t₁ > 0`, and `∫₀ᵀ ∫₀ᴸ p_(κt)(x, y)² dy dt` is bounded in `x`. The kernel
itself is not claimed to be nonnegative.

## Main definitions

* `TauCeti.intervalRobinHeatKernel L μ ν t x y`: the kernel.

## Main results

* `TauCeti.IsRobinEigenbasis.intervalRobinHeatKernel_eq`: the value as the sum of the eigenfunction
  series in any Robin eigenbasis.
* `TauCeti.measurable_intervalRobinHeatKernel`, `TauCeti.continuousOn_intervalRobinHeatKernel`:
  joint measurability, and joint continuity on `(0, ∞) × [0, L]²`.
* `TauCeti.integral_intervalRobinHeatKernel_mul`: the Chapman–Kolmogorov identity.
* `TauCeti.integral_intervalRobinHeatKernel_mul_exp`: for `μ = ν = c` the heat flow multiplies
  `exp (c x)` by `exp (c² t / 2)`.
* `TauCeti.exists_abs_intervalRobinHeatKernel_le`,
  `TauCeti.exists_lintegral_enorm_intervalRobinHeatKernel_sq_le`: the bounds.
* `TauCeti.integrable_intervalRobinHeatKernel`: integrability in the second point.

## References

* G. Barraquand, I. Corwin, Z. Yang, *Stationary measures for integrable polymers on a strip*,
  Invent. Math. 237 (2024), arXiv:2306.05983, Definition 4.1 and (100)–(101).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {L μ ν t r x y : ℝ}

open scoped Classical in
/-- The **Robin heat kernel of the interval** `[0, L]`: the heat kernel `p_t(x, y)` of
`∂_t = ½ ∂²_x` on `[0, L]` with the boundary conditions `u'(0) = μ u(0)` and `u'(L) = ν u(L)`, for
`t > 0` and `x, y ∈ [0, L]`, and zero at all other arguments. In terms of any Robin eigenbasis it is
`TauCeti.robinHeatKernel` (`TauCeti.IsRobinEigenbasis.intervalRobinHeatKernel_eq`). It is meant for
`L > 0`; for `L ≤ 0` it is zero. -/
def intervalRobinHeatKernel (L μ ν t x y : ℝ) : ℝ :=
  if h : 0 < L ∧ 0 < t ∧ x ∈ Icc 0 L ∧ y ∈ Icc 0 L then
    robinHeatKernel (exists_isRobinEigenbasis h.1 μ ν).choose
      (exists_isRobinEigenbasis h.1 μ ν).choose_spec.choose t x y
  else 0

/-- **The eigenfunction series.** At positive times and points of `[0, L]` the kernel is the
Robin heat kernel of any Robin eigenbasis for the same data. -/
theorem IsRobinEigenbasis.intervalRobinHeatKernel_eq {φ : ℕ → ℝ → ℝ} {eig : ℕ → ℝ}
    (h : IsRobinEigenbasis L μ ν φ eig) (ht : 0 < t) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    intervalRobinHeatKernel L μ ν t x y = robinHeatKernel φ eig t x y := by
  rw [intervalRobinHeatKernel, dite_eq_left ⟨h.pos, ht, hx, hy⟩]
  exact (exists_isRobinEigenbasis h.pos μ ν).choose_spec.choose_spec.robinHeatKernel_eq h hx hy

/-- The kernel is zero at times `t ≤ 0`. -/
@[simp]
theorem intervalRobinHeatKernel_of_nonpos (ht : t ≤ 0) : intervalRobinHeatKernel L μ ν t x y = 0 :=
  dite_eq_right fun h ↦ h.2.1.not_ge ht

/-- The kernel is zero if the first point is not in `[0, L]`. -/
@[simp]
theorem intervalRobinHeatKernel_of_notMem_left (hx : x ∉ Icc 0 L) :
    intervalRobinHeatKernel L μ ν t x y = 0 :=
  dite_eq_right fun h ↦ hx h.2.2.1

/-- The kernel is zero if the second point is not in `[0, L]`. -/
@[simp]
theorem intervalRobinHeatKernel_of_notMem_right (hy : y ∉ Icc 0 L) :
    intervalRobinHeatKernel L μ ν t x y = 0 :=
  dite_eq_right fun h ↦ hy h.2.2.2

/-- The kernel is zero for an interval of length `L ≤ 0`. -/
@[simp]
theorem intervalRobinHeatKernel_of_length_nonpos (hL : L ≤ 0) :
    intervalRobinHeatKernel L μ ν t x y = 0 :=
  dite_eq_right fun h ↦ h.1.not_ge hL

/-- The kernel is symmetric in its two space variables. -/
theorem intervalRobinHeatKernel_comm (L μ ν t x y : ℝ) :
    intervalRobinHeatKernel L μ ν t x y = intervalRobinHeatKernel L μ ν t y x := by
  by_cases h : 0 < L ∧ 0 < t ∧ x ∈ Icc 0 L ∧ y ∈ Icc 0 L
  · obtain ⟨φ, eig, hφ⟩ := exists_isRobinEigenbasis h.1 μ ν
    rw [hφ.intervalRobinHeatKernel_eq h.2.1 h.2.2.1 h.2.2.2,
      hφ.intervalRobinHeatKernel_eq h.2.1 h.2.2.2 h.2.2.1, robinHeatKernel_comm]
  · rw [intervalRobinHeatKernel, intervalRobinHeatKernel, dite_eq_right h,
      dite_eq_right fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.2, h'.2.2.1⟩]

/-- The kernel is jointly continuous on `(0, ∞) × [0, L]²`. -/
theorem continuousOn_intervalRobinHeatKernel (L μ ν : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ intervalRobinHeatKernel L μ ν p.1 p.2.1 p.2.2)
      (Ioi 0 ×ˢ (Icc 0 L ×ˢ Icc 0 L)) := by
  rcases le_or_gt L 0 with hL | hL
  · simpa [hL] using continuousOn_const
  · obtain ⟨φ, eig, h⟩ := exists_isRobinEigenbasis hL μ ν
    exact h.continuousOn_robinHeatKernel.congr fun p hp ↦
      h.intervalRobinHeatKernel_eq hp.1 hp.2.1 hp.2.2

/-- The kernel is jointly measurable in the time and the two points. -/
theorem measurable_intervalRobinHeatKernel (L μ ν : ℝ) :
    Measurable fun p : ℝ × ℝ × ℝ ↦ intervalRobinHeatKernel L μ ν p.1 p.2.1 p.2.2 := by
  convert (continuousOn_intervalRobinHeatKernel L μ ν).measurable_indicator
    (measurableSet_Ioi.prod (measurableSet_Icc.prod measurableSet_Icc)) using 1
  refine (indicator_eq_self.2 fun p hp ↦ ?_).symm
  by_contra h
  simp only [mem_prod, mem_Ioi, not_and_or, not_lt] at h
  rcases h with h | h | h <;> exact hp (by simp [h])

/-- Measurability of the kernel along measurable functions. -/
@[fun_prop]
theorem _root_.Measurable.intervalRobinHeatKernel {α : Type*} [MeasurableSpace α]
    {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun a ↦ intervalRobinHeatKernel L μ ν (f a) (g a) (h a) :=
  (measurable_intervalRobinHeatKernel L μ ν).comp (hf.prodMk (hg.prodMk hh))

/-- **The Chapman–Kolmogorov identity** `∫₀ᴸ p_r(x, z) p_t(z, y) dz = p_(r+t)(x, y)` for `r, t > 0`
and all `x, y`. -/
theorem integral_intervalRobinHeatKernel_mul (hr : 0 < r) (ht : 0 < t) :
    ∫ z in (0 : ℝ)..L, intervalRobinHeatKernel L μ ν r x z * intervalRobinHeatKernel L μ ν t z y =
      intervalRobinHeatKernel L μ ν (r + t) x y := by
  by_cases hL : 0 < L
  swap
  · simp [not_lt.1 hL]
  by_cases hx : x ∈ Icc 0 L
  swap
  · simp [hx]
  by_cases hy : y ∈ Icc 0 L
  swap
  · simp [hy]
  obtain ⟨φ, eig, h⟩ := exists_isRobinEigenbasis hL μ ν
  rw [h.intervalRobinHeatKernel_eq (add_pos hr ht) hx hy, ← h.integral_robinHeatKernel_mul hr ht hx
    hy]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hL.le] at hz
  simp only [h.intervalRobinHeatKernel_eq hr hx hz, h.intervalRobinHeatKernel_eq ht hz hy]

/-- **The exponential eigenfunction.** For `μ = ν = c` and `t > 0` the Robin heat flow multiplies
`exp (c x)` by `exp (c² t / 2)`. For `c = 0`, the Neumann problem, this is conservation of mass. -/
theorem integral_intervalRobinHeatKernel_mul_exp (hL : 0 < L) (c : ℝ) (ht : 0 < t)
    (hx : x ∈ Icc 0 L) :
    ∫ y in (0 : ℝ)..L, intervalRobinHeatKernel L c c t x y * Real.exp (c * y) =
      Real.exp (c ^ 2 * t / 2) * Real.exp (c * x) := by
  obtain ⟨φ, eig, h⟩ := exists_isRobinEigenbasis hL c c
  rw [← h.integral_robinHeatKernel_mul_exp ht hx]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hL.le] at hy
  simp only [h.intervalRobinHeatKernel_eq ht hx hy]

/-- On a compact interval of positive times the kernel is bounded, uniformly in the two points. -/
theorem exists_abs_intervalRobinHeatKernel_le (L μ ν : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁) (t₂ : ℝ) :
    ∃ C : ℝ≥0, ∀ t ∈ Icc t₁ t₂, ∀ x y, |intervalRobinHeatKernel L μ ν t x y| ≤ C := by
  have hcont := (continuousOn_intervalRobinHeatKernel L μ ν).mono
    (prod_mono_left fun t (ht : t ∈ Icc t₁ t₂) ↦ ht₁.trans_le ht.1)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn hcont
  refine ⟨C.toNNReal, fun t ht x y ↦ ?_⟩
  by_cases hx : x ∈ Icc 0 L
  swap
  · simp [hx]
  by_cases hy : y ∈ Icc 0 L
  swap
  · simp [hy]
  exact (hC (t, x, y) ⟨ht, hx, hy⟩).trans (Real.le_coe_toNNReal C)

/-- **The energy of the kernel.** For every diffusivity `κ` and every `T` the integral
`∫₀ᵀ ∫₀ᴸ p_(κt)(x, y)² dy dt` is bounded uniformly in the starting point `x`. -/
theorem exists_lintegral_enorm_intervalRobinHeatKernel_sq_le (L μ ν κ T : ℝ) :
    ∃ C : ℝ≥0, ∀ x, ∫⁻ t in Ioc 0 T, ∫⁻ y in Icc 0 L,
      ‖intervalRobinHeatKernel L μ ν (κ * t) x y‖ₑ ^ 2 ≤ C := by
  rcases le_or_gt L 0 with hL | hL
  · exact ⟨0, by simp [hL]⟩
  rcases le_or_gt κ 0 with hκ | hκ
  · refine ⟨0, fun x ↦ (setLIntegral_eq_zero measurableSet_Ioc fun t ht ↦ ?_).le⟩
    simp [mul_nonpos_of_nonpos_of_nonneg hκ ht.1.le]
  obtain ⟨φ, eig, h⟩ := exists_isRobinEigenbasis hL μ ν
  obtain ⟨C, hC⟩ := h.exists_lintegral_integral_robinHeatKernel_sq_le (κ * T)
  refine ⟨κ⁻¹.toNNReal * C.toNNReal, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc 0 L
  swap
  · simp [hx]
  rcases lt_or_ge T 0 with hT | hT
  · simp [hT.le]
  have hκT : 0 ≤ κ * T := by positivity
  have hscale := setLIntegral_comp_mul_add_uIoc
    (fun t ↦ ∫⁻ y in Icc 0 L, ‖intervalRobinHeatKernel L μ ν t x y‖ₑ ^ 2) hκ.ne' 0 0 T
  simp only [mul_zero, add_zero, uIoc_of_le hT, uIoc_of_le hκT, abs_of_pos (inv_pos.2 hκ)] at hscale
  rw [hscale, ENNReal.coe_mul]
  refine mul_le_mul_right (le_trans (setLIntegral_mono_ae' measurableSet_Ioc
    (.of_forall fun t ht ↦ ?_)) (hC x hx)) _
  -- at a fixed time the kernel is continuous in the second point
  have hcont : ContinuousOn (fun y ↦ robinHeatKernel φ eig t x y ^ 2) (Icc 0 L) :=
    (h.continuousOn_robinHeatKernel.comp (f := fun y ↦ (t, x, y)) (by fun_prop)
      fun _ hy ↦ ⟨ht.1, hx, hy⟩).pow 2
  rw [intervalIntegral.integral_of_le hL.le, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc (.of_forall fun _ ↦ sq_nonneg _)]
  refine (setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_).le
  simp only [h.intervalRobinHeatKernel_eq ht.1 hx hy, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The kernel is integrable in the second point for every measure that is finite on `[0, L]`. -/
theorem integrable_intervalRobinHeatKernel {m : Measure ℝ} (hm : m (Icc 0 L) ≠ ∞) (μ ν t x : ℝ) :
    Integrable (intervalRobinHeatKernel L μ ν t x) m := by
  rcases le_or_gt t 0 with ht | ht
  · exact (integrable_zero ℝ ℝ m).congr (.of_forall fun y ↦ by simp [ht])
  · obtain ⟨C, hC⟩ := exists_abs_intervalRobinHeatKernel_le L μ ν ht t
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).1
      (Measure.integrableOn_of_bounded hm (Measurable.intervalRobinHeatKernel measurable_const
        measurable_const measurable_id).aestronglyMeasurable
          (.of_forall fun y ↦ hC t ⟨le_rfl, le_rfl⟩ x y))
    by_contra h
    exact hy (intervalRobinHeatKernel_of_notMem_right h)

end TauCeti
