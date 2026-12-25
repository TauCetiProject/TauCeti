/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Dilation
public import TauCeti.Analysis.Distribution.SchwartzSpace.RadialWavelet
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Compactly supported radial dyadic wavelets

From `TauCeti.normalizedRadialBump` (`φ₁`) on a finite-dimensional real inner product space `V`
with `n = Module.finrank ℝ V`, we build the smooth compactly supported even mean-zero wavelet
`TauCeti.dyadicWavelet` `ψ = φ₁ - 2⁻ⁿ φ₁(2⁻¹ • ·)`, supported in `closedBall 0 1`, using
`SchwartzMap.dilate`. Unlike `TauCeti.calderonWavelet`, which is compactly supported in
frequency, `dyadicWavelet` is compactly supported in space.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón-Zygmund
  operators*, Ann. of Math. (2) 120 (1984), 371–397.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton Univ. Press (1993), Ch. VII §3.
-/

public section

open MeasureTheory Metric Set SchwartzMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (V) in
/-- The smooth compactly supported radial dyadic wavelet
`ψ(x) = φ₁(x) - 2⁻ⁿ φ₁(2⁻¹ • x)` in `𝓢(V, ℂ)`. -/
noncomputable def dyadicWavelet : 𝓢(V, ℂ) :=
  normalizedRadialBump V - (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) •
    (normalizedRadialBump V).dilate (c := (2 : ℝ)⁻¹) (by norm_num)

/-- Evaluating `dyadicWavelet V`. -/
theorem dyadicWavelet_apply (x : V) :
    dyadicWavelet V x = normalizedRadialBump V x -
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x) := by
  simp only [dyadicWavelet, sub_apply, smul_apply, dilate_apply, smul_eq_mul]

/-- `dyadicWavelet V` is radial. -/
theorem isRadial_dyadicWavelet : (dyadicWavelet V : V → ℂ).IsRadial := by
  intro x y hxy
  have h2 : ‖(2 : ℝ)⁻¹ • x‖ = ‖(2 : ℝ)⁻¹ • y‖ := by simp only [norm_smul, hxy]
  rw [dyadicWavelet_apply, dyadicWavelet_apply, isRadial_normalizedRadialBump hxy,
    isRadial_normalizedRadialBump h2]

/-- `dyadicWavelet V` is even. -/
@[simp]
theorem dyadicWavelet_neg (x : V) : dyadicWavelet V (-x) = dyadicWavelet V x :=
  isRadial_dyadicWavelet.even x

/-- `dyadicWavelet V` is real-valued. -/
@[simp]
theorem im_dyadicWavelet (x : V) : (dyadicWavelet V x).im = 0 := by
  simp only [dyadicWavelet_apply, Complex.sub_im, Complex.im_ofReal_mul, im_normalizedRadialBump,
    mul_zero, sub_self]

/-- `dyadicWavelet V` has topological support contained in `closedBall 0 1`. -/
theorem tsupport_dyadicWavelet_subset_closedBall :
    tsupport (dyadicWavelet V) ⊆ closedBall (0 : V) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnot
  rw [mem_closedBall, dist_zero_right, not_le] at hnot
  have h : ∀ z : V, 1 / 2 < ‖z‖ → normalizedRadialBump V z = 0 := fun z hz ↦ by
    by_contra hne
    have := tsupport_normalizedRadialBump_subset_closedBall (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  refine hx ?_
  rw [dyadicWavelet_apply, h x (by linarith),
    h _ (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)]
  simp only [mul_zero, sub_zero]

/-- `dyadicWavelet V` has compact support. -/
theorem hasCompactSupport_dyadicWavelet : HasCompactSupport (dyadicWavelet V) :=
  (isCompact_closedBall (0 : V) 1).of_isClosed_subset (isClosed_tsupport _)
    tsupport_dyadicWavelet_subset_closedBall

/-- `dyadicWavelet V` has integral `0`. -/
theorem integral_dyadicWavelet : ∫ x : V, dyadicWavelet V x = 0 := by
  simp_rw [dyadicWavelet_apply]
  rw [integral_sub (normalizedRadialBump V).integrable
      (((normalizedRadialBump V).integrable.comp_smul (by norm_num : (2 : ℝ)⁻¹ ≠ 0)).const_mul _),
    integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (normalizedRadialBump V) (2 : ℝ)⁻¹
      (hR := by norm_num),
    integral_normalizedRadialBump]
  simp only [Complex.real_smul, mul_one, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  norm_cast
  field_simp
  ring

end TauCeti
