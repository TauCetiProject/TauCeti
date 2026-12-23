/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.RadialWavelet
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Compactly supported radial dyadic wavelets for the `T(1)` theorem

From `TauCeti.normalizedRadialBump` (`φ₁`) on a finite-dimensional real inner product space `V`
with `n = Module.finrank ℝ V`, we build the smooth compactly supported even mean-zero wavelet
`TauCeti.dyadicWavelet` `ψ = φ₁ - 2⁻ⁿ φ₁(2⁻¹ • ·)`, supported in `closedBall 0 1`.
Reference: David–Journé, Ann. of Math. **120** (1984), 371–397.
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
  let f : V → ℂ := fun x ↦
    normalizedRadialBump V x -
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x)
  have hcomp_half : HasCompactSupport (fun x : V ↦ normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) :=
    hasCompactSupport_normalizedRadialBump.comp_homeomorph
      (Homeomorph.smulOfNeZero (2 : ℝ)⁻¹ (by norm_num))
  have hc : HasCompactSupport f :=
    hasCompactSupport_normalizedRadialBump.sub hcomp_half.mul_left
  have hcd : ContDiff ℝ (⊤ : ℕ∞) f :=
    (normalizedRadialBump V).smooth ⊤ |>.sub
      (contDiff_const.mul (((normalizedRadialBump V).smooth ⊤).comp
        (contDiff_const.smul contDiff_id)))
  hc.toSchwartzMap hcd

/-- Evaluating `dyadicWavelet V`. -/
theorem dyadicWavelet_apply (x : V) :
    dyadicWavelet V x = normalizedRadialBump V x -
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x) :=
  (rfl)

/-- `dyadicWavelet V` is even. -/
@[simp]
theorem dyadicWavelet_neg (x : V) : dyadicWavelet V (-x) = dyadicWavelet V x := by
  simp only [dyadicWavelet_apply, normalizedRadialBump_neg, smul_neg]

/-- `dyadicWavelet V` has topological support contained in `closedBall 0 1`. -/
theorem tsupport_dyadicWavelet_subset_closedBall :
    tsupport (dyadicWavelet V) ⊆ closedBall (0 : V) 1 := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  by_contra hnot
  rw [mem_closedBall, dist_zero_right, not_le] at hnot
  have h : ∀ z : V, 1 / 2 < ‖z‖ → normalizedRadialBump V z = 0 := fun z hz ↦ by
    by_contra hne
    have := tsupport_normalizedRadialBump_subset_closedBall (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at this; linarith
  refine hx ?_
  rw [dyadicWavelet_apply, h x (by linarith), h _ (by rw [norm_smul]; norm_num; linarith)]
  simp

/-- `dyadicWavelet V` has compact support. -/
theorem hasCompactSupport_dyadicWavelet : HasCompactSupport (dyadicWavelet V) :=
  (isCompact_closedBall (0 : V) 1).of_isClosed_subset (isClosed_tsupport _)
    tsupport_dyadicWavelet_subset_closedBall

/-- `dyadicWavelet V` has integral `0`. -/
theorem integral_dyadicWavelet : ∫ x : V, dyadicWavelet V x = 0 := by
  have hhalf_int : Integrable (fun x : V ↦
      (((2 : ℝ) ^ (-(Module.finrank ℝ V : ℤ)) : ℝ) : ℂ) *
        normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) volume := by
    have hcomp : HasCompactSupport (fun x : V ↦ normalizedRadialBump V ((2 : ℝ)⁻¹ • x)) :=
      hasCompactSupport_normalizedRadialBump.comp_homeomorph
        (Homeomorph.smulOfNeZero (2 : ℝ)⁻¹ (by norm_num))
    exact (((normalizedRadialBump V).continuous.comp
      (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport hcomp).const_mul _
  simp_rw [dyadicWavelet_apply]
  rw [integral_sub (normalizedRadialBump V).integrable hhalf_int, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (normalizedRadialBump V) (2 : ℝ)⁻¹
      (hR := by norm_num),
    integral_normalizedRadialBump]
  simp only [Complex.real_smul, mul_one, zpow_neg, zpow_natCast, inv_pow, inv_inv]
  norm_cast
  field_simp
  ring

end TauCeti
