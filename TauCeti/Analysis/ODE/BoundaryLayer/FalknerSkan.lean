/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Normalization of the Falkner–Skan equation

In the similarity coordinate without the factor `√((m + 1) / 2)`, the coefficient
of the third derivative is `2 - β`, where `β = 2m / (m + 1)`. Rescaling the argument
and amplitude together preserves the velocity normalization. A profile with distinct
wall and far-field velocities determines the coefficient uniquely, so the same profile
can solve both equations only in the stagnation-point case `β = 1`.
-/

public section

open Filter Set Topology Real

namespace TauCeti

/-- The Falkner–Skan residual with third-derivative coefficient `c` and pressure parameter
`β`. The standard similarity coordinate corresponds to `c = 1`. -/
noncomputable def falknerSkanResidual (c β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  c * iteratedDeriv 3 f x + f x * iteratedDeriv 2 f x + β * (1 - deriv f x ^ 2)

/-- A simultaneous dilation of the argument and inverse dilation of the amplitude
multiplies the effective third-derivative coefficient by the square of the scale. -/
theorem falknerSkanResidual_dilate (c β : ℝ) (f : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    falknerSkanResidual c β (fun t ↦ f (a * t) / a) x =
      falknerSkanResidual (c * a ^ 2) β f (a * x) := by
  simp only [falknerSkanResidual, ← iteratedDeriv_one, iteratedDeriv_div_const,
    iteratedDeriv_comp_mul_left, smul_eq_mul]
  field_simp

/-- The standard equation in the scaled variable is equivalent to the equation with
coefficient `2 - β` in the unscaled variable. -/
theorem falknerSkanResidual_sqrt_iff {β : ℝ} (hβ : β < 2) (f : ℝ → ℝ) :
    (∀ x > 0, falknerSkanResidual 1 β (fun t ↦ f (√(2 - β) * t) / √(2 - β)) x = 0) ↔
      ∀ x > 0, falknerSkanResidual (2 - β) β f x = 0 := by
  have ha := Real.sqrt_pos.2 (sub_pos.2 hβ)
  simp only [falknerSkanResidual_dilate _ _ _ ha.ne', one_mul, Real.sq_sqrt (sub_pos.2 hβ).le]
  exact ⟨fun h x hx ↦ by simpa only [mul_div_cancel₀ _ ha.ne'] using h _ (div_pos hx ha),
    fun h x hx ↦ h _ (mul_pos ha hx)⟩

/-- A velocity that tends to a value different from its wall value has nonzero
second derivative somewhere in the open half-line. Otherwise all secant slopes
from the wall coincide, while their limit at infinity is zero. -/
theorem exists_deriv_deriv_ne_zero_of_tendsto {v : ℝ → ℝ} {L : ℝ}
    (hc : ContinuousWithinAt v (Ici 0) 0) (hv : DifferentiableOn ℝ v (Ioi 0))
    (hw : DifferentiableOn ℝ (deriv v) (Ioi 0))
    (hlim : Tendsto v atTop (𝓝 L)) (hne : v 0 ≠ L) :
    ∃ x > 0, deriv (deriv v) x ≠ 0 := by
  by_contra! hz
  have hs (x : ℝ) (hx : 0 < x) :
      (v x - v 0) / x = deriv v 1 := by
    have hcont : ContinuousOn v (Icc 0 x) := by
      intro y hy
      rcases hy.1.eq_or_lt with rfl | hy'
      · exact hc.mono Icc_subset_Ici_self
      · exact (hv.differentiableAt (isOpen_Ioi.mem_nhds hy')).continuousAt.continuousWithinAt
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope v hx hcont (hv.mono Ioo_subset_Ioi_self)
    rw [sub_zero] at he
    rw [← he]
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hw
      (fun _ hx ↦ hz _ hx) hy.1 one_pos
  have hzero := (hlim.sub (tendsto_const_nhds (x := v 0))).div_atTop tendsto_id
  have he := tendsto_nhds_unique (hzero.congr' (eventually_gt_atTop 0 |>.mono hs))
    tendsto_const_nhds
  apply hne
  apply tendsto_nhds_unique _ hlim
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun x hx ↦ ?_)
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp ((hs x hx).trans he.symm)).resolve_right hx.ne')).symm

/-- With a nonzero third derivative somewhere, a single profile cannot solve two
Falkner–Skan equations differing only in their third-derivative coefficient. -/
theorem falknerSkanResidual_coeff_unique {c d β : ℝ} {f : ℝ → ℝ}
    (hne : ∃ x > 0, iteratedDeriv 3 f x ≠ 0)
    (h : ∀ x > 0, falknerSkanResidual c β f x = 0)
    (k : ∀ x > 0, falknerSkanResidual d β f x = 0) : c = d := by
  obtain ⟨x, hx, hn⟩ := hne
  unfold falknerSkanResidual at h k
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (c - d) * iteratedDeriv 3 f x = 0 by
    linear_combination h x hx - k x hx)).resolve_right hn

/-- If the third derivative is nonzero somewhere, the standard and unscaled
equations for the same profile coincide at a standard solution exactly at `β = 1`. -/
theorem falknerSkanResidual_unscaled_iff {f : ℝ → ℝ} {β : ℝ}
    (hne : ∃ x > 0, iteratedDeriv 3 f x ≠ 0)
    (h : ∀ x > 0, falknerSkanResidual 1 β f x = 0) :
    (∀ x > 0, falknerSkanResidual (2 - β) β f x = 0) ↔ β = 1 := by
  constructor
  · intro k
    linarith [falknerSkanResidual_coeff_unique hne h k]
  · rintro rfl
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using h

end TauCeti
