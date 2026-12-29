/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Contour.VerticalLineShift
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Vertical integrals of `F(s)/(s - 1)³` for even entire `F` with a triple zero at `1`

Let `F` be entire, symmetric under the reflection `s ↦ 2 - s`, with a zero of order at least
three at `s = 1`, and bounded on the part `|Im s| ≥ 1` of the closed strip between the lines
`Re s = 1` and `Re s = σ`. Then

`∫_ℝ F(σ + iy) / (σ + iy - 1)³ dy = 0`,

that is, `(2πi)⁻¹ ∫_{(σ)} F(s) / (s - 1)³ ds = 0`. This is the vanishing of the central contour
integral in Goldfeld's effective lower bound for class numbers of imaginary quadratic fields:
there `F` is a completed degree-four `L`-function with a zero of order at least three at the
centre of its functional equation.

The quotient `g(s) = F(s)/(s - 1)³` has a removable singularity at `1`, and the reflection makes
`g` odd about `1`: `g(2 - s) = -g(s)`. The bound on `F` makes `g` integrable on vertical lines
and makes its horizontal connectors vanish, so the line of integration can be moved to
`Re s = 1` (`TauCeti.Contour.integral_vertical_eq_of_differentiableOn`), where the integral of
the odd function `y ↦ g(1 + iy)` vanishes. Oesterlé moves the line to `Re s = 1` in the same
way.

## Main results

* `TauCeti.Contour.integral_vertical_div_sub_one_pow_three_eq_zero`: the vanishing of the
  vertical integral of `F(s)/(s - 1)³`, on every vertical line.

## References

* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1984), Astérisque 121–122 (1985), 309–323, §3.1, identity (3.1.1), p. 314.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Topology Interval

namespace TauCeti.Contour

/-- **Vanishing of the central contour integral.** Let `F` be entire with `F(2 - s) = F(s)`,
with a zero of order at least three at `s = 1`, and bounded on the part `|Im s| ≥ 1` of the
closed strip between the lines `Re s = 1` and `Re s = σ`. Then
`∫_ℝ F(σ + iy) / (σ + iy - 1)³ dy = 0`, that is, `(2πi)⁻¹ ∫_{(σ)} F(s) / (s - 1)³ ds = 0`.

On the line `Re s = 1` the integrand is the totalized quotient, which is `0` at `s = 1`; a single
point does not change the integral. -/
theorem integral_vertical_div_sub_one_pow_three_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hrefl : ∀ s, F (2 - s) = F s) (horder : 3 ≤ analyticOrderAt F 1) (σ : ℝ)
    (hbdd : ∃ C : ℝ, ∀ s : ℂ, s.re ∈ [[1, σ]] → 1 ≤ |s.im| → ‖F s‖ ≤ C) :
    ∫ y : ℝ, F (σ + y * I) / (σ + y * I - 1) ^ 3 = 0 := by
  -- The quotient `g(s) = F(s)/(s - 1)³` extends to an entire function.
  have hFan : AnalyticOnNhd ℂ F univ := fun z _ ↦ hF.analyticAt z
  obtain ⟨g, hg, hFg⟩ := hFan.exists_eq_prod_pow_smul {1} (fun _ ↦ 3) (by simpa using horder)
  replace hg : Differentiable ℂ g := differentiableOn_univ.mp hg.differentiableOn
  have hgF (s : ℂ) (hs : s ≠ 1) : g s = F s / (s - 1) ^ 3 := by
    rw [hFg s, Finset.prod_singleton, smul_eq_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hs))]
  obtain ⟨C, hC⟩ := hbdd
  -- Off the real axis `g` is the quotient, so `‖g s‖ ≤ C / |Im s|³` for `|Im s| ≥ 1`.
  have hne {s : ℂ} (hs : s.im ≠ 0) : s ≠ 1 := fun h ↦ hs (by simp [h])
  obtain ⟨B, hB⟩ := exists_norm_le_mul_inv_one_add_sq_of_norm_le_div_abs_im_rpow
    hg.continuous.continuousOn (a := 1) (b := σ) (C := C) (r := 3) (by norm_num)
    fun s hs hs1 ↦ by
      have him : s.im ≠ 0 := by intro h; norm_num [h] at hs1
      rw [Real.rpow_ofNat, hgF s (hne him), norm_div, norm_pow]
      have hle : |s.im| ^ 3 ≤ ‖s - 1‖ ^ 3 := by
        gcongr
        simpa using abs_im_le_norm (s - 1)
      exact div_le_div₀ ((norm_nonneg _).trans (hC s hs hs1)) (hC s hs hs1)
        (by positivity) hle
  -- Move the line of integration to `Re s = 1`.
  have hshift : ∫ y : ℝ, g (σ + y * I) = ∫ y : ℝ, g (1 + y * I) := by
    rcases le_total 1 σ with h | h
    · simpa using integral_vertical_eq_of_norm_le_inv_one_add_sq h hg.continuous.continuousOn
        hg.differentiableOn fun z h₁ h₂ ↦ hB z (by rw [uIcc_of_le h]; exact ⟨h₁, h₂⟩)
    · simpa using (integral_vertical_eq_of_norm_le_inv_one_add_sq h hg.continuous.continuousOn
        hg.differentiableOn fun z h₁ h₂ ↦
          hB z (by rw [uIcc_comm, uIcc_of_le h]; exact ⟨h₁, h₂⟩)).symm
  -- On `Re s = 1` the reflection makes `y ↦ g(1 + iy)` odd.
  have hodd : ∫ y : ℝ, g (1 + y * I) = 0 := by
    refine integral_eq_zero_of_odd ?_
    filter_upwards [Measure.ae_ne volume 0] with y hy
    have h2 : 1 + ((-y : ℝ) : ℂ) * I = 2 - (1 + y * I) := by push_cast; ring
    rw [h2, hgF _ (hne (by simpa using hy)), hgF _ (hne (by simpa using hy)), hrefl]
    ring
  rw [← hodd, ← hshift]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with y hy
  rw [hgF _ (hne (by simpa using hy))]

end TauCeti.Contour
