/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.SpecialFunctions.Zonal.Polynomial
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Radial
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.SpecialFunctions.Zonal.Harmonic

/-!
# Radial functions are orthogonal to the zonal polynomials of positive degree

For `x ≠ 0` in `ℝⁿ` let `cos γ = ⟪x, y⟫ / (‖x‖ ‖y‖)` be the cosine of the angle between `x` and
`y`. In dimension `n ≠ 1`, for the zonal polynomial `ω_{n,l}` (`TauCeti.zonalPolynomial`) of degree
`l ≠ 0` and every radial weight `w`,

`∫ w(‖y‖) ω_{n,l}(cos γ) dy = 0`.

Indeed `‖y‖ˡ ω_{n,l}(cos γ)` is a harmonic polynomial in `y` which vanishes at the origin, so its
integral against a radial weight is zero by the mean-value property. For `n = 3` these integrals
are the moments of a radial density in the multipole expansion.

## Main statements

* `TauCeti.integral_fun_norm_mul_zonalPolynomial_eq_zero`: the integral vanishes.

## References

* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Chapter 5.
-/

public section

open InnerProductSpace MeasureTheory Polynomial Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

/-- **Radial functions are orthogonal to the zonal polynomials of positive degree.** For `n ≠ 1`,
`l ≠ 0` and `x ≠ 0`, the integral of `w(‖y‖) ω_{n,l}(⟪x, y⟫ / (‖x‖ ‖y‖))` vanishes, for every
weight `w : ℝ → ℝ`. If the integrand is not integrable, this is the convention for the Bochner
integral. -/
theorem integral_fun_norm_mul_zonalPolynomial_eq_zero (hn : n ≠ 1) {l : ℕ} (hl : l ≠ 0)
    (w : ℝ → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ y, w ‖y‖ * (zonalPolynomial n l).eval (⟪x, y⟫ / (‖x‖ * ‖y‖)) ∂μ = 0 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hx (Subsingleton.elim x 0)
  have hn2 : 2 ≤ n := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x, 0, hx⟩⟩
  set η := ‖x‖⁻¹ • x
  have hη : ‖η‖ = 1 := by simpa using norm_smul_inv_norm (𝕜 := ℝ) hx
  have hmem := MvPolynomial.mem_harmonicSubmodule_iff.1
    (zonalHarmonic_mem_harmonicSubmodule hn2 l hη)
  have hu := (MvPolynomial.harmonicOnNhd_eval_euclidean_iff _).2 hmem.2
  have hu0 : MvPolynomial.eval (fun i ↦ (0 : EuclideanSpace ℝ (Fin n)) i)
      (zonalHarmonic n l η) = 0 := by
    simpa [hl] using hmem.1.eval_smul 0 fun _ ↦ 0
  -- away from the origin the integrand is a radial weight times the zonal harmonic
  have hae : (fun y ↦ w ‖y‖ * (zonalPolynomial n l).eval (⟪x, y⟫ / (‖x‖ * ‖y‖))) =ᵐ[μ]
      fun y ↦ (w ‖y - 0‖ / ‖y - 0‖ ^ l) •
        MvPolynomial.eval (fun i ↦ y i) (zonalHarmonic n l η) := by
    filter_upwards [Measure.ae_ne μ 0] with y hy
    have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [eval_zonalHarmonic_of_ne_zero hn2 l η hy, real_inner_smul_left, sub_zero, smul_eq_mul,
      show ‖x‖⁻¹ * ⟪x, y⟫ / ‖y‖ = ⟪x, y⟫ / (‖x‖ * ‖y‖) by field_simp]
    field_simp
  rw [integral_congr_ae hae]
  by_cases hint : Integrable (fun y ↦ (w ‖y - 0‖ / ‖y - 0‖ ^ l) •
      MvPolynomial.eval (fun i ↦ y i) (zonalHarmonic n l η)) μ
  · rw [hu.integral_fun_norm_sub_smul (fun r ↦ w r / r ^ l) 0 hint, hu0, smul_zero]
  · exact integral_undef hint

end TauCeti
