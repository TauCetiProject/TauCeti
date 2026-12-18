/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Equation
import TauCeti.Analysis.SpecialFunctions.Bessel.SolutionSpace

/-!
# The fundamental pair of modified Bessel solutions

For every complex order `ν`, the modified Bessel functions `Complex.besselK ν` and
`Complex.besselI ν` span the holomorphic solutions of the modified Bessel equation
`z² w′′ + z w′ − (z² + ν²) w = 0` (DLMF 10.25.1) on every preconnected open subset of the
principal slit plane, including at integer orders, since their Wronskian
`𝒲{K_ν, I_ν} = 1/z` (DLMF 10.28.2, `Complex.besselK_mul_deriv_besselI_sub`) vanishes nowhere.
The span argument is `IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`, as for the
pair `J_ν`, `Y_ν` in `TauCeti.Analysis.SpecialFunctions.Bessel.SolutionSpace`.

## Main results

* `IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_modified_bessel_ode`: every holomorphic
  solution of the modified Bessel equation on a preconnected open subset of the slit plane is
  `a K_ν + b I_ν` there.
* `IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_normalized_modified_bessel_ode`: the same for
  the equation in the normalized form `w′′ + w′/z + (−1 − ν²/z²) w = 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §10.25, §10.28,
  <https://dlmf.nist.gov/10.25>, <https://dlmf.nist.gov/10.28>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Struve/SeriesAndEquations.lean` (`eq_besselK_besselI_of_residual`), with the span argument
replaced by Tau Ceti's span criterion for second-order linear equations.
-/

public section

open Set

/-- The modified Bessel functions `K_ν`, `I_ν` span the holomorphic solutions of the modified
Bessel equation `z² w′′ + z w′ − (z² + ν²) w = 0` on every preconnected open subset of the slit
plane, for every complex order `ν`. -/
theorem IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_modified_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ Complex.slitPlane)
    (ν : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hode : ∀ z ∈ U,
      z ^ 2 * deriv (deriv f) z + z * deriv f z - (z ^ 2 + ν ^ 2) * f z = 0) :
    ∃ a b : ℂ, ∀ z ∈ U, f z = a * Complex.besselK ν z + b * Complex.besselI ν z := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, by simp⟩
  -- The modified Bessel equation is `P w′′ + Q w′ + R w = 0` with `R z = -(z² + ν²)`.
  have hR {g : ℂ → ℂ} {z : ℂ}
      (h : z ^ 2 * deriv (deriv g) z + z * deriv g z - (z ^ 2 + ν ^ 2) * g z = 0) :
      z ^ 2 * deriv (deriv g) z + id z * deriv g z + -(z ^ 2 + ν ^ 2) * g z = 0 := by
    rw [id_eq]
    linear_combination h
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ
    (P := fun z => z ^ 2) (Q := id) (R := fun z => -(z ^ 2 + ν ^ 2))
    (fun z hz => pow_ne_zero 2 (Complex.slitPlane_ne_zero (hUs hz.1)))
    ((Complex.analyticOnNhd_besselK ν).differentiableOn.mono hUs)
    ((Complex.analyticOnNhd_besselI ν).differentiableOn.mono hUs) hf
    (fun z hz => hR (Complex.besselK_ode ν (hUs hz.1)))
    (fun z hz => hR (Complex.besselI_ode ν (hUs hz.1)))
    (fun z hz => hR (hode z hz.1)) hz₀
    (by
      rw [Complex.besselK_mul_deriv_besselI_sub ν (hUs hz₀)]
      exact one_div_ne_zero (Complex.slitPlane_ne_zero (hUs hz₀)))

/-- `K_ν`, `I_ν` span the solutions of `w′′ + w′/z + (−1 − ν²/z²) w = 0` on any preconnected
open subset of the slit plane. -/
theorem IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_normalized_modified_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ Complex.slitPlane)
    (ν : ℂ) (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u U)
    (h : ∀ z ∈ U, deriv^[2] u z + deriv u z / z + (-1 - ν ^ 2 / z ^ 2) * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, u z = A * Complex.besselK ν z + B * Complex.besselI ν z :=
  hU.exists_eq_mul_besselK_add_mul_besselI_of_modified_bessel_ode
    hUc hUs ν hu fun z hz ↦ by
      have hz₀ := Complex.slitPlane_ne_zero (hUs hz)
      have h' := hz₀.add_div_add_sub_div_sq_mul_eq_zero_iff.mp (h z hz)
      rw [Function.iterate_succ_apply', Function.iterate_one] at h'
      linear_combination h'
