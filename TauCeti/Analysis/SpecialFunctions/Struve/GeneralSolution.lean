/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Struve.KM
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Inhomogeneous
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Equation
import TauCeti.Analysis.SpecialFunctions.Bessel.K.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Bessel.SolutionSpace

/-!
# General solutions of Struve's equations (DLMF 11.2.11–11.2.17)

Struve's equation `w′′ + w′/z + (1 − ν²/z²) w = (z/2)^{ν−1}/(√π Γ(ν + ½))` (DLMF 11.2.7) has the
particular solutions `𝐇_ν` and `𝐊_ν`, and the homogeneous Bessel equation is spanned by `J_ν`,
`Y_ν` on the slit plane, so the holomorphic solutions on the slit plane are exactly
`𝐇_ν + A J_ν + B Y_ν` (DLMF 11.2.11), equivalently `𝐊_ν + A J_ν + B Y_ν`,
`𝐇_ν + A J_ν + B H⁽¹⁾_ν`, `𝐇_ν + A J_ν + B H⁽²⁾_ν` or `𝐊_ν + A H⁽¹⁾_ν + B H⁽²⁾_ν`
(DLMF 11.2.12–11.2.15). Likewise the modified Struve equation
`w′′ + w′/z − (1 + ν²/z²) w = (z/2)^{ν−1}/(√π Γ(ν + ½))` (DLMF 11.2.9) has the holomorphic
solutions `𝐋_ν + A K_ν + B I_ν`, equivalently `𝐌_ν + A K_ν + B I_ν` (DLMF 11.2.16–11.2.17),
since `K_ν`, `I_ν` span the modified Bessel equation. At `ν ∈ {−½, −3/2, …}` the right side is `0`
and the statements describe the solutions of the homogeneous equations.

## Main results

* `Complex.struve_general_solution`: the general solution `𝐇_ν + A J_ν + B Y_ν` (DLMF 11.2.11).
* `Complex.struve_general_solution_struveK`, `Complex.struve_general_solution_hankelH1`,
  `Complex.struve_general_solution_hankelH2`, `Complex.struve_general_solution_struveK_hankel`:
  the equivalent forms DLMF 11.2.12–11.2.15.
* `Complex.modifiedStruve_general_solution`,
  `Complex.modifiedStruve_general_solution_struveM`: the general solutions
  `𝐋_ν + A K_ν + B I_ν` and `𝐌_ν + A K_ν + B I_ν` (DLMF 11.2.16–11.2.17).

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Chapter 7, §15.3,
  pp. 276–277.
* R. B. Dingle, *Asymptotic Expansions: Their Derivation and Interpretation*, Academic Press,
  1973, Chapter XVIII, §1, p. 371.
* NIST *Digital Library of Mathematical Functions*, §11.2(ii), <https://dlmf.nist.gov/11.2.ii>.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Struve/SeriesAndEquations.lean` (`bessel_inhomogeneous_general_solution`,
`modified_bessel_inhomogeneous_general_solution` and the `isStruveSolutionOn_iff_*` forms of
11.2.11–11.2.17), stated with Tau Ceti's Struve, Bessel and Hankel functions.
-/

public section

open scoped Real

namespace Complex

/-- **The general solution of Struve's equation** (DLMF 11.2.11): a function holomorphic on the
slit plane solves `w′′ + w′/z + (1 − ν²/z²) w = (z/2)^{ν−1}/(√π Γ(ν + ½))` there if and only if
it is `𝐇_ν + A J_ν + B Y_ν` for some constants `A`, `B`. -/
theorem struve_general_solution (ν : ℂ) (w : ℂ → ℂ) (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z + (1 - ν ^ 2 / z ^ 2) * w z =
      (z / 2) ^ (ν - 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹) ↔
    ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = struveH ν z + A * besselJ ν z + B * besselY ν z :=
  isOpen_slitPlane.bessel_general_solution_of_span
    (analyticOnNhd_struveH ν).differentiableOn
    (analyticOnNhd_besselJ ν).differentiableOn (analyticOnNhd_besselY ν).differentiableOn
    (fun z hz ↦ by rw [struveH_ode ν hz, div_eq_mul_inv])
    (fun z hz ↦ (slitPlane_ne_zero hz).add_div_add_sub_div_sq_mul_eq_zero_iff.mpr (by
      linear_combination besselJ_ode ν hz))
    (fun z hz ↦ (slitPlane_ne_zero hz).add_div_add_sub_div_sq_mul_eq_zero_iff.mpr (by
      linear_combination besselY_ode ν hz))
    (isOpen_slitPlane.exists_eq_mul_besselJ_add_mul_besselY_of_normalized_bessel_ode
      (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
      Set.Subset.rfl ν) hw

/-- **The general solution of Struve's equation through `𝐊_ν`** (DLMF 11.2.12): a function
holomorphic on the slit plane solves Struve's equation there if and only if it is
`𝐊_ν + A J_ν + B Y_ν` for some constants `A`, `B`. -/
theorem struve_general_solution_struveK (ν : ℂ) (w : ℂ → ℂ)
    (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z + (1 - ν ^ 2 / z ^ 2) * w z =
      (z / 2) ^ (ν - 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹) ↔
    ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = struveK ν z + A * besselJ ν z + B * besselY ν z := by
  rw [struve_general_solution ν w hw]
  refine ⟨fun ⟨A, B, h⟩ ↦ ⟨A, B + 1, fun z hz ↦ ?_⟩, fun ⟨A, B, h⟩ ↦ ⟨A, B - 1, fun z hz ↦ ?_⟩⟩ <;>
  · rw [h z hz, struveK_def]
    ring

/-- **The general solution of Struve's equation through `H⁽¹⁾_ν`** (DLMF 11.2.13): a function
holomorphic on the slit plane solves Struve's equation there if and only if it is
`𝐇_ν + A J_ν + B H⁽¹⁾_ν` for some constants `A`, `B`. -/
theorem struve_general_solution_hankelH1 (ν : ℂ) (w : ℂ → ℂ)
    (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z + (1 - ν ^ 2 / z ^ 2) * w z =
      (z / 2) ^ (ν - 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹) ↔
    ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = struveH ν z + A * besselJ ν z + B * hankelH1 ν z := by
  rw [struve_general_solution ν w hw]
  refine ⟨fun ⟨A, B, h⟩ ↦ ⟨A + I * B, -I * B, fun z hz ↦ ?_⟩,
    fun ⟨A, B, h⟩ ↦ ⟨A + B, I * B, fun z hz ↦ ?_⟩⟩
  · rw [h z hz, hankelH1_def]
    linear_combination (B * besselY ν z) * I_sq
  · rw [h z hz, hankelH1_def]
    ring

/-- **The general solution of Struve's equation through `H⁽²⁾_ν`** (DLMF 11.2.14): a function
holomorphic on the slit plane solves Struve's equation there if and only if it is
`𝐇_ν + A J_ν + B H⁽²⁾_ν` for some constants `A`, `B`. -/
theorem struve_general_solution_hankelH2 (ν : ℂ) (w : ℂ → ℂ)
    (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z + (1 - ν ^ 2 / z ^ 2) * w z =
      (z / 2) ^ (ν - 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹) ↔
    ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = struveH ν z + A * besselJ ν z + B * hankelH2 ν z := by
  rw [struve_general_solution ν w hw]
  refine ⟨fun ⟨A, B, h⟩ ↦ ⟨A - I * B, I * B, fun z hz ↦ ?_⟩,
    fun ⟨A, B, h⟩ ↦ ⟨A + B, -I * B, fun z hz ↦ ?_⟩⟩
  · rw [h z hz, hankelH2_def]
    linear_combination (B * besselY ν z) * I_sq
  · rw [h z hz, hankelH2_def]
    ring

/-- **The general solution of Struve's equation through `𝐊_ν` and the Hankel functions**
(DLMF 11.2.15): a function holomorphic on the slit plane solves Struve's equation there if and
only if it is `𝐊_ν + A H⁽¹⁾_ν + B H⁽²⁾_ν` for some constants `A`, `B`. -/
theorem struve_general_solution_struveK_hankel (ν : ℂ) (w : ℂ → ℂ)
    (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z + (1 - ν ^ 2 / z ^ 2) * w z =
      (z / 2) ^ (ν - 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹) ↔
    ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = struveK ν z + A * hankelH1 ν z + B * hankelH2 ν z := by
  rw [struve_general_solution ν w hw]
  refine ⟨fun ⟨A, B, h⟩ ↦ ⟨(A - I * (B + 1)) / 2, (A + I * (B + 1)) / 2, fun z hz ↦ ?_⟩,
    fun ⟨A, B, h⟩ ↦ ⟨A + B, I * (A - B) - 1, fun z hz ↦ ?_⟩⟩
  · rw [h z hz, struveK_def, hankelH1_def, hankelH2_def]
    linear_combination ((B + 1) * besselY ν z) * I_sq
  · rw [h z hz, struveK_def, hankelH1_def, hankelH2_def]
    ring

/-- **The general solution of the modified Struve equation** (DLMF 11.2.16): a function
holomorphic on the slit plane solves `w′′ + w′/z − (1 + ν²/z²) w = (z/2)^{ν−1}/(√π Γ(ν + ½))`
there if and only if it is `𝐋_ν + A K_ν + B I_ν` for some constants `A`, `B`. -/
theorem modifiedStruve_general_solution (ν : ℂ) (w : ℂ → ℂ)
    (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z - (1 + ν ^ 2 / z ^ 2) * w z =
      (z / 2) ^ (ν - 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹) ↔
    ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = struveL ν z + A * besselK ν z + B * besselI ν z := by
  have hσ (u : ℂ → ℂ) (z : ℂ) : deriv^[2] u z + deriv u z / z - (1 + ν ^ 2 / z ^ 2) * u z =
      deriv^[2] u z + deriv u z / z + (-1 - ν ^ 2 / z ^ 2) * u z := by
    ring
  simp only [hσ]
  exact isOpen_slitPlane.bessel_general_solution_of_span
    (analyticOnNhd_struveL ν).differentiableOn
    (analyticOnNhd_besselK ν).differentiableOn (analyticOnNhd_besselI ν).differentiableOn
    (fun z hz ↦ by rw [← hσ, struveL_ode ν hz, div_eq_mul_inv])
    (fun z hz ↦ (slitPlane_ne_zero hz).add_div_add_sub_div_sq_mul_eq_zero_iff.mpr (by
      linear_combination besselK_ode ν hz))
    (fun z hz ↦ (slitPlane_ne_zero hz).add_div_add_sub_div_sq_mul_eq_zero_iff.mpr (by
      linear_combination besselI_ode ν hz))
    (isOpen_slitPlane.exists_eq_mul_besselK_add_mul_besselI_of_normalized_modified_bessel_ode
      (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
      Set.Subset.rfl ν) hw

/-- **The general solution of the modified Struve equation through `𝐌_ν`** (DLMF 11.2.17): a
function holomorphic on the slit plane solves the modified Struve equation there if and only if
it is `𝐌_ν + A K_ν + B I_ν` for some constants `A`, `B`. -/
theorem modifiedStruve_general_solution_struveM (ν : ℂ) (w : ℂ → ℂ)
    (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z - (1 + ν ^ 2 / z ^ 2) * w z =
      (z / 2) ^ (ν - 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹) ↔
    ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = struveM ν z + A * besselK ν z + B * besselI ν z := by
  rw [modifiedStruve_general_solution ν w hw]
  refine ⟨fun ⟨A, B, h⟩ ↦ ⟨A, B + 1, fun z hz ↦ ?_⟩, fun ⟨A, B, h⟩ ↦ ⟨A, B - 1, fun z hz ↦ ?_⟩⟩ <;>
  · rw [h z hz, struveM_def]
    ring

end Complex
