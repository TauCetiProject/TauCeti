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
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Equation
import TauCeti.Analysis.SpecialFunctions.Bessel.K.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Bessel.SolutionSpace

/-!
# General solutions of Struve's equations (DLMF 11.2.11–11.2.17)

For `σ ∈ ℂ` and an order `ν`, consider the inhomogeneous Bessel-type equation
`w′′ + w′/z + (σ − ν²/z²) w = g` on an open set. By linearity, if `w₀` is one holomorphic
solution, a holomorphic `w` solves it exactly when `w − w₀` solves the homogeneous equation
(superposition; `σ = 1` is Bessel's equation and `σ = −1` the modified one).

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

* `IsOpen.inhomogeneous_bessel_iff_homogeneous_sub`: superposition for
  `w′′ + w′/z + (σ − ν²/z²) w = g`.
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

open Set Filter Topology
open scoped Real

/-- **Superposition** for the Bessel-type equation `w′′ + w′/z + (σ − ν²/z²) w = g` on an open
set `U`: if `w₀` is holomorphic on `U` and solves it there, then a function `w` holomorphic on `U`
solves it on `U` exactly when `w − w₀` solves the homogeneous equation on `U`. -/
theorem IsOpen.inhomogeneous_bessel_iff_homogeneous_sub {U : Set ℂ} (hU : IsOpen U) (σ ν : ℂ)
    {g w w₀ : ℂ → ℂ} (hw : DifferentiableOn ℂ w U) (hw₀ : DifferentiableOn ℂ w₀ U)
    (h₀ : ∀ z ∈ U, deriv^[2] w₀ z + deriv w₀ z / z + (σ - ν ^ 2 / z ^ 2) * w₀ z = g z) :
    (∀ z ∈ U, deriv^[2] w z + deriv w z / z + (σ - ν ^ 2 / z ^ 2) * w z = g z) ↔
      ∀ z ∈ U, deriv^[2] (w - w₀) z + deriv (w - w₀) z / z +
        (σ - ν ^ 2 / z ^ 2) * (w - w₀) z = 0 := by
  refine forall₂_congr fun z hz ↦ ?_
  have ha := hw.analyticOnNhd hU z hz
  have ha₀ := hw₀.analyticOnNhd hU z hz
  have h := h₀ z hz
  simp only [← iteratedDeriv_eq_iterate] at h ⊢
  rw [iteratedDeriv_sub ha.contDiffAt ha₀.contDiffAt,
    deriv_sub ha.differentiableAt ha₀.differentiableAt, Pi.sub_apply, ← h]
  constructor <;> intro h' <;> linear_combination h'

namespace Complex

/-- The Bessel-type operator `w ↦ w′′ + w′/z + (σ − ν²/z²) w` is linear at a point where the
functions are analytic. -/
private theorem besselOp_add {σ ν A B : ℂ} {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h₁ : AnalyticAt ℂ f₁ z)
    (h₂ : AnalyticAt ℂ f₂ z) :
    deriv^[2] (fun x ↦ A * f₁ x + B * f₂ x) z + deriv (fun x ↦ A * f₁ x + B * f₂ x) z / z +
        (σ - ν ^ 2 / z ^ 2) * (A * f₁ z + B * f₂ z) =
      A * (deriv^[2] f₁ z + deriv f₁ z / z + (σ - ν ^ 2 / z ^ 2) * f₁ z) +
        B * (deriv^[2] f₂ z + deriv f₂ z / z + (σ - ν ^ 2 / z ^ 2) * f₂ z) := by
  have hA : AnalyticAt ℂ (fun x ↦ A * f₁ x) z := analyticAt_const.mul h₁
  have hB : AnalyticAt ℂ (fun x ↦ B * f₂ x) z := analyticAt_const.mul h₂
  rw [← iteratedDeriv_eq_iterate, ← Pi.add_def, iteratedDeriv_add hA.contDiffAt hB.contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, deriv_add hA.differentiableAt hB.differentiableAt,
    deriv_const_mul_field, deriv_const_mul_field]
  ring

/-- Multiplying the Bessel-type equation `a + b/z + (σ − ν²/z²) c = 0` by `z²`. -/
private theorem bessel_mul_sq {σ ν z a b c : ℂ} (hz : z ≠ 0) :
    a + b / z + (σ - ν ^ 2 / z ^ 2) * c = 0 ↔ z ^ 2 * a + z * b + (σ * z ^ 2 - ν ^ 2) * c = 0 := by
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

/-- The general solution of the inhomogeneous equation `w′′ + w′/z + (σ − ν²/z²) w = g` on the
slit plane from a particular solution `p` and a spanning pair `f₁`, `f₂` of the homogeneous
equation. -/
private theorem general_solution_of_span {σ ν : ℂ} {g p f₁ f₂ w : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p slitPlane) (hf₁ : DifferentiableOn ℂ f₁ slitPlane)
    (hf₂ : DifferentiableOn ℂ f₂ slitPlane)
    (hp' : ∀ z ∈ slitPlane, deriv^[2] p z + deriv p z / z + (σ - ν ^ 2 / z ^ 2) * p z = g z)
    (hf₁' : ∀ z ∈ slitPlane,
      deriv^[2] f₁ z + deriv f₁ z / z + (σ - ν ^ 2 / z ^ 2) * f₁ z = 0)
    (hf₂' : ∀ z ∈ slitPlane,
      deriv^[2] f₂ z + deriv f₂ z / z + (σ - ν ^ 2 / z ^ 2) * f₂ z = 0)
    (hspan : ∀ u : ℂ → ℂ, DifferentiableOn ℂ u slitPlane →
      (∀ z ∈ slitPlane, deriv^[2] u z + deriv u z / z + (σ - ν ^ 2 / z ^ 2) * u z = 0) →
      ∃ A B : ℂ, ∀ z ∈ slitPlane, u z = A * f₁ z + B * f₂ z)
    (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z + (σ - ν ^ 2 / z ^ 2) * w z = g z) ↔
      ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = p z + A * f₁ z + B * f₂ z := by
  rw [isOpen_slitPlane.inhomogeneous_bessel_iff_homogeneous_sub σ ν hw hp hp']
  constructor
  · intro h
    obtain ⟨A, B, hAB⟩ := hspan _ (hw.sub hp) h
    refine ⟨A, B, fun z hz ↦ ?_⟩
    have h' := hAB z hz
    rw [Pi.sub_apply] at h'
    linear_combination h'
  · rintro ⟨A, B, hAB⟩ z hz
    have hev : w - p =ᶠ[𝓝 z] fun x ↦ A * f₁ x + B * f₂ x :=
      eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun x hx ↦ by
        rw [Pi.sub_apply, hAB x hx]
        ring
    rw [← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq, iteratedDeriv_eq_iterate,
      hev.deriv_eq, hev.eq_of_nhds,
      besselOp_add (hf₁.analyticOnNhd isOpen_slitPlane z hz)
        (hf₂.analyticOnNhd isOpen_slitPlane z hz), hf₁' z hz, hf₂' z hz]
    ring

/-- `J_ν`, `Y_ν` span the solutions of `w′′ + w′/z + (1 − ν²/z²) w = 0` on the slit plane. -/
private theorem bessel_span (ν : ℂ) (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u slitPlane)
    (h : ∀ z ∈ slitPlane, deriv^[2] u z + deriv u z / z + (1 - ν ^ 2 / z ^ 2) * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ slitPlane, u z = A * besselJ ν z + B * besselY ν z :=
  isOpen_slitPlane.exists_eq_mul_besselJ_add_mul_besselY_of_bessel_ode
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    Subset.rfl ν hu fun z hz ↦ by
      have h' := (bessel_mul_sq (slitPlane_ne_zero hz)).mp (h z hz)
      rw [Function.iterate_succ_apply', Function.iterate_one] at h'
      linear_combination h'

/-- `K_ν`, `I_ν` span the solutions of `w′′ + w′/z + (−1 − ν²/z²) w = 0` on the slit plane. -/
private theorem modifiedBessel_span (ν : ℂ) (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u slitPlane)
    (h : ∀ z ∈ slitPlane, deriv^[2] u z + deriv u z / z + (-1 - ν ^ 2 / z ^ 2) * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ slitPlane, u z = A * besselK ν z + B * besselI ν z :=
  isOpen_slitPlane.exists_eq_mul_besselK_add_mul_besselI_of_modified_bessel_ode
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    Subset.rfl ν hu fun z hz ↦ by
      have h' := (bessel_mul_sq (slitPlane_ne_zero hz)).mp (h z hz)
      rw [Function.iterate_succ_apply', Function.iterate_one] at h'
      linear_combination h'

/-- **The general solution of Struve's equation** (DLMF 11.2.11): a function holomorphic on the
slit plane solves `w′′ + w′/z + (1 − ν²/z²) w = (z/2)^{ν−1}/(√π Γ(ν + ½))` there if and only if
it is `𝐇_ν + A J_ν + B Y_ν` for some constants `A`, `B`. -/
theorem struve_general_solution (ν : ℂ) (w : ℂ → ℂ) (hw : DifferentiableOn ℂ w slitPlane) :
    (∀ z ∈ slitPlane, deriv^[2] w z + deriv w z / z + (1 - ν ^ 2 / z ^ 2) * w z =
      (z / 2) ^ (ν - 1) * ((Real.sqrt π : ℂ) * Gamma (ν + 1 / 2))⁻¹) ↔
    ∃ A B : ℂ, ∀ z ∈ slitPlane, w z = struveH ν z + A * besselJ ν z + B * besselY ν z :=
  general_solution_of_span (analyticOnNhd_struveH ν).differentiableOn
    (analyticOnNhd_besselJ ν).differentiableOn (analyticOnNhd_besselY ν).differentiableOn
    (fun z hz ↦ by rw [struveH_ode ν hz, div_eq_mul_inv])
    (fun z hz ↦ (bessel_mul_sq (slitPlane_ne_zero hz)).mpr (by
      linear_combination besselJ_ode ν hz))
    (fun z hz ↦ (bessel_mul_sq (slitPlane_ne_zero hz)).mpr (by
      linear_combination besselY_ode ν hz))
    (bessel_span ν) hw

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
  exact general_solution_of_span (analyticOnNhd_struveL ν).differentiableOn
    (analyticOnNhd_besselK ν).differentiableOn (analyticOnNhd_besselI ν).differentiableOn
    (fun z hz ↦ by rw [← hσ, struveL_ode ν hz, div_eq_mul_inv])
    (fun z hz ↦ (bessel_mul_sq (slitPlane_ne_zero hz)).mpr (by
      linear_combination besselK_ode ν hz))
    (fun z hz ↦ (bessel_mul_sq (slitPlane_ne_zero hz)).mpr (by
      linear_combination besselI_ode ν hz))
    (modifiedBessel_span ν) hw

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
