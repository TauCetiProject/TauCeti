/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import TauCeti.Analysis.SpecialFunctions.Bessel.K.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Bessel.SolutionSpace

/-!
# Inhomogeneous Bessel equations

For `σ ∈ ℂ` and an order `ν`, consider the inhomogeneous Bessel-type equation
`w′′ + w′/z + (σ − ν²/z²) w = g` on an open set. By linearity, if `w₀` is one holomorphic
solution, a holomorphic `w` solves it exactly when `w − w₀` solves the homogeneous equation
(superposition; `σ = 1` is Bessel's equation and `σ = −1` the modified one).

`IsOpen.bessel_general_solution_of_span` combines a particular solution with a spanning
pair for the homogeneous equation on any open set. On preconnected open subsets of the slit
plane the normalized equations have spanning pairs `J_ν`, `Y_ν` and `K_ν`, `I_ν`, respectively.

## References

* R. B. Dingle, *Asymptotic Expansions: Their Derivation and Interpretation*, Academic Press,
  1973, Chapter XVIII, §1, p. 371.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Struve/SeriesAndEquations.lean` (`bessel_inhomogeneous_general_solution` and
`modified_bessel_inhomogeneous_general_solution`).
-/

public section

open Set Filter Topology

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

/-- The Bessel-type operator `L w = w′′ + w′/z + (σ − ν²/z²) w` is linear at a point `z` where
the functions are analytic: `L (A f₁ + B f₂) z = A (L f₁ z) + B (L f₂ z)`. -/
theorem AnalyticAt.iterate_deriv_add_deriv_div_add_mul_const_mul_add_const_mul
    {σ ν A B : ℂ} {f₁ f₂ : ℂ → ℂ} {z : ℂ} (h₁ : AnalyticAt ℂ f₁ z)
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
theorem Ne.add_div_add_sub_div_sq_mul_eq_zero_iff {σ ν z a b c : ℂ} (hz : z ≠ 0) :
    a + b / z + (σ - ν ^ 2 / z ^ 2) * c = 0 ↔ z ^ 2 * a + z * b + (σ * z ^ 2 - ν ^ 2) * c = 0 := by
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

open Complex

/-- The general solution of the inhomogeneous equation `w′′ + w′/z + (σ − ν²/z²) w = g` on an
open set `U` from a particular solution `p` and a spanning pair `f₁`, `f₂` of the homogeneous
equation. -/
theorem IsOpen.bessel_general_solution_of_span {U : Set ℂ} (hU : IsOpen U)
    {σ ν : ℂ} {g p f₁ f₂ w : ℂ → ℂ}
    (hp : DifferentiableOn ℂ p U) (hf₁ : DifferentiableOn ℂ f₁ U)
    (hf₂ : DifferentiableOn ℂ f₂ U)
    (hp' : ∀ z ∈ U, deriv^[2] p z + deriv p z / z + (σ - ν ^ 2 / z ^ 2) * p z = g z)
    (hf₁' : ∀ z ∈ U,
      deriv^[2] f₁ z + deriv f₁ z / z + (σ - ν ^ 2 / z ^ 2) * f₁ z = 0)
    (hf₂' : ∀ z ∈ U,
      deriv^[2] f₂ z + deriv f₂ z / z + (σ - ν ^ 2 / z ^ 2) * f₂ z = 0)
    (hspan : ∀ u : ℂ → ℂ, DifferentiableOn ℂ u U →
      (∀ z ∈ U, deriv^[2] u z + deriv u z / z + (σ - ν ^ 2 / z ^ 2) * u z = 0) →
      ∃ A B : ℂ, ∀ z ∈ U, u z = A * f₁ z + B * f₂ z)
    (hw : DifferentiableOn ℂ w U) :
    (∀ z ∈ U, deriv^[2] w z + deriv w z / z + (σ - ν ^ 2 / z ^ 2) * w z = g z) ↔
      ∃ A B : ℂ, ∀ z ∈ U, w z = p z + A * f₁ z + B * f₂ z := by
  rw [hU.inhomogeneous_bessel_iff_homogeneous_sub σ ν hw hp hp']
  constructor
  · intro h
    obtain ⟨A, B, hAB⟩ := hspan _ (hw.sub hp) h
    refine ⟨A, B, fun z hz ↦ ?_⟩
    have h' := hAB z hz
    rw [Pi.sub_apply] at h'
    linear_combination h'
  · rintro ⟨A, B, hAB⟩ z hz
    have hev : w - p =ᶠ[𝓝 z] fun x ↦ A * f₁ x + B * f₂ x :=
      eventually_of_mem (hU.mem_nhds hz) fun x hx ↦ by
        rw [Pi.sub_apply, hAB x hx]
        ring
    rw [← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq, iteratedDeriv_eq_iterate,
      hev.deriv_eq, hev.eq_of_nhds,
      (hf₁.analyticOnNhd hU z hz).iterate_deriv_add_deriv_div_add_mul_const_mul_add_const_mul
        (hf₂.analyticOnNhd hU z hz), hf₁' z hz, hf₂' z hz]
    ring

/-- `J_ν`, `Y_ν` span the solutions of `w′′ + w′/z + (1 − ν²/z²) w = 0` on any preconnected
open subset of the slit plane. -/
theorem IsOpen.exists_eq_mul_besselJ_add_mul_besselY_of_normalized_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane)
    (ν : ℂ) (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u U)
    (h : ∀ z ∈ U, deriv^[2] u z + deriv u z / z + (1 - ν ^ 2 / z ^ 2) * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, u z = A * besselJ ν z + B * besselY ν z :=
  hU.exists_eq_mul_besselJ_add_mul_besselY_of_bessel_ode
    hUc hUs ν hu fun z hz ↦ by
      have h' := (slitPlane_ne_zero (hUs hz)).add_div_add_sub_div_sq_mul_eq_zero_iff.mp (h z hz)
      rw [Function.iterate_succ_apply', Function.iterate_one] at h'
      linear_combination h'

/-- `K_ν`, `I_ν` span the solutions of `w′′ + w′/z + (−1 − ν²/z²) w = 0` on any preconnected
open subset of the slit plane. -/
theorem IsOpen.exists_eq_mul_besselK_add_mul_besselI_of_normalized_modified_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane)
    (ν : ℂ) (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u U)
    (h : ∀ z ∈ U, deriv^[2] u z + deriv u z / z + (-1 - ν ^ 2 / z ^ 2) * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, u z = A * besselK ν z + B * besselI ν z :=
  hU.exists_eq_mul_besselK_add_mul_besselI_of_modified_bessel_ode
    hUc hUs ν hu fun z hz ↦ by
      have h' := (slitPlane_ne_zero (hUs hz)).add_div_add_sub_div_sq_mul_eq_zero_iff.mp (h z hz)
      rw [Function.iterate_succ_apply', Function.iterate_one] at h'
      linear_combination h'
