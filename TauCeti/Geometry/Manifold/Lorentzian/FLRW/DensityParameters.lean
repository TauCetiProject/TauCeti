/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from `Physlib/Cosmology/FLRW/DensityParameters.lean`
(original copyright (c) 2026 Jinzheng Li).
Authors: Philippe Kevorkian, Jinzheng Li, Eduardo Nava Hernandez
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.FLRW.Basic
/-!

# Density parameters and the closure relation

The critical density, the density parameters, and the closure relations
`Ω + Ω_Λ + Ω_K = 1` (and `Ω + Ω_K = 1` for `Λ = 0`) for a solution of the
Friedmann equations.

-/

@[expose] public section

namespace Cosmology.FLRW

open Real Time FriedmannEquation

variable (U : FLRW)

/-- The critical density `ρ_cr = 3 H² / (8 π G)` of an FLRW model at time `t`. -/
noncomputable def criticalDensity (G : ℝ) (t : Time) : ℝ :=
  3 * hubbleConstant U.a t ^ 2 / (8 * π * G)

/-- The density parameter `Ω = ρ / ρ_cr` of a cosmic fluid in an FLRW model. -/
noncomputable def densityParameter (F : CosmicFluid) (G : ℝ) (t : Time) : ℝ :=
  F.ρ t / U.criticalDensity G t

/-- The curvature density parameter `Ω_K = - k c² / (H² a²)` of an FLRW model. -/
noncomputable def curvatureDensityParameter (c : SpeedOfLight) (t : Time) : ℝ :=
  -U.geometry.curvature * (c : ℝ) ^ 2 / (hubbleConstant U.a t ^ 2 * U.a t ^ 2)

/-- The density parameter `Ω_Λ = Λ c² / (3 H²)` of the cosmological constant in an FLRW
  model. -/
noncomputable def lambdaDensityParameter (Λ : ℝ) (c : SpeedOfLight) (t : Time) : ℝ :=
  Λ * (c : ℝ) ^ 2 / (3 * hubbleConstant U.a t ^ 2)

/-- For `G ≠ 0`, `Ω_Λ` is the density parameter of the empty fluid with the cosmological constant
  folded in. -/
lemma lambdaDensityParameter_eq_densityParameter {Λ G : ℝ} {c : SpeedOfLight} (hG : G ≠ 0)
    (t : Time) :
    U.lambdaDensityParameter Λ c t
      = U.densityParameter (CosmicFluid.empty.addCosmologicalConstant Λ G c) G t := by
  simp only [lambdaDensityParameter, densityParameter, criticalDensity, CosmicFluid.empty,
    CosmicFluid.addCosmologicalConstant, cosmologicalConstantDensity, zero_add]
  have _hπ := Real.pi_ne_zero
  field_simp

/-- For `G ≠ 0`, folding the cosmological constant into a cosmic fluid adds `Ω_Λ` to its
  density parameter. -/
lemma densityParameter_addCosmologicalConstant (F : CosmicFluid) {Λ G : ℝ} {c : SpeedOfLight}
    (hG : G ≠ 0) (t : Time) :
    U.densityParameter (F.addCosmologicalConstant Λ G c) G t
      = U.densityParameter F G t + U.lambdaDensityParameter Λ c t := by
  rw [U.lambdaDensityParameter_eq_densityParameter hG]
  simp only [densityParameter, CosmicFluid.empty, CosmicFluid.addCosmologicalConstant, zero_add,
    add_div]

namespace FriedmannSolution

variable {U} {F : CosmicFluid} {Λ G : ℝ} {c : SpeedOfLight}

/-- The closure relation `Ω + Ω_Λ + Ω_K = 1` for a solution of the Friedmann equations. -/
lemma densityParameter_add_lambda_add_curvature (h : U.FriedmannSolution F Λ G c) {t : Time}
    (ht : t ∈ U.I) (hH : hubbleConstant U.a t ≠ 0) :
    U.densityParameter F G t + U.lambdaDensityParameter Λ c t
      + U.curvatureDensityParameter c t = 1 := by
  have hF1 := h.firstOrder t ht
  unfold densityParameter lambdaDensityParameter curvatureDensityParameter criticalDensity
  unfold FirstOrderFriedmann at hF1
  unfold hubbleConstant at hH ⊢
  have _hπ := Real.pi_ne_zero
  have ha := U.a_ne_zero ht
  have key : F.ρ t / (3 * (∂ₜ U.a t / U.a t) ^ 2 / (8 * π * G))
      + Λ * (c : ℝ) ^ 2 / (3 * (∂ₜ U.a t / U.a t) ^ 2)
      + -U.geometry.curvature * (c : ℝ) ^ 2 / ((∂ₜ U.a t / U.a t) ^ 2 * U.a t ^ 2)
      = (8 * π * G / 3 * F.ρ t - U.geometry.curvature * (c : ℝ) ^ 2 / U.a t ^ 2
        + Λ * (c : ℝ) ^ 2 / 3) / (∂ₜ U.a t / U.a t) ^ 2 := by
    field_simp
    ring
  rw [key, ← hF1, div_self (pow_ne_zero 2 hH)]

/-- The closure relation `Ω + Ω_K = 1` for a solution without cosmological constant. -/
lemma densityParameter_add_curvature (h : U.FriedmannSolution F 0 G c) {t : Time} (ht : t ∈ U.I)
    (hH : hubbleConstant U.a t ≠ 0) :
    U.densityParameter F G t + U.curvatureDensityParameter c t = 1 := by
  have h1 := h.densityParameter_add_lambda_add_curvature ht hH
  simpa [lambdaDensityParameter] using h1

end FriedmannSolution

end Cosmology.FLRW
