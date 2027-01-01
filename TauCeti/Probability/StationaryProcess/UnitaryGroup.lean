/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Group.Eigenspace
public import TauCeti.Analysis.Semigroups.Group.SpectralMeasure.Basic
public import TauCeti.Probability.StationaryProcess.Spectral.Measure
import TauCeti.Analysis.Semigroups.Group.MeanErgodic
import TauCeti.Probability.StationaryProcess.Atoms

/-!
# Orbits of unitary groups as stationary families

Let `U` be a strongly continuous unitary group on a complex inner product space `H` and `v ∈ H`.
The orbit `X t = U_t v` is a stationary family, continuous in `t`, with autocovariance
`τ ↦ ⟪v, U_τ v⟫`, so it has a spectral measure `μ = TauCeti.spectralMeasure X`. This file identifies
`μ` with the spectral measure of the group at `v`, and the spectral lines of `X` with the components
of `v` in the eigenspaces of `U`.

## Main results

The first name below is in the namespace `TauCeti.Semigroups.StronglyContinuousGroup`, the others in
`TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary`.

* `map_spectralMeasure_orbit`: in angular frequency the spectral measure of the group at `v` is the
  finite measure `σ` with `⟪v, U_t v⟫ = ∫ exp (itω) dσ(ω)`; it is the image of `μ` under `ξ ↦ 2πξ`.
* `inner_eq_integral_iff_eq_spectralMeasure_orbit`: `μ` is the only finite measure with
  `⟪v, U_t v⟫ = ∫ exp (2πitξ) dμ(ξ)` for all `t`.
* `spectralMeasure_orbit_eq_smul_dirac_iff`: `μ = ‖v‖² δ_ν`, the spectral measure of a tone, exactly
  when `U_t v = exp (2πiνt) v` for all `t`.
* `spectralIsometry_orbit_indicatorConstLp_singleton`: for `H` complete, the part of `X` at the
  frequency `ν`, which is the image of the indicator of `{ν}` under the spectral isometry and the
  limit of the averages `T⁻¹ ∫₀ᵀ exp (-2πiνt) X t dt`, is the orthogonal projection of `v` onto the
  eigenspace `{u | ∀ t, U_t u = exp (2πiνt) u}`.
* `measureReal_spectralMeasure_orbit_singleton`: `μ({ν})` is the squared norm of that projection.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorem 4:3, p. 83, and Theorem 4:7, p. 94, for stationary processes.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Section VIII.4, for unitary groups.
-/

public section

noncomputable section

open Complex MeasureTheory Real
open scoped InnerProductSpace

namespace TauCeti.Semigroups.StronglyContinuousGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The autocovariance of the orbit `t ↦ U t v` is the correlation function `τ ↦ ⟪v, U τ v⟫`. -/
@[simp]
theorem autocov_orbit (U : StronglyContinuousGroup H) (v : H) (τ : ℝ) :
    autocov (fun t ↦ U t v) τ = ⟪v, U τ v⟫_ℂ := by
  simp [autocov_def]

/-- **Change to angular frequency.** If `σ` is the spectral measure of the group `U` at `v` in
angular frequency, `⟪v, U t v⟫ = ∫ exp (itω) dσ(ω)`, then `σ` is the image under `ξ ↦ 2πξ` of the
spectral measure of the family `t ↦ U t v`. For a unitary group such a `σ` exists
(`IsUnitary.existsUnique_spectralMeasure`). -/
theorem map_spectralMeasure_orbit (U : StronglyContinuousGroup H) (v : H) {σ : Measure ℝ}
    [IsFiniteMeasure σ] (hσ : ∀ t : ℝ, ⟪v, U t v⟫_ℂ = charFun σ t) :
    (spectralMeasure fun t ↦ U t v).map (2 * π * ·) = σ :=
  map_spectralMeasure_of_autocov_eq_charFun fun t ↦ (autocov_orbit U v t).trans (hσ t)

namespace IsUnitary

variable {U : StronglyContinuousGroup H}

/-- **The spectral measure of an orbit.** For a unitary C₀-group `U` and a vector `v`, a finite
measure `μ` represents the correlation function as `⟪v, U t v⟫ = ∫ exp (2πitξ) dμ(ξ)` exactly when
it is the spectral measure of the stationary family `t ↦ U t v`. -/
theorem inner_eq_integral_iff_eq_spectralMeasure_orbit (hU : U.IsUnitary) (v : H) (μ : Measure ℝ)
    [IsFiniteMeasure μ] :
    (∀ t, ⟪v, U t v⟫_ℂ = ∫ ξ, cexp (2 * π * ξ * t * I) ∂μ) ↔
      μ = spectralMeasure fun t ↦ U t v := by
  simpa only [autocov_orbit] using
    (hU.isInnerStationary_orbit v).autocov_eq_integral_iff_eq_spectralMeasure
      (U.continuous_orbit v).continuousAt μ

/-- **Pure tones are eigenvectors.** The orbit `t ↦ U t v` of a unitary C₀-group has the spectral
measure `‖v‖² δ_ν` exactly when `U t v = exp (2πiνt) • v` for all `t`, that is, when `v` is in the
eigenspace of `U` at angular frequency `2πν`. -/
theorem spectralMeasure_orbit_eq_smul_dirac_iff (hU : U.IsUnitary) (v : H) (ν : ℝ) :
    spectralMeasure (fun t ↦ U t v) = ENNReal.ofReal (‖v‖ ^ 2) • Measure.dirac ν ↔
      v ∈ U.eigenspace hU.isComplexLinear (2 * π * ν) := by
  simpa using (hU.isInnerStationary_orbit v).spectralMeasure_eq_smul_dirac_iff
    (U.continuous_orbit v).continuousAt ν

section Complete

variable [CompleteSpace H]

/-- **Spectral lines are eigenprojections.** For the orbit `t ↦ U t v` of a unitary C₀-group on a
Hilbert space, the image of the indicator of `{ν}` under the spectral isometry is the orthogonal
projection of `v` onto the eigenspace `{u | ∀ t, U t u = exp (2πiνt) • u}`. By
`TauCeti.IsInnerStationary.tendsto_average_exp_smul` it is also the limit of the averages
`T⁻¹ ∫₀ᵀ exp (-2πiνt) U t v dt`. -/
theorem spectralIsometry_orbit_indicatorConstLp_singleton (hU : U.IsUnitary) (v : H) (ν : ℝ) :
    (hU.isInnerStationary_orbit v).spectralIsometry (U.continuous_orbit v).continuousAt
        (indicatorConstLp 2 (measurableSet_singleton ν) (measure_ne_top _ _) 1) =
      (U.eigenspace hU.isComplexLinear (2 * π * ν)).starProjection v := by
  refine tendsto_nhds_unique ((hU.isInnerStationary_orbit v).tendsto_average_exp_smul
    (U.continuous_orbit v).continuousAt ν) ?_
  simpa using hU.tendsto_twistedAverage_starProjection (2 * π * ν) v

/-- The spectral mass of `{ν}` for the orbit `t ↦ U t v` of a unitary C₀-group on a Hilbert space is
the squared norm of the projection of `v` onto the eigenspace at angular frequency `2πν`. -/
theorem measureReal_spectralMeasure_orbit_singleton (hU : U.IsUnitary) (v : H) (ν : ℝ) :
    (spectralMeasure fun t ↦ U t v).real {ν} =
      ‖(U.eigenspace hU.isComplexLinear (2 * π * ν)).starProjection v‖ ^ 2 := by
  rw [← hU.spectralIsometry_orbit_indicatorConstLp_singleton,
    IsInnerStationary.norm_spectralIsometry_indicatorConstLp_sq]

end Complete

end IsUnitary

end TauCeti.Semigroups.StronglyContinuousGroup
