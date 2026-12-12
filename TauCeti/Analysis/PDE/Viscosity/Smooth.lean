/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.PDE.Viscosity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FrechetSubdifferential.ContDiff
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Smooth test functions for viscosity solutions

On a finite-dimensional real normed space `V`, the viscosity subsolutions of `F(x, u, Du) = 0` in
an open set `Ω` among the functions `u` upper semicontinuous on `Ω` are already detected by test
functions `φ` that are `C^∞` on `V` and touch `u` from above at `x₀` with a strict local maximum
of `u - φ`, provided `F` is lower semicontinuous; symmetrically for supersolutions, lower
semicontinuous `u` and upper semicontinuous `F`.

By the differential form, it suffices to show `F(x₀, u(x₀), p) ≤ 0` for `p ∈ D⁺u(x₀)`. On a small
closed Euclidean ball `K` around `x₀`, the function `u` lies below
`u(x₀) + p(z - x₀) + η |z - x₀|`, so subtracting the paraboloid
`ψ z = p(z - x₀) + (2η / r) |z - x₀|²` makes `u - ψ` smaller on the boundary sphere than at the
centre. A maximum point `y` of the upper semicontinuous function `u - ψ` on the compact set `K`
is therefore interior, and `ψ + |z - y|²`, shifted by a constant, is a `C^∞` function touching `u`
strictly from above at `y`, with derivative within `4 ‖toEuclidean‖ η` of `p`. As `η` and the
radius tend to `0`, the points `(y, u(y), Dφ(y))` tend to `(x₀, u(x₀), p)`, and lower
semicontinuity of `F` passes the inequality to the limit.

## Main statements

* `TauCeti.isViscositySubsolution_iff_forall_contDiff_infty` and
  `TauCeti.isViscositySupersolution_iff_forall_contDiff_infty`: `C^∞` test functions on `V` with
  strict contact give the same subsolutions among upper semicontinuous functions, and the same
  supersolutions among lower semicontinuous functions.

Adapted from PDEAtlas (https://github.com/lean-dojo/PDEAtlas, commit `69b65dd`, Apache-2.0):
`exists_contDiff_upper_contact` and `le_zero_of_contDiff_upper_contacts` in
`PDE/Analysis/Calculus/SmoothContact.lean`, applied in
`PDE/Hyperbolic/HamiltonJacobi/Viscosity/SmoothTests.lean`.

## References

* M. G. Crandall, L. C. Evans, P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), §1.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §10.1.
-/

public section

namespace TauCeti

open Filter Set
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : V → ℝ → (V →L[ℝ] ℝ) → ℝ} {Ω : Set V} {u : V → ℝ}

/-- **`C^∞` test functions for subsolutions**: on a finite-dimensional space, for `Ω` open, `u`
upper semicontinuous on `Ω` and `F` lower semicontinuous on `Ω × ℝ × V*`, the function `u` is a
viscosity subsolution of `F = 0` in `Ω` exactly when `F(x₀, u(x₀), Dφ(x₀)) ≤ 0` for every
`x₀ ∈ Ω` and every `φ` of class `C^∞` on `V` with `φ x₀ = u x₀` and `u x < φ x` for `x ≠ x₀` near
`x₀`. -/
theorem isViscositySubsolution_iff_forall_contDiff_infty (hΩ : IsOpen Ω)
    (hu : UpperSemicontinuousOn u Ω)
    (hF : LowerSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ univ)) :
    IsViscositySubsolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ ∞ φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, u x < φ x) → F x₀ (u x₀) (fderiv ℝ φ x₀) ≤ 0 := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦ isViscositySubsolution_iff_forall_contDiff.1 h hx₀
    (hφ.of_le (by exact_mod_cast le_top)) hφu hlt, fun h ↦ ?_⟩
  refine (isViscositySubsolution_iff_forall_mem_frechetSuperdifferential F Ω u).2
    fun x₀ hx₀ p hp ↦ not_lt.1 fun hpos ↦ ?_
  -- `F` stays positive near `(x₀, u x₀, p)`.
  have hev := hF (x₀, u x₀, p) ⟨hx₀, mem_univ _⟩ 0 hpos
  rw [nhdsWithin_eq_nhds.2 ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)] at hev
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨y, hyΩ, hyd, huy, φ, hφ, hφu, hlt, hφp⟩ :=
    exists_contDiff_infty_upper_contact hΩ hu hx₀ hp hδ
  have hpos' : 0 < F y (u y) (fderiv ℝ φ y) := hδF (y := (y, u y, fderiv ℝ φ y)) <| by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm (fderiv ℝ φ y)]
    exact max_lt hyd (max_lt huy hφp)
  exact (h hyΩ hφ hφu hlt).not_gt hpos'

/-- **`C^∞` test functions for supersolutions**: on a finite-dimensional space, for `Ω` open, `u`
lower semicontinuous on `Ω` and `F` upper semicontinuous on `Ω × ℝ × V*`, the function `u` is a
viscosity supersolution of `F = 0` in `Ω` exactly when `0 ≤ F(x₀, u(x₀), Dφ(x₀))` for every
`x₀ ∈ Ω` and every `φ` of class `C^∞` on `V` with `φ x₀ = u x₀` and `φ x < u x` for `x ≠ x₀` near
`x₀`. -/
theorem isViscositySupersolution_iff_forall_contDiff_infty (hΩ : IsOpen Ω)
    (hu : LowerSemicontinuousOn u Ω)
    (hF : UpperSemicontinuousOn (fun q : V × ℝ × (V →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2) (Ω ×ˢ univ)) :
    IsViscositySupersolution F Ω u ↔
      ∀ ⦃x₀⦄, x₀ ∈ Ω → ∀ ⦃φ : V → ℝ⦄, ContDiff ℝ ∞ φ → φ x₀ = u x₀ →
        (∀ᶠ x in 𝓝[≠] x₀, φ x < u x) → 0 ≤ F x₀ (u x₀) (fderiv ℝ φ x₀) := by
  refine ⟨fun h _ hx₀ _ hφ hφu hlt ↦ isViscositySupersolution_iff_forall_contDiff.1 h hx₀
    (hφ.of_le (by exact_mod_cast le_top)) hφu hlt, fun h ↦ ?_⟩
  refine (isViscositySupersolution_iff_forall_mem_frechetSubdifferential F Ω u).2
    fun x₀ hx₀ p hp ↦ not_lt.1 fun hneg ↦ ?_
  have hev := hF (x₀, u x₀, p) ⟨hx₀, mem_univ _⟩ 0 hneg
  rw [nhdsWithin_eq_nhds.2 ((hΩ.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ _⟩)] at hev
  obtain ⟨δ, hδ, hδF⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨y, hyΩ, hyd, huy, φ, hφ, hφu, hlt, hφp⟩ :=
    exists_contDiff_infty_lower_contact hΩ hu hx₀ hp hδ
  have hneg' : F y (u y) (fderiv ℝ φ y) < 0 := hδF (y := (y, u y, fderiv ℝ φ y)) <| by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm (fderiv ℝ φ y)]
    exact max_lt hyd (max_lt huy hφp)
  exact (h hyΩ hφ hφu hlt).not_gt hneg'

end TauCeti
