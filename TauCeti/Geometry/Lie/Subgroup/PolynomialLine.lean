/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.LinearTangent
public import TauCeti.RepresentationTheory.PolynomialPath
public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.Geometry.Lie.Exponential.Units.Basic

/-!
# Exponential lines with polynomial adjoint action

`TauCeti.IsAdjointPolynomialLine` describes a path `u` with `ρ (u t) = exp (t • v)`
whose adjoint matrix coefficients are polynomials of degree at most `d`. The uniform
bound persists under conjugation, so translated lines admit the same polynomial
estimates in the linearization argument.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis, Tata Institute
  of Fundamental Research (1994), Theorem 2.29, pp. 29–30, for the linearization
  step that uses degree bounds along the unipotent trajectories.
-/

public section

open Polynomial Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti

section
variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {ρ : G →* Rˣ} {v : R} {u : ℝ → G} {d : ℕ}

/-- The image of `u` is an exponential line whose adjoint coefficients have degree at most `d`. -/
structure IsAdjointPolynomialLine (ρ : G →* Rˣ) (u : ℝ → G) (v : R) (d : ℕ) : Prop where
  /-- The image of the line has generator `v`. -/
  map_eq (t : ℝ) : ρ (u t) = TauCeti.expUnit (t • v)
  /-- All coefficients of the conjugation representation have the same degree bound. -/
  coefficients : Representation.HasPolynomialCoefficients ((Units.conjLinear ℝ).comp ρ) u d

/-- Conjugation sends a polynomial line with generator `v` to a polynomial line
with generator `Ad (ρ g) v` and the same degree bound. -/
theorem IsAdjointPolynomialLine.conjugate (h : IsAdjointPolynomialLine ρ u v d) (g : G) :
    IsAdjointPolynomialLine ρ (fun t ↦ g * u t * g⁻¹) (Units.conjLinear ℝ (ρ g) v) d := by
  constructor
  · intro t
    rw [map_mul, map_mul, map_inv, h.map_eq, ← map_smul]
    rw [Units.conjLinear_apply]
    exact (TauCeti.expUnit_units_conj _ _).symm
  exact h.coefficients.conj g

end

end TauCeti
