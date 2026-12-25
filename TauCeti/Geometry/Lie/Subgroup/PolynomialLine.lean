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
# Exponential lines with polynomial adjoint coefficients

Conjugation changes the vector and linear functional in a matrix coefficient.
It preserves a common degree bound. For a faithful representation, a line lies
in a subgroup precisely when its generator belongs to the linear tangent space.
-/

public section

open Polynomial Subgroup

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace TauCeti

section
variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {ρ : G →* Rˣ} {v : R} {u : ℝ → G} {d : ℕ}

/-- The image of `u` is an exponential line whose adjoint coefficients have degree at most `d`. -/
structure IsPolynomialLine (ρ : G →* Rˣ) (u : ℝ → G) (v : R) (d : ℕ) : Prop where
  /-- The image of the line has generator `v`. -/
  map_eq (t : ℝ) : ρ (u t) = TauCeti.expUnit (t • v)
  /-- All coefficients of the conjugation representation have the same degree bound. -/
  coefficients : Representation.HasPolynomialCoefficients ((Units.conjLinear ℝ).comp ρ) u d

/-- Evaluate a matrix coefficient of the adjoint action along the line. -/
theorem IsPolynomialLine.polynomial (h : IsPolynomialLine ρ u v d) (z : R) (A : R →ₗ[ℝ] ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = A (Units.conjLinear ℝ (ρ (u t)) z) :=
  Representation.hasPolynomialCoefficients_iff.mp h.coefficients z A

/-- Conjugation preserves the common degree bound. -/
theorem IsPolynomialLine.conjugate (h : IsPolynomialLine ρ u v d) (g : G) :
    IsPolynomialLine ρ (fun t ↦ g * u t * g⁻¹) (Units.conjLinear ℝ (ρ g) v) d := by
  constructor
  · intro t
    rw [map_mul, map_mul, map_inv, h.map_eq, ← map_smul]
    rw [Units.conjLinear_apply]
    exact (TauCeti.expUnit_units_conj _ _).symm
  apply Representation.hasPolynomialCoefficients_iff.mpr
  intro z A
  change ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t =
    A (Units.conjLinear ℝ (ρ (g * u t * g⁻¹)) z)
  obtain ⟨p, hp, he⟩ := h.polynomial (Units.conjLinear ℝ (ρ g⁻¹) z) (A ∘ₗ Units.conjLinear ℝ (ρ g))
  refine ⟨p, hp, fun t ↦ ?_⟩
  simp only [he, LinearMap.comp_apply, map_mul, mul_apply_eq_comp]

/-- Injectivity identifies the lift of the exponential with the given line. -/
theorem IsPolynomialLine.linearExp_eq (hu : IsPolynomialLine ρ u v d) (hρ : Function.Injective ρ)
    (t : ℝ) : linearExp ρ (t • v) = u t :=
  linearExp_eq_of_map_eq_expUnit hρ (hu.map_eq t)

end

variable {G R : Type*} [Group G] [NormedRing R] [NormedAlgebra ℝ R]
  {ρ : G →* Rˣ} {v : R} {u : ℝ → G} {d : ℕ}

/-- The generator lies in the tangent space if and only if the line lies in the subgroup. -/
theorem IsPolynomialLine.mem_linearTangent_iff [FiniteDimensional ℝ R] {H : Subgroup G}
    (hu : IsPolynomialLine ρ u v d) (hρ : Function.Injective ρ) :
    v ∈ linearTangent ρ H ↔ ∀ t, u t ∈ H := by
  rw [Subgroup.mem_linearTangent_iff]
  constructor
  · intro h t
    obtain ⟨a, ha, he⟩ := h t
    rwa [← hρ (he.trans (hu.map_eq t).symm)]
  exact fun h t ↦ ⟨_, h t, hu.map_eq t⟩

end TauCeti
