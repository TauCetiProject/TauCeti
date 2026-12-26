/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.CoefficientOrthogonality
public import TauCeti.Analysis.HeisenbergModel.Fock.Schroedinger

/-!
# The orthogonality relation for the Schrödinger model of the Fock datum

Let `ε` be signs on a finite type `ι`, `μ` the measure of the Fock model on `ℂ^ι`, and `ϱ` the
Schrödinger representation of the Fock datum `β_ε` on `L²(ℝ^ι)` (`TauCeti.Fock.schroedingerRep`).
Its coefficients satisfy the orthogonality relation
`∫ ⟪φ₁, ϱ(z) φ₂⟫ * conj ⟪φ₃, ϱ(z) φ₄⟫ dμ(z) = ⟪φ₁, φ₃⟫ * conj ⟪φ₂, φ₄⟫`: `ϱ` has a vacuum vector
and scalar commutant, so the relation of `TauCeti.Analysis.HeisenbergModel.CoefficientOrthogonality`
applies.

## Main results

* `TauCeti.Fock.integral_inner_schroedingerRep_mul_conj`: the orthogonality relation for `ϱ`.
* `TauCeti.Fock.integrable_inner_schroedingerRep_mul_conj`: the integrability of its integrand.

## References

* The Schrödinger representation, its vacuum vector and its irreducibility are those of
  `TauCeti.Analysis.HeisenbergModel.Fock.Schroedinger`.
-/

public section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti.Fock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-- The integrand `z ↦ ⟪φ₁, ϱ(z) φ₂⟫ * conj ⟪φ₃, ϱ(z) φ₄⟫` of the orthogonality relation for the
Schrödinger model of the Fock datum is integrable for the measure of the Fock model on `ℂ^ι`. -/
theorem integrable_inner_schroedingerRep_mul_conj
    (φ₁ φ₂ φ₃ φ₄ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    Integrable (fun z ↦ ⟪φ₁, schroedingerRep ε z φ₂⟫_ℂ * conj ⟪φ₃, schroedingerRep ε z φ₄⟫_ℂ)
      (measure ι) :=
  (schroedingerRep ε).integrable_inner_apply_mul_conj
    (inner_toLp_schroedingerVacuum_schroedingerRep ε)
    (fun T hT ↦ ⟨_, eq_smul_one_of_commute_schroedingerRep ε T hT⟩) φ₁ φ₂ φ₃ φ₄

/-- **The orthogonality relation for the Schrödinger model of the Fock datum**: for
`φ₁, φ₂, φ₃, φ₄ ∈ L²(ℝ^ι)`,
`∫ ⟪φ₁, ϱ(z) φ₂⟫ * conj ⟪φ₃, ϱ(z) φ₄⟫ dμ(z) = ⟪φ₁, φ₃⟫ * conj ⟪φ₂, φ₄⟫`, where `μ` is the measure of
the Fock model on `ℂ^ι`. -/
theorem integral_inner_schroedingerRep_mul_conj
    (φ₁ φ₂ φ₃ φ₄ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ∫ z, ⟪φ₁, schroedingerRep ε z φ₂⟫_ℂ * conj ⟪φ₃, schroedingerRep ε z φ₄⟫_ℂ ∂measure ι =
      ⟪φ₁, φ₃⟫_ℂ * conj ⟪φ₂, φ₄⟫_ℂ :=
  (schroedingerRep ε).integral_inner_apply_mul_conj
    (inner_toLp_schroedingerVacuum_schroedingerRep ε)
    (fun T hT ↦ ⟨_, eq_smul_one_of_commute_schroedingerRep ε T hT⟩) φ₁ φ₂ φ₃ φ₄

end TauCeti.Fock
