/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Integral tangent characters of the tropical vertex Lie algebra

For a finite projective lattice and coefficients flat over `ℤ`, such as a `ℚ`-algebra, extending
the integral annihilator of a tangent vector recovers its coefficient-valued tangent characters.
This identifies the character module of a positive homogeneous piece with the tensor product
of its integral tangent characters and the coefficient algebra. It includes the zero vector,
whose annihilator is the entire dual lattice.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.TropicalVertex

variable {Λ : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Module.Projective ℤ Λ]
variable (R : Type*) [CommRing R]

variable {Γ : Type*} [AddCommMonoid Γ] (d : PositiveDegrees Γ) (ρ : Γ →+ Λ)

/-- In a nonzero allowed degree, the homogeneous fields are the extension of scalars of
the integral annihilator of the spatial degree. -/
def gradingLatticeEquiv [Module.Flat ℤ R] {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0) :
    R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ (ρ n)) ≃ₗ[R] grading (R := R) d ρ n :=
  (tangentCharactersEquiv R (ρ n)).trans
    ((LinearEquiv.ofEq _ _ (Submodule.ext fun _ ↦
      mem_tangentCharacters.trans (mem_characters_of_mem d ρ hn hn₀).symm)).trans
      (gradingEquiv (R := R) d ρ n))

/-- The lattice description gives the field whose character is the extended integral character. -/
@[simp]
theorem coe_gradingLatticeEquiv [Module.Flat ℤ R] {n : Γ} (hn : n ∈ d.monoid) (hn₀ : n ≠ 0)
    (x : R ⊗[ℤ] LinearMap.ker (Module.Dual.eval ℤ Λ (ρ n))) :
    (gradingLatticeEquiv R d ρ hn hn₀ x).val =
      single d ρ n ⟨(tangentCharactersEquiv R (ρ n) x).val,
        (mem_characters_of_mem d ρ hn hn₀).mpr (mem_tangentCharacters.mp
          (tangentCharactersEquiv R (ρ n) x).property)⟩ := by
  simp only [gradingLatticeEquiv, LinearEquiv.trans_apply, coe_gradingEquiv]
  exact congrArg (single d ρ n) (Subtype.ext (LinearEquiv.coe_ofEq_apply _ _))

end TauCeti.TropicalVertex
