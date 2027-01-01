/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Intertwining
public import TauCeti.RepresentationTheory.Character.SqrtNormDet

/-!
# The positive half modulus of a morphism of real affine groups

For a homomorphism `P → M` of real affine groups with finite-dimensional cotangent
spaces, restrict the adjoint representation of `P(ℝ)` to the kernel of the differential.
Take the positive square root of the absolute determinant on this kernel.

The application is normalized induction for the projection of a real parabolic
to its Levi quotient. In that case the kernel identifies with the Lie algebra of
the unipotent radical and the absolute determinant gives the parabolic modulus.
The identification with the unipotent radical is motivation here and remains to be proved.
-/

public noncomputable section

namespace BialgHom

open TauCeti WithConv Derivation

attribute [local instance] adjointComodule

variable {H K : Type*} [CommRing H] [CommRing K] [HopfAlgebra ℝ H] [HopfAlgebra ℝ K]
  [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]
  [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)] (φ : H →ₐc[ℝ] K)

local notation "W" => φ.dualCotangentIntertwiner.ker.toSubmodule
local notation "ρ" => φ.dualCotangentIntertwiner.ker.toRepresentation

/-- For the group homomorphism `P → M` represented by `φ : H →ₐc[ℝ] K`, with `K` the
coordinate ring of `P`, the character of `P(ℝ)` in `ℂˣ` given by the positive square
root of the absolute determinant of the adjoint action on the kernel of the differential. -/
def realHalfModulus : WithConv (K →ₐ[ℝ] ℝ) →* ℂˣ :=
  Representation.sqrtNormDetChar (V := W) ρ

/-- The half modulus is the square root of the determinant norm character of the adjoint
action on the kernel of the differential. -/
theorem realHalfModulus_def : φ.realHalfModulus = Representation.sqrtNormDetChar (V := W) ρ :=
  (rfl)

/-- The value at `g` is `√|det ρ(g)|`, where `ρ` is the adjoint action on the kernel of
the differential. The formula holds at every real point, including those with negative
determinant on the kernel. -/
@[simp]
theorem coe_realHalfModulus_apply (g : WithConv (K →ₐ[ℝ] ℝ)) :
    (φ.realHalfModulus g : ℂ) = Real.sqrt |LinearMap.det (M := W) (ρ g)| := by
  rw [realHalfModulus_def, Representation.coe_sqrtNormDetChar_apply, Real.norm_eq_abs]

/-- Squaring recovers the absolute determinant of the adjoint action on the kernel. -/
theorem realHalfModulus_sq (g : WithConv (K →ₐ[ℝ] ℝ)) :
    (φ.realHalfModulus g : ℂ) ^ 2 = (|LinearMap.det (M := W) (ρ g)| : ℝ) := by
  rw [realHalfModulus_def, Representation.sqrtNormDetChar_sq, Real.norm_eq_abs]

end BialgHom
