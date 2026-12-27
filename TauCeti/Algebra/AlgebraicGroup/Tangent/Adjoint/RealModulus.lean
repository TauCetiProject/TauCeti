/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Intertwining
public import TauCeti.RepresentationTheory.Charpoly

/-!
# The positive half modulus of a real parabolic

For a homomorphism to a Levi group, restrict the adjoint action of the
parabolic to the kernel of the differential. The absolute determinant on
this kernel gives the parabolic modulus. Its positive square root occurs
in the left covariance condition for normalized induction.
-/

public noncomputable section

namespace BialgHom

open TauCeti WithConv Derivation
open scoped NNReal

attribute [local instance] adjointComodule

variable {H K : Type*} [CommRing H] [CommRing K] [HopfAlgebra ℝ H] [HopfAlgebra ℝ K]
  [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]
  [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ K)] (φ : H →ₐc[ℝ] K)

local notation "W" => φ.dualCotangentIntertwiner.ker.toSubmodule
local notation "ρ" => φ.dualCotangentIntertwiner.ker.toRepresentation

/-- The positive square root of the absolute determinant of the adjoint action
on the kernel of the differential, as a complex character. -/
def realHalfModulus : WithConv (K →ₐ[ℝ] ℝ) →* ℂˣ :=
  let e : ℝ →*₀ ℂ := (Complex.ofRealHom : ℝ →*₀ ℂ)
  let t := e.comp ((NNReal.toRealHom : ℝ≥0 →*₀ ℝ).comp
    (NNReal.sqrtHom.comp (nnNormHom : ℝ →*₀ ℝ≥0)))
  (Units.map t.toMonoidHom).comp (Representation.detChar (V := W) ρ)

/-- The character takes the positive root, including on the other components. -/
theorem coe_realHalfModulus_apply (g : WithConv (K →ₐ[ℝ] ℝ)) :
    (φ.realHalfModulus g : ℂ) = Real.sqrt
      |LinearMap.det (M := W) (ρ g)| := by
  change ((↑(NNReal.sqrt ‖((Representation.detChar (V := W) ρ) g : ℝ)‖₊) : ℝ) : ℂ) = _
  rw [Representation.coe_detChar_apply, Real.coe_sqrt, coe_nnNorm, Real.norm_eq_abs]

/-- Squaring recovers the positive modulus. -/
theorem realHalfModulus_sq (g : WithConv (K →ₐ[ℝ] ℝ)) :
    (φ.realHalfModulus g : ℂ) ^ 2 =
      (|LinearMap.det (M := W) (ρ g)| : ℝ) := by
  rw [coe_realHalfModulus_apply, ← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]

end BialgHom
