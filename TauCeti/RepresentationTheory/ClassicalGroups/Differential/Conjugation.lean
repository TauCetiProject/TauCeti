/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic

/-!
# The differential of a rational representation and conjugation

Let `ρ` be a rational representation of `GLₙ(ℂ)` with differential `dρ : 𝔤𝔩ₙ(ℂ) → End W`. This file
proves the covariance `ρ(g) dρ(X) = dρ(g X g⁻¹) ρ(g)`. It is the corresponding statement for the
comodule of `ρ`, `TauCeti.GeneralLinear.matrixAction_mul_matrixDifferential_of_mul_eq`.

## Main results

* `TauCeti.IsRationalRep.apply_differential_apply`: `ρ(g) dρ(X) w = dρ(g X g⁻¹) ρ(g) w`.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.IsRationalRep

open GeneralLinear

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) ℂ) W}

/-- **The differential is covariant for conjugation**: `ρ(g) dρ(X) w = dρ(g X g⁻¹) ρ(g) w`. -/
theorem apply_differential_apply (hρ : IsRationalRep ρ) (g : GL (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (w : W) :
    ρ g (hρ.differential X w) =
      hρ.differential ((g : Matrix (Fin n) (Fin n) ℂ) * X * (g⁻¹ : GL (Fin n) ℂ)) (ρ g w) := by
  let _ := hρ.comodule
  have h := matrixAction_mul_matrixDifferential_of_mul_eq W
    (Units.inv_mul_cancel_right ((g : Matrix (Fin n) (Fin n) ℂ) * X) g).symm
  rw [matrixAction_apply, hρ.basePointsRepresentation_comodule,
    ← hρ.differential_eq_matrixDifferential] at h
  exact LinearMap.congr_fun h w

end TauCeti.IsRationalRep
