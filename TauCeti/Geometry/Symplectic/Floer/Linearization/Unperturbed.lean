/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic

/-!
# The Floer operator without a Hamiltonian in the direction of `s`

Floer trajectories solve the Floer equation of the data `(J, 0, H_t)`, whose Hamiltonian `K_s` is
zero. In the standard coordinates `(s, t)` of the plane the Floer operator is then

`∂_s u + J(z, u) (∂_t u - X_{K_t}(u))`

(`TauCeti.SymplecticForm.floerOperator_zero_left`).
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Floer operator with `K_s = 0`** is `∂_s u + J (∂_t u - X_{K_t}(u))`. -/
theorem floerOperator_zero_left (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ω.floerOperator J (fun _ _ ↦ 0) Kt u z = fderiv ℝ u z (1, 0) +
      J z (u z) (fderiv ℝ u z (0, 1) - ω.hamiltonianVectorField (Kt z) (u z)) := by
  simp only [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
    hamiltonianVectorField_const, Pi.zero_apply, sub_zero]

end TauCeti.SymplecticForm
