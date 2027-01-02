/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Isotropic
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal

/-!
# The torus of the isotropic basis in the standard representation of `SO(2r)`

Let `uᵢ, vᵢ` be the isotropic basis `TauCeti.isotropicBasis r` of `ℂ²ʳ`. The element of
`TauCeti.isotropicTorus r` with parameters `t` acts on it, in the standard representation of
`SO(2r)`, by `uᵢ ↦ tᵢ uᵢ` and `vᵢ ↦ tᵢ⁻¹ vᵢ`.

## Main results

* `TauCeti.stdSpecialOrthogonalRep_isotropicTorus_inl` and
  `TauCeti.stdSpecialOrthogonalRep_isotropicTorus_inr`: the two formulas.
-/

public section

open Matrix

namespace TauCeti

variable {r : ℕ}

private theorem stdSpecialOrthogonalRep_isotropicTorus (t : Fin r → ℂˣ) (x : Fin (2 * r) → ℂ) :
    stdSpecialOrthogonalRep ℂ (2 * r) (isotropicTorus r t) x =
      ((isHyperbolicFamily_isotropicBasis r).specialTorus t :
        (Fin (2 * r) → ℂ) ≃ₗ[ℂ] (Fin (2 * r) → ℂ)) x := by
  simp [isotropicTorus_def]

/-- `isotropicTorus r t` multiplies `uᵢ` by `tᵢ`. -/
@[simp↓]
theorem stdSpecialOrthogonalRep_isotropicTorus_inl (t : Fin r → ℂˣ) (i : Fin r) :
    stdSpecialOrthogonalRep ℂ (2 * r) (isotropicTorus r t) (isotropicBasis r (.inl i)) =
      (t i : ℂ) • isotropicBasis r (.inl i) := by
  rw [stdSpecialOrthogonalRep_isotropicTorus,
    (isHyperbolicFamily_isotropicBasis r).specialTorus_apply_left t i]

/-- `isotropicTorus r t` multiplies `vᵢ` by `tᵢ⁻¹`. -/
@[simp↓]
theorem stdSpecialOrthogonalRep_isotropicTorus_inr (t : Fin r → ℂˣ) (i : Fin r) :
    stdSpecialOrthogonalRep ℂ (2 * r) (isotropicTorus r t) (isotropicBasis r (.inr i)) =
      (t i : ℂ)⁻¹ • isotropicBasis r (.inr i) := by
  have h := (isHyperbolicFamily_isotropicBasis r).specialTorus_apply_right t i
  rw [map_smul, smul_comm, Units.val_inv_eq_inv_val] at h
  rw [stdSpecialOrthogonalRep_isotropicTorus]
  exact smul_right_injective _ (inv_ne_zero two_ne_zero) h

end TauCeti
