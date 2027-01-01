/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# The determinant of a change of trivialization

Let `L` be a module over a commutative ring `R`. Two trivializations `e e' : R ≃ₗ[R] L` of `L`
differ by the automorphism `e⁻¹ ∘ e'` of `R`, which is multiplication by the unit
`LinearEquiv.det (e'.trans e.symm)`. This file computes that unit, and shows that `e'` is this unit
times `e`, so the units of `R` act transitively on the trivializations of `L`. Likewise every
automorphism of a module with a trivialization is multiplication by its determinant.

## Main results

* `LinearEquiv.coe_det_trans_symm`: the determinant of the change of trivialization is the
  coordinate `e⁻¹ (e' 1)` of the basis vector of `e'` with respect to `e`.
* `LinearEquiv.det_smul_trans_symm`: multiplying `e'` by a unit `u` multiplies it by `u`.
* `LinearEquiv.det_trans_symm_smul`: `e' = det (e⁻¹ ∘ e') • e`.
* `LinearEquiv.apply_eq_det_smul_of_equiv`: an automorphism `φ` of `L` is multiplication by `det φ`,
  if `L` has a trivialization.
-/

public section

namespace LinearEquiv

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The determinant of the change of trivialization from `e'` to `e` is the coordinate with respect
to `e` of the basis vector `e' 1`. -/
theorem coe_det_trans_symm (e e' : R ≃ₗ[R] L) :
    ((LinearEquiv.det (e'.trans e.symm) : Rˣ) : R) = e.symm (e' 1) := by
  simp [LinearMap.det_ring]

/-- Multiplying a trivialization by a unit `u` multiplies the determinant of its change to another
trivialization by `u`. -/
theorem det_smul_trans_symm (e e' : R ≃ₗ[R] L) (u : Rˣ) :
    LinearEquiv.det ((u • e').trans e.symm) = u * LinearEquiv.det (e'.trans e.symm) := by
  ext
  simp

/-- **Any two trivializations of a module differ by a unit**: `e' = u • e`, where `u` is the
determinant of the change of trivialization. -/
theorem det_trans_symm_smul (e e' : R ≃ₗ[R] L) :
    LinearEquiv.det (e'.trans e.symm) • e = e' := by
  refine toLinearMap_injective (LinearMap.ext_ring ?_)
  simpa [Units.smul_def, coe_det_trans_symm] using e.symm.apply_smul_symm_one (e' 1)

/-- **An automorphism of a module with a trivialization is multiplication by its determinant.** -/
theorem apply_eq_det_smul_of_equiv (e : R ≃ₗ[R] L) (φ : L ≃ₗ[R] L) (x : L) :
    φ x = LinearEquiv.det φ • x := by
  have : Module.Free R L := .of_equiv e
  rw [Units.smul_def, coe_det]
  exact LinearMap.apply_eq_det_smul_of_finrank_eq_one
    (e.finrank_eq.symm.trans (CommSemiring.finrank_self R)) φ.toLinearMap x

end LinearEquiv
