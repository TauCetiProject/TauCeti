/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Complex
public import TauCeti.Analysis.CStarAlgebra.Module.Unitary
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Unitaries of Hilbert spaces as module unitaries

A linear isometric equivalence `U : H ≃ₗᵢ[ℂ] H'` of complex inner product spaces preserves inner
products, so it is a unitary of `H` and `H'` viewed as right Hilbert `ℂ`-modules
(`TauCeti.ComplexRightModule`).

## Main declarations

* `LinearIsometryEquiv.toCStarModuleUnitary`: the module unitary `CStarModuleUnitary ℂᵐᵒᵖ H H'` of
  `U`, with `toCStarModuleUnitary_apply`, `toCStarModuleUnitary_refl`, `toCStarModuleUnitary_symm`
  and `toCStarModuleUnitary_trans`.
-/

public section

open scoped ComplexOrder TauCeti.ComplexRightModule

namespace LinearIsometryEquiv

open TauCeti

variable {H H' H'' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup H'']
  [InnerProductSpace ℂ H'']

/-- A unitary `U : H ≃ₗᵢ[ℂ] H'` of complex inner product spaces as a unitary of the right Hilbert
`ℂ`-modules `H` and `H'`. -/
def toCStarModuleUnitary (U : H ≃ₗᵢ[ℂ] H') : CStarModuleUnitary ℂᵐᵒᵖ H H' :=
  ⟨U, fun x y ↦ by
    rw [ComplexRightModule.inner_eq_op, ComplexRightModule.inner_eq_op, U.inner_map_map]⟩

@[simp]
theorem toCStarModuleUnitary_apply (U : H ≃ₗᵢ[ℂ] H') (x : H) : toCStarModuleUnitary U x = U x :=
  (rfl)

@[simp]
theorem toCStarModuleUnitary_refl :
    toCStarModuleUnitary (LinearIsometryEquiv.refl ℂ H) = .refl ℂᵐᵒᵖ H :=
  CStarModuleUnitary.ext fun x ↦ by
    rw [toCStarModuleUnitary_apply, CStarModuleUnitary.refl_apply, LinearIsometryEquiv.coe_refl,
      id_eq]

@[simp]
theorem toCStarModuleUnitary_symm (U : H ≃ₗᵢ[ℂ] H') :
    (toCStarModuleUnitary U).symm = toCStarModuleUnitary U.symm :=
  CStarModuleUnitary.ext fun x ↦ (toCStarModuleUnitary U).symm_apply_eq.2 <| by
    rw [toCStarModuleUnitary_apply, toCStarModuleUnitary_apply, U.apply_symm_apply]

theorem toCStarModuleUnitary_trans (U : H ≃ₗᵢ[ℂ] H') (V : H' ≃ₗᵢ[ℂ] H'') :
    toCStarModuleUnitary (U.trans V) = (toCStarModuleUnitary U).trans (toCStarModuleUnitary V) :=
  CStarModuleUnitary.ext fun x ↦ by
    rw [CStarModuleUnitary.trans_apply, toCStarModuleUnitary_apply, toCStarModuleUnitary_apply,
      toCStarModuleUnitary_apply, LinearIsometryEquiv.trans_apply]

end LinearIsometryEquiv
