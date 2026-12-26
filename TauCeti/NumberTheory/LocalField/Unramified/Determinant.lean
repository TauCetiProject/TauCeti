/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Character
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ContinuousDet

/-!
# The valuation sign on the general linear group

The sign `g ↦ (-1) ^ v(det g)`, as a continuous character of `GL n L` for a local field `L`.
-/

public noncomputable section

namespace TauCeti

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] (n : Type*) [Fintype n] [DecidableEq n]

/-- The parity of the normalized valuation of the determinant, as a continuous character. -/
def valuationSignDet : Matrix.GeneralLinearGroup n L →ₜ* ℤˣ :=
  (unramifiedCharacter L (-1 : ℤˣ)).comp (Matrix.GeneralLinearGroup.continuousDet n L)

/-- The valuation sign of a matrix is the unramified sign character of its determinant. -/
@[simp]
theorem valuationSignDet_apply (g : Matrix.GeneralLinearGroup n L) :
    valuationSignDet L n g = unramifiedCharacter L (-1 : ℤˣ) g.det := by
  rw [valuationSignDet, ContinuousMonoidHom.comp_toFun,
    Matrix.GeneralLinearGroup.continuousDet_apply]

end TauCeti
