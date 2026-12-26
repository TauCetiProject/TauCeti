/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Norm.Character
public import TauCeti.NumberTheory.LocalField.Unramified.Determinant

/-!
# The norm character of the determinant for an unramified quadratic extension

The valuation sign of the determinant (`TauCeti.valuationSignDet`) over an unramified quadratic
extension of nonarchimedean local fields restricts to the norm character of the determinant.
-/

public section

namespace TauCeti

/-- For an unramified quadratic extension, the valuation sign of the determinant after
scalar extension equals the norm character of the original determinant. -/
@[simp↓]
theorem valuationSignDet_map_eq_normCharacter_det (L : Type*) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {n : Type*} [Fintype n] [DecidableEq n]
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K L] [Algebra.IsQuadraticExtension K L] [IsUnramified K L]
    (g : Matrix.GeneralLinearGroup n K) :
    valuationSignDet L n (g.map (algebraMap K L)) = normCharacter K L g.det := by
  rw [valuationSignDet_apply, Matrix.GeneralLinearGroup.map_det,
    unramifiedCharacter_neg_one_algebraMap_eq_normCharacter]

end TauCeti
