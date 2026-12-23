/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.LocalField.Norm.Character
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Determinant
public import TauCeti.NumberTheory.LocalField.Unramified.Restriction
/-! # Norm signs for unramified quadratic extensions of nonarchimedean local fields

Valuation parity restricts to the norm sign, also after pullback by the determinant. -/
public section
namespace TauCeti.ClassFieldTheory
open Matrix
variable (n : Type*) [Fintype n] [DecidableEq n]
  (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Algebra.IsQuadraticExtension K L] [IsUnramified K L]
/-- For an unramified quadratic extension of nonarchimedean local fields, valuation parity
upstairs restricts to the norm character downstairs. -/
theorem unramifiedCharacter_neg_one_algebraMap_eq_normCharacter_of_isUnramified
    (a : Kˣ) :
    unramifiedCharacter L (-1 : ℤˣ) (Units.map (algebraMap K L : K →* L) a) =
      normCharacter K L a := by
  rw [unramifiedCharacter_algebraMap, IsUnramified.ramificationIndex_eq_one, pow_one,
    unramifiedCharacter_apply, normCharacter_eq_neg_one_zpow_normalizedValuation]
/-- For an unramified quadratic extension, restriction commutes with determinant pullback. -/
theorem unramifiedCharacter_neg_one_compDet_map_eq_normCharacter_det_of_isUnramified
    (g : GL n K) :
    (unramifiedCharacter L (-1 : ℤˣ)).compDet n (GeneralLinearGroup.map (algebraMap K L) g) =
      normCharacter K L (GeneralLinearGroup.det g) := by
  rw [ContinuousMonoidHom.compDet_apply, GeneralLinearGroup.map_det,
    unramifiedCharacter_neg_one_algebraMap_eq_normCharacter_of_isUnramified K L]
end TauCeti.ClassFieldTheory
