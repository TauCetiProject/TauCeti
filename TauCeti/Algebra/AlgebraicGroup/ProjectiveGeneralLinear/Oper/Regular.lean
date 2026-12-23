/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Groupoid
public import TauCeti.RingTheory.PowerSeries.Trigonometric
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Matrix.Gauge

/-!
# Distinct regular `PGL₂`-opers with isomorphic connections

Let `R` be a `ℚ`-algebra. The `PGL₂`-opers `d + [[0, 0], [1, 0]] dX` and `d + [[0, 1], [1, 0]] dX`
on the formal disc over `R` have different coordinates `q = 0` and `q = 1`, so for `R ≠ 0` no upper
triangular gauge transformation carries one to the other. The underlying connections are
nevertheless isomorphic: with the formal hyperbolic functions `c = cosh X` and `s = sinh X`, the
matrix

`g = [[c - X s, -s], [-s + X c, c]]`

has determinant `c² - s² = 1` and value `1` at `X = 0`, and it is a gauge transformation from the
first connection to the second. So an oper is not determined by its connection.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operGaugeZeroOne R`: the matrix `g`, in `SL₂(R⟦X⟧)`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.matrixGauge_operMatrix_zero_eq_one_iff`: `g` is the only gauge
  transformation of matrices from `[[0, 0], [1, 0]]` to `[[0, 1], [1, 0]]` that is `1` at `X = 0`.
* `TauCeti.ProjectiveGeneralLinear.isIsomorphic_operTangent_zero_one`: the two connections are
  isomorphic in the gauge groupoid of `PGL₂`-connections.
* `TauCeti.ProjectiveGeneralLinear.pointGauge_operTangent_zero_ne_one`: they are not isomorphic as
  opers.
-/

public section

open scoped PowerSeries
open PowerSeries Matrix

namespace TauCeti.ProjectiveGeneralLinear

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The matrix `[[c - X s, -s], [-s + X c, c]]` in `SL₂(R⟦X⟧)`, where `c = cosh X` and
`s = sinh X`. -/
noncomputable def operGaugeZeroOne : SpecialLinearGroup (Fin 2) R⟦X⟧ :=
  ⟨!![cosh R - X * sinh R, -sinh R; -sinh R + X * cosh R, cosh R], by
    rw [det_fin_two_of]
    linear_combination cosh_sq_sub_sinh_sq (A := R)⟩

@[simp]
theorem coe_operGaugeZeroOne :
    (operGaugeZeroOne R : Matrix (Fin 2) (Fin 2) R⟦X⟧) =
      !![cosh R - X * sinh R, -sinh R; -sinh R + X * cosh R, cosh R] := (rfl)

/-- The matrix `TauCeti.ProjectiveGeneralLinear.operGaugeZeroOne` has value `1` at `X = 0`. -/
@[simp]
theorem map_constantCoeff_operGaugeZeroOne :
    GeneralLinearGroup.map constantCoeff (operGaugeZeroOne R : GL (Fin 2) R⟦X⟧) = 1 := by
  refine Units.ext ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The gauge transformation `TauCeti.ProjectiveGeneralLinear.operGaugeZeroOne` carries
`d + [[0, 0], [1, 0]] dX` to `d + [[0, 1], [1, 0]] dX`. -/
theorem matrixGauge_operGaugeZeroOne :
    (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧).matrixGauge (operGaugeZeroOne R) (operMatrix 0) =
      operMatrix 1 := by
  rw [Derivation.matrixGauge_eq_iff]
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, vecMul, dotProduct]

/-- The gauge transformation `TauCeti.ProjectiveGeneralLinear.operGaugeZeroOne` is the only one from
`d + [[0, 0], [1, 0]] dX` to `d + [[0, 1], [1, 0]] dX` that is `1` at `X = 0`. -/
theorem matrixGauge_operMatrix_zero_eq_one_iff {g : GL (Fin 2) R⟦X⟧}
    (hg : GeneralLinearGroup.map constantCoeff g = 1) :
    (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧).matrixGauge g (operMatrix 0) = operMatrix 1 ↔
      g = operGaugeZeroOne R := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matrixGauge_operGaugeZeroOne R⟩
  exact congrArg Subtype.val <| (matrixGauge_constantCoeff_bijective _ _).injective
    (a₁ := ⟨g, h⟩) (a₂ := ⟨operGaugeZeroOne R, matrixGauge_operGaugeZeroOne R⟩)
    (hg.trans (map_constantCoeff_operGaugeZeroOne R).symm)

/-- The image of `TauCeti.ProjectiveGeneralLinear.operGaugeZeroOne` in `PGL₂` carries the
connection of the oper with coordinate `0` to that of the oper with coordinate `1`. -/
theorem pointGauge_operGaugeZeroOne :
    (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧).pointGauge (pointOfMatrix 2 (operGaugeZeroOne R))
      (operTangent R 0) = operTangent R 1 := by
  rw [operTangent_def, pointGauge_pointOfMatrix_tangentOfMatrix, matrixGauge_operGaugeZeroOne,
    operTangent_def]

/-- The regular `PGL₂`-opers with coordinates `0` and `1` have isomorphic underlying
connections. -/
theorem isIsomorphic_operTangent_zero_one :
    CategoryTheory.IsIsomorphic
      (Derivation.GaugeGroupoid.objEquiv (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧) (operTangent R 0))
      (Derivation.GaugeGroupoid.objEquiv (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧) (operTangent R 1)) :=
  Derivation.GaugeGroupoid.isIsomorphic_objEquiv_iff.mpr ⟨_, pointGauge_operGaugeZeroOne R⟩

omit [Algebra ℚ R] in
/-- **An oper is not determined by its connection.** If `2` is invertible in `R ≠ 0`, the regular
`PGL₂`-opers with coordinates `0` and `1` are not isomorphic: no upper triangular gauge
transformation carries one to the other. Over a `ℚ`-algebra their connections are nevertheless
isomorphic (`TauCeti.ProjectiveGeneralLinear.isIsomorphic_operTangent_zero_one`). -/
theorem pointGauge_operTangent_zero_ne_one [Invertible (2 : R)] [Nontrivial R]
    {g : GL (Fin 2) R⟦X⟧} (hg : g ∈ GL2Borel R⟦X⟧) :
    (d⁄dX : Derivation R R⟦X⟧ R⟦X⟧).pointGauge (pointOfMatrix 2 g) (operTangent R 0) ≠
      operTangent R 1 :=
  pointGauge_operTangent_ne _ hg zero_ne_one

end TauCeti.ProjectiveGeneralLinear
