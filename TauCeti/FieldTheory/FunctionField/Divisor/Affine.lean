/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Supported
public import TauCeti.AlgebraicGeometry.WeilDivisor.FractionalIdealDivisor.Basic
public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic

/-!
# Divisors supported on an affine chart

`TauCeti.Divisor.finiteChartEquivFractionalIdeal` identifies divisors supported on the finite
chart of a Dedekind affine model with its invertible fractional ideals. It combines
`TauCeti.Place.heightOneSpectrumEquiv` with
`TauCeti.AlgebraicGeometry.WeilDivisor.fractionalIdealDivisorAddEquiv`.
The two coefficient formulas, `finiteChartEquivFractionalIdeal_apply` and
`finiteChartEquivFractionalIdeal_symm_apply`, use `FractionalIdeal.count`.
-/

public section

open IsDedekindDomain
open scoped nonZeroDivisors

namespace TauCeti.Divisor

open AlgebraicGeometry.WeilDivisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]
  (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra R F]
  [IsScalarTower k R F] [IsFractionRing R F]

/-- Divisors of `F / k` supported at places containing the Dedekind model `R` in their
valuation rings correspond additively to invertible fractional ideals of `R`, whose fraction
field is `F`. -/
noncomputable def finiteChartEquivFractionalIdeal :
    Finsupp.supported ℤ ℤ {P : Place k F | ∀ r : R, algebraMap R F r ∈ P.integers} ≃+
      Additive (FractionalIdeal R⁰ F)ˣ :=
  ((Finsupp.supportedEquivFinsupp (R := ℤ) _).toAddEquiv.trans
      (Finsupp.domCongr (Place.heightOneSpectrumEquiv k F R))).trans
    (fractionalIdealDivisorAddEquiv R F).symm

/-- The divisor of an invertible fractional ideal `I` on the finite chart has coefficient
`FractionalIdeal.count` at each place `Place.ofPrime k F 𝔭`. -/
@[simp]
theorem finiteChartEquivFractionalIdeal_symm_apply
    (I : Additive (FractionalIdeal R⁰ F)ˣ) (𝔭 : HeightOneSpectrum R) :
    coeff (((finiteChartEquivFractionalIdeal (k := k) R).symm I).val : Divisor k F)
        (Place.ofPrime k F 𝔭) =
      FractionalIdeal.count F 𝔭 (Additive.toMul I).val := by
  let D := (finiteChartEquivFractionalIdeal (k := k) R).symm I
  have hD : finiteChartEquivFractionalIdeal R D = I := AddEquiv.apply_symm_apply _ _
  have hcoeff :
      coeff ((fractionalIdealDivisorAddEquiv R F) (finiteChartEquivFractionalIdeal R D)) 𝔭 =
        coeff (D : Divisor k F) (Place.ofPrime k F 𝔭) := by
    rw [finiteChartEquivFractionalIdeal, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    simp only [coeff, LinearEquiv.coe_toAddEquiv]
    exact congrArg (fun P : Place k F ↦ D.val P)
      (Place.coe_heightOneSpectrumEquiv_symm_apply k F 𝔭)
  rw [hD, fractionalIdealDivisorAddEquiv_apply, coeff_fractionalIdealDivisor] at hcoeff
  exact hcoeff.symm

/-- At the height-one prime `𝔭`, the exponent of the associated fractional ideal is the
coefficient of the original divisor at `Place.ofPrime k F 𝔭`. -/
@[simp]
theorem finiteChartEquivFractionalIdeal_apply
    (D : Finsupp.supported ℤ ℤ {P : Place k F | ∀ r : R, algebraMap R F r ∈ P.integers})
    (𝔭 : HeightOneSpectrum R) :
    FractionalIdeal.count F 𝔭 (Additive.toMul (finiteChartEquivFractionalIdeal R D)).val =
      coeff (D : Divisor k F) (Place.ofPrime k F 𝔭) := by
  rw [← finiteChartEquivFractionalIdeal_symm_apply (k := k), AddEquiv.symm_apply_apply]

end TauCeti.Divisor
