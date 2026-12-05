/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.UnitaryModel

/-!
# Checks for the unitary model of `Symᵈ(ℂ²)`

Sanity checks of the magnetic quantum numbers `TauCeti.SU2.magneticWeight`, the invariant norms
`TauCeti.SU2.monomialNorm` and the rescaling `TauCeti.SU2.monomialScale` in low spin, and of the
torus action in the unitary model `TauCeti.SU2.unitaryModel`, in Edmonds's convention
(*Angular Momentum in Quantum Mechanics*, §4.1): the index `i` carries `m = i - d / 2`.
-/

public section

open TauCeti.SU2

/-- In spin `½`, the index `1` carries `m = ½`. -/
example : magneticWeight 1 1 = 1 / 2 := by
  rw [magneticWeight_def]
  norm_num

/-- In spin `1`, the middle index carries `m = 0`. -/
example : magneticWeight 2 1 = 0 := by
  rw [magneticWeight_def]
  norm_num

/-- The indices `i` and `d - i` carry opposite magnetic quantum numbers. -/
example (d i : ℕ) (hi : i ≤ d) : magneticWeight d i + magneticWeight d (d - i) = 0 := by
  rw [magneticWeight_def, magneticWeight_def, Nat.cast_sub hi]
  ring

/-- In spin `½` both monomials `z₁` and `z₂` have invariant norm `1`. -/
example (i : Fin 2) : monomialNorm 1 i = 1 := by
  fin_cases i <;> simp [monomialNorm_def]

/-- In spin `1`, the monomial `z₂²` has invariant norm `√2` and `z₁ z₂` has norm `1`. -/
example : monomialNorm 2 0 = Real.sqrt 2 ∧ monomialNorm 2 1 = 1 := by
  constructor <;> simp [monomialNorm_def]

/-- In spin `½` the rescaling is the identity: the standard representation needs none. -/
example : monomialScale 1 = ContinuousLinearEquiv.refl ℂ _ := by
  ext x i
  fin_cases i <;> simp [monomialNorm_def]

/-- In spin `1` the rescaling multiplies `e₀` and `e₂` by `√2` and fixes `e₁`. -/
example (x : EuclideanSpace ℂ (Fin 3)) :
    monomialScale 2 x = !₂[Real.sqrt 2 * x 0, x 1, Real.sqrt 2 * x 2] := by
  ext i
  fin_cases i <;> simp [monomialNorm_def]

/-- The model of spin `d / 2` has dimension `d + 1`. -/
example (d : ℕ) : (irrepModel d).dim = d + 1 := irrepModel_dim d

/-- In spin `½` the torus element `diag(e^{it}, e^{-it})` multiplies the vector `e_1` of
`m = ½` by `e^{it}`; with the opposite weight `d / 2 - i` of Vilenkin and Klimyk it would be
`e^{-it}`. -/
example (t : ℝ) :
    unitaryModel 1 (torusExp t) (EuclideanSpace.single 1 1) =
      Complex.exp (t * Complex.I) • EuclideanSpace.single 1 1 := by
  rw [unitaryModel_torusExp_single, magneticWeight_def]
  congr 2
  simp only [Fin.val_one, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring
