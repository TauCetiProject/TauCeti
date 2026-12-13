/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import TauCeti.Analysis.ODE.Complex.LinearSystem

/-!
# Cyclic rows for binary tensors of second-order covariant equations

Roadmap: TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md, PR 5007.
Accepted PR files packet SHA-256: a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6.
This file constructs the tensor first-order system, its graded cyclic rows, and the exact
coefficient-only obstruction to cyclicity of the product coordinate.
-/

public noncomputable section
open Matrix UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.BinaryTensorCyclicity

variable {R : Type*}

/-- The first-order system for the tensor jet `(fg, (Df)g, f(Dg), (Df)(Dg))`. -/
@[expose] def tensorSystemMatrix [CommRing R] (a₁ a₀ b₁ b₀ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 1, 0;
     -a₀, -a₁, 0, 1;
     -b₀, 0, -b₁, 1;
     0, -b₀, -a₀, -(a₁ + b₁)]

/-- Coordinate form of the tensor first-order system. -/
theorem tensorSystemMatrix_mulVec [CommRing R] (a₁ a₀ b₁ b₀ : R) (v : Fin 4 → R) :
    tensorSystemMatrix a₁ a₀ b₁ b₀ *ᵥ v =
      ![v 1 + v 2, -a₀ * v 0 - a₁ * v 1 + v 3,
        -b₀ * v 0 - b₁ * v 2 + v 3, -b₀ * v 1 - a₀ * v 2 - (a₁ + b₁) * v 3] := by
  ext i
  fin_cases i <;>
    simp [tensorSystemMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring_nf

/-- The product coordinate as a row functional on the tensor jet. -/
@[expose] def cyclicRowZero [Zero R] [One R] : Fin 4 → R := ![1, 0, 0, 0]

/-- The first derivative of the product as a row functional on the tensor jet. -/
@[expose] def cyclicRowOne [Zero R] [One R] : Fin 4 → R := ![0, 1, 1, 0]

/-- The second derivative of the product as a row functional on the tensor jet. -/
@[expose] def cyclicRowTwo [CommRing R] (a₁ a₀ b₁ b₀ : R) : Fin 4 → R :=
  ![-(a₀ + b₀), -a₁, -b₁, 2]

/-- The entries of the second cyclic row. -/
theorem cyclicRowTwo_eq [CommRing R] (a₁ a₀ b₁ b₀ : R) :
    cyclicRowTwo a₁ a₀ b₁ b₀ = ![-(a₀ + b₀), -a₁, -b₁, 2] := rfl

/-- The third derivative of the product.  The `d` arguments are the covariant derivatives of the
four equation coefficients at their respective weights. -/
@[expose] def cyclicRowThree [CommRing R]
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) : Fin 4 → R :=
  ![-da₀ - db₀ + a₁ * a₀ + b₁ * b₀,
    a₁ ^ 2 - a₀ - 3 * b₀ - da₁,
    b₁ ^ 2 - 3 * a₀ - b₀ - db₁,
    -3 * (a₁ + b₁)]

/-- The entries of the third cyclic row. -/
theorem cyclicRowThree_eq [CommRing R] (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) :
    cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ =
      ![-da₀ - db₀ + a₁ * a₀ + b₁ * b₀,
        a₁ ^ 2 - a₀ - 3 * b₀ - da₁,
        b₁ ^ 2 - 3 * a₀ - b₀ - db₁,
        -3 * (a₁ + b₁)] := rfl

/-- A coordinatewise graded derivative of a row followed by the first-order tensor system. -/
@[expose] def nextCyclicRow [CommRing R] (D : Fin 4 → R → R) (M : Matrix (Fin 4) (Fin 4) R)
    (c : Fin 4 → R) : Fin 4 → R :=
  fun j ↦ D j (c j) + (c ᵥ* M) j

/-- The fourth cyclic row, constructed by the graded recurrence from the displayed third row. -/
@[expose] def cyclicRowFour [CommRing R] (D : Fin 4 → R → R)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) :
    Fin 4 → R :=
  nextCyclicRow D (tensorSystemMatrix a₁ a₀ b₁ b₀)
    (cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀)

/-- The four entries of the fourth cyclic row, displayed as differential polynomials. -/
theorem cyclicRowFour_eq [CommRing R] (D : Fin 4 → R → R)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) :
    cyclicRowFour D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ =
      ![D 0 (-da₀ - db₀ + a₁ * a₀ + b₁ * b₀) -
          a₀ * (a₁ ^ 2 - a₀ - 3 * b₀ - da₁) -
          b₀ * (b₁ ^ 2 - 3 * a₀ - b₀ - db₁),
        D 1 (a₁ ^ 2 - a₀ - 3 * b₀ - da₁) +
          (-da₀ - db₀ + a₁ * a₀ + b₁ * b₀) -
          a₁ * (a₁ ^ 2 - a₀ - 3 * b₀ - da₁) - b₀ * (-3 * (a₁ + b₁)),
        D 2 (b₁ ^ 2 - 3 * a₀ - b₀ - db₁) +
          (-da₀ - db₀ + a₁ * a₀ + b₁ * b₀) -
          b₁ * (b₁ ^ 2 - 3 * a₀ - b₀ - db₁) - a₀ * (-3 * (a₁ + b₁)),
        D 3 (-3 * (a₁ + b₁)) + (a₁ ^ 2 - a₀ - 3 * b₀ - da₁) +
          (b₁ ^ 2 - 3 * a₀ - b₀ - db₁) - (a₁ + b₁) * (-3 * (a₁ + b₁))] := by
  ext j
  fin_cases j <;>
    simp [cyclicRowFour, nextCyclicRow, cyclicRowThree, tensorSystemMatrix, Matrix.vecMul,
      dotProduct, Fin.sum_univ_four] <;>
    ring_nf

/-- Matrix whose rows are the first four cyclic product functionals. -/
@[expose] def cyclicMatrix [CommRing R] (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![cyclicRowZero 0, cyclicRowZero 1, cyclicRowZero 2, cyclicRowZero 3;
     cyclicRowOne 0, cyclicRowOne 1, cyclicRowOne 2, cyclicRowOne 3;
     cyclicRowTwo a₁ a₀ b₁ b₀ 0, cyclicRowTwo a₁ a₀ b₁ b₀ 1,
       cyclicRowTwo a₁ a₀ b₁ b₀ 2, cyclicRowTwo a₁ a₀ b₁ b₀ 3;
     cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 0,
       cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 1,
       cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 2,
       cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ 3]

/-- Explicit coefficient-only obstruction to cyclicity of the product coordinate. -/
@[expose] def cyclicityDelta [CommRing R] (a₁ a₀ b₁ b₀ da₁ db₁ : R) : R :=
  b₁ ^ 2 - a₁ ^ 2 + 4 * (a₀ - b₀) + 2 * (db₁ - da₁)

/-- The explicit differential-polynomial formula for the cyclicity obstruction. -/
theorem cyclicityDelta_eq [CommRing R] (a₁ a₀ b₁ b₀ da₁ db₁ : R) :
    cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ =
      b₁ ^ 2 - a₁ ^ 2 + 4 * (a₀ - b₀) + 2 * (db₁ - da₁) := rfl

/-- The determinant of the cyclic matrix is the explicit weight-four obstruction `δ`. -/
theorem det_cyclicMatrix [CommRing R] (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) :
    (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀).det =
      cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ := by
  rw [Matrix.det_succ_row_zero]
  simp [cyclicMatrix, cyclicRowZero, cyclicRowOne, cyclicRowTwo, cyclicRowThree,
    cyclicityDelta, Matrix.det_fin_three, Fin.sum_univ_four]
  ring_nf

/-- Equal equations have vanishing cyclicity obstruction. -/
@[simp]
theorem cyclicityDelta_self [CommRing R] (a₁ a₀ da₁ : R) :
    cyclicityDelta a₁ a₀ a₁ a₀ da₁ da₁ = 0 := by
  simp [cyclicityDelta]

/-- The obstruction is homogeneous of modular weight four when the second-order coefficients
have weights two and four and their Serre derivatives have weight four. -/
theorem cyclicityDelta_scale [CommRing R] (u a₁ a₀ b₁ b₀ da₁ db₁ : R) :
    cyclicityDelta (u ^ 2 * a₁) (u ^ 4 * a₀) (u ^ 2 * b₁) (u ^ 4 * b₀)
        (u ^ 4 * da₁) (u ^ 4 * db₁) =
      u ^ 4 * cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ := by
  simp only [cyclicityDelta]
  ring_nf

/-- The cyclicity obstruction as a scalar function on the upper half-plane. -/
@[expose] def serreCyclicityDelta
    (a₁ a₀ b₁ b₀ : ℍ → ℂ) : ℍ → ℂ :=
  fun z ↦ cyclicityDelta (a₁ z) (a₀ z) (b₁ z) (b₀ z)
    (Derivative.serreDerivative 2 a₁ z) (Derivative.serreDerivative 2 b₁ z)

/-- Function-level differential-polynomial formula for the Serre cyclicity obstruction. -/
theorem serreCyclicityDelta_eq (a₁ a₀ b₁ b₀ : ℍ → ℂ) :
    serreCyclicityDelta a₁ a₀ b₁ b₀ =
      (b₁ * b₁ - a₁ * a₁) + (4 : ℂ) • (a₀ - b₀) +
        (2 : ℂ) • (Derivative.serreDerivative 2 b₁ - Derivative.serreDerivative 2 a₁) := by
  ext z
  simp [serreCyclicityDelta, cyclicityDelta]
  ring_nf

/-- The explicit obstruction is holomorphic whenever the four original coefficients are.  Its
derivative terms are obtained from those coefficients, rather than supplied as an analytic
obstruction premise. -/
theorem serreCyclicityDelta_mdifferentiable (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) :
    MDiff (serreCyclicityDelta a₁ a₀ b₁ b₀) := by
  rw [serreCyclicityDelta_eq]
  have hda₁ := Derivative.serreDerivative_mdifferentiable 2 ha₁
  have hdb₁ := Derivative.serreDerivative_mdifferentiable 2 hb₁
  exact (((hb₁.mul hb₁).sub (ha₁.mul ha₁)).add
    (mdifferentiable_const.mul (ha₀.sub hb₀))).add
      (mdifferentiable_const.mul (hdb₁.sub hda₁))

/-- In a holomorphic chart, analyticity of the obstruction is derived from the original four
coefficient functions. -/
theorem serreCyclicityDelta_analyticOnNhd_chart (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hUH : U ⊆ upperHalfPlaneSet)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) :
    AnalyticOnNhd ℂ
      (serreCyclicityDelta a₁ a₀ b₁ b₀ ∘ UpperHalfPlane.ofComplex) U := by
  have hdelta := serreCyclicityDelta_mdifferentiable a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀
  exact ((UpperHalfPlane.mdifferentiable_iff.mp hdelta).mono hUH).analyticOnNhd hU

/-- If the original coefficients have modular weights two and four on a subgroup element, then
the explicit cyclicity obstruction has modular weight four. -/
theorem serreCyclicityDelta_slash_invariant (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (hb₁ : MDiff b₁) (γ : SL(2, ℤ))
    (ha₁γ : a₁ ∣[(2 : ℤ)] γ = a₁) (ha₀γ : a₀ ∣[(4 : ℤ)] γ = a₀)
    (hb₁γ : b₁ ∣[(2 : ℤ)] γ = b₁) (hb₀γ : b₀ ∣[(4 : ℤ)] γ = b₀) :
    serreCyclicityDelta a₁ a₀ b₁ b₀ ∣[(4 : ℤ)] γ =
      serreCyclicityDelta a₁ a₀ b₁ b₀ := by
  have hda₁ := Derivative.serreDerivative_slash_invariant ha₁ ha₁γ
  have hdb₁ := Derivative.serreDerivative_slash_invariant hb₁ hb₁γ
  have haa : (a₁ * a₁) ∣[(4 : ℤ)] γ = a₁ * a₁ := by
    simpa using (ModularForm.mul_slash_SL2 2 2 γ a₁ a₁).trans
      (congrArg₂ (· * ·) ha₁γ ha₁γ)
  have hbb : (b₁ * b₁) ∣[(4 : ℤ)] γ = b₁ * b₁ := by
    simpa using (ModularForm.mul_slash_SL2 2 2 γ b₁ b₁).trans
      (congrArg₂ (· * ·) hb₁γ hb₁γ)
  have hda₁' : Derivative.serreDerivative 2 a₁ ∣[(4 : ℤ)] γ =
      Derivative.serreDerivative 2 a₁ := by
    simpa using hda₁
  have hdb₁' : Derivative.serreDerivative 2 b₁ ∣[(4 : ℤ)] γ =
      Derivative.serreDerivative 2 b₁ := by
    simpa using hdb₁
  have hquad : (b₁ * b₁ - a₁ * a₁) ∣[(4 : ℤ)] γ = b₁ * b₁ - a₁ * a₁ := by
    rw [SlashAction.sub_slash, hbb, haa]
  have hconstant : ((4 : ℂ) • (a₀ - b₀)) ∣[(4 : ℤ)] γ =
      (4 : ℂ) • (a₀ - b₀) := by
    rw [ModularForm.SL_smul_slash, SlashAction.sub_slash, ha₀γ, hb₀γ]
  have hderivative :
      ((2 : ℂ) • (Derivative.serreDerivative 2 b₁ - Derivative.serreDerivative 2 a₁))
          ∣[(4 : ℤ)] γ =
        (2 : ℂ) • (Derivative.serreDerivative 2 b₁ - Derivative.serreDerivative 2 a₁) := by
    rw [ModularForm.SL_smul_slash, SlashAction.sub_slash, hdb₁', hda₁']
  rw [serreCyclicityDelta_eq]
  rw [SlashAction.add_slash, SlashAction.add_slash, hquad, hconstant, hderivative]

/-- Weights of the coefficients of the canonical monic order-four operator, from its constant
coefficient through its third-derivative coefficient. -/
@[expose] def canonicalCoefficientWeight : Fin 4 → ℕ := ![8, 6, 4, 2]

/-- Integral version of the canonical coefficient weights, used by slash actions. -/
@[expose] def canonicalCoefficientIntWeight : Fin 4 → ℤ := ![8, 6, 4, 2]

/-- Weights of the four cyclic rows `C₀,…,C₃`. -/
@[expose] def cyclicRowIntWeight : Fin 4 → ℤ := ![0, 2, 4, 6]

/-- Weight shifts of the four tensor-jet coordinates. -/
@[expose] def tensorCoordinateIntWeight : Fin 4 → ℤ := ![0, 2, 2, 4]

/-- The canonical coefficient in position `j` has the required weight `2(4-j)`. -/
theorem canonicalCoefficientWeight_eq (j : Fin 4) :
    canonicalCoefficientWeight j = 2 * (4 - j) := by
  fin_cases j <;> decide

/-- The coefficient row of the canonical monic fourth-order equation on the cyclic locus. -/
@[expose] def canonicalCoefficientRow [Field R] (D : Fin 4 → R → R)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) : Fin 4 → R :=
  -(cyclicRowFour D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ᵥ*
    (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀)⁻¹)

/-- The canonical coefficient row is the unique row whose product with the cyclic matrix is the
negative fourth cyclic row. -/
theorem canonicalCoefficientRow_vecMul_cyclicMatrix [Field R] (D : Fin 4 → R → R)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R)
    (hδ : cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ ≠ 0) :
    canonicalCoefficientRow D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ᵥ*
        cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ =
      -cyclicRowFour D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ := by
  change (-(cyclicRowFour D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ᵥ*
    (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀)⁻¹)) ᵥ*
      cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ = _
  rw [neg_vecMul, vecMul_vecMul,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simpa [det_cyclicMatrix] using hδ)), vecMul_one]

/-- The canonical coefficient row is characterized uniquely by its cyclic-matrix equation. -/
theorem eq_canonicalCoefficientRow_of_vecMul_eq [Field R] (D : Fin 4 → R → R)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R)
    (hδ : cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ ≠ 0) (c : Fin 4 → R)
    (hc : c ᵥ* cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ =
      -cyclicRowFour D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀) :
    c = canonicalCoefficientRow D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ := by
  apply_fun (· ᵥ* (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀)⁻¹) at hc
  rw [vecMul_vecMul, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (by simpa [det_cyclicMatrix] using hδ)), vecMul_one,
    neg_vecMul] at hc
  simpa only [canonicalCoefficientRow] using hc

/-- The canonical row gives the monic fourth-order relation on every tensor-jet vector. -/
theorem canonical_monic_relation [Field R] (D : Fin 4 → R → R)
    (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R)
    (hδ : cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ ≠ 0) (v : Fin 4 → R) :
    cyclicRowFour D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ⬝ᵥ v +
      canonicalCoefficientRow D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ⬝ᵥ
        (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ *ᵥ v) = 0 := by
  rw [dotProduct_mulVec,
    canonicalCoefficientRow_vecMul_cyclicMatrix D a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ hδ]
  simp

/-- The cyclic matrix is nonsingular exactly where the explicit obstruction is nonzero. -/
theorem cyclicMatrix_nonsingular_iff [Field R] (a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : R) :
    (cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀).Nonsingular ↔
      cyclicityDelta a₁ a₀ b₁ b₀ da₁ db₁ ≠ 0 := by
  rw [Matrix.nonsingular_iff_det_ne_zero, det_cyclicMatrix]

/-- The four tensor-jet functions associated to a pair of scalar solutions. -/
@[expose] def serreTensorJet (k l : ℂ) (f g : ℍ → ℂ) : Fin 4 → ℍ → ℂ :=
  ![f * g, (Derivative.serreDerivative k f) * g,
    f * Derivative.serreDerivative l g,
    (Derivative.serreDerivative k f) * Derivative.serreDerivative l g]

/-- The weight-correct derivatives of the four tensor-jet coordinates. -/
@[expose] def serreTensorJetDerivative (k l : ℂ) (f g : ℍ → ℂ) : Fin 4 → ℍ → ℂ :=
  ![Derivative.serreDerivative (k + l) (f * g),
    Derivative.serreDerivative (k + l + 2) ((Derivative.serreDerivative k f) * g),
    Derivative.serreDerivative (k + l + 2) (f * Derivative.serreDerivative l g),
    Derivative.serreDerivative (k + l + 4)
      ((Derivative.serreDerivative k f) * Derivative.serreDerivative l g)]

/-- The weights of the four coefficients in a row representing a third product derivative. -/
@[expose] def thirdCyclicCoefficientWeight : Fin 4 → ℂ := ![6, 4, 4, 2]

/-- Integral weights of the entries of the third cyclic row. -/
@[expose] def thirdCyclicCoefficientIntWeight : Fin 4 → ℤ := ![6, 4, 4, 2]

/-- Integral weights of the entries of the fourth cyclic row. -/
@[expose] def fourthCyclicCoefficientIntWeight : Fin 4 → ℤ := ![8, 6, 6, 4]

/-- The coordinatewise Serre derivative appropriate to a third cyclic row. -/
@[expose] def thirdCyclicRowDerivative : Fin 4 → (ℍ → ℂ) → ℍ → ℂ :=
  fun j ↦ Derivative.serreDerivative (thirdCyclicCoefficientWeight j)

/-- The actual third cyclic row obtained from the four original coefficients and their
weight-correct Serre derivatives. -/
@[expose] def actualThirdCyclicRow (a₁ a₀ b₁ b₀ : ℍ → ℂ) : Fin 4 → ℍ → ℂ :=
  cyclicRowThree a₁ a₀ b₁ b₀
    (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)

/-- The four differential-polynomial entries of the actual third cyclic row. -/
theorem actualThirdCyclicRow_eq (a₁ a₀ b₁ b₀ : ℍ → ℂ) :
    actualThirdCyclicRow a₁ a₀ b₁ b₀ =
      ![-Derivative.serreDerivative 4 a₀ - Derivative.serreDerivative 4 b₀ + a₁ * a₀ + b₁ * b₀,
        a₁ ^ 2 - a₀ - 3 * b₀ - Derivative.serreDerivative 2 a₁,
        b₁ ^ 2 - 3 * a₀ - b₀ - Derivative.serreDerivative 2 b₁,
        -3 * (a₁ + b₁)] := by
  ext j z
  fin_cases j <;>
    simp [actualThirdCyclicRow, cyclicRowThree, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The actual fourth cyclic row, obtained by applying the graded recurrence to the actual
third row. -/
@[expose] def actualFourthCyclicRow (a₁ a₀ b₁ b₀ : ℍ → ℂ) : Fin 4 → ℍ → ℂ :=
  cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀
    (Derivative.serreDerivative 2 a₁) (Derivative.serreDerivative 4 a₀)
    (Derivative.serreDerivative 2 b₁) (Derivative.serreDerivative 4 b₀)

/-- Every entry of the actual third cyclic row is holomorphic when the original coefficients
are holomorphic. -/
theorem actualThirdCyclicRow_mdifferentiable (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀) (j : Fin 4) :
    MDiff (actualThirdCyclicRow a₁ a₀ b₁ b₀ j) := by
  have hda₁ := Derivative.serreDerivative_mdifferentiable 2 ha₁
  have hda₀ := Derivative.serreDerivative_mdifferentiable 4 ha₀
  have hdb₁ := Derivative.serreDerivative_mdifferentiable 2 hb₁
  have hdb₀ := Derivative.serreDerivative_mdifferentiable 4 hb₀
  have h3a₀ : MDiff (3 * a₀) := by
    convert ha₀.const_smul (3 : ℂ) using 1
  have h3b₀ : MDiff (3 * b₀) := by
    convert hb₀.const_smul (3 : ℂ) using 1
  have h3sum : MDiff (3 * (a₁ + b₁)) := by
    convert (ha₁.add hb₁).const_smul (3 : ℂ) using 1
  fin_cases j
  · simpa [actualThirdCyclicRow_eq] using
      (((hda₀.neg.sub hdb₀).add (ha₁.mul ha₀)).add (hb₁.mul hb₀))
  · simpa [actualThirdCyclicRow_eq, pow_two] using
      (((ha₁.mul ha₁).sub ha₀).sub h3b₀).sub hda₁
  · simpa [actualThirdCyclicRow_eq, pow_two] using
      (((hb₁.mul hb₁).sub h3a₀).sub hb₀).sub hdb₁
  · simpa [actualThirdCyclicRow_eq] using
      h3sum.neg

/-- Native Serre covariance derives the exact weights `6,4,4,2` of the actual third cyclic
row directly from the original weight-two/four coefficient hypotheses. -/
theorem actualThirdCyclicRow_slash_invariant (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (γ : SL(2, ℤ))
    (ha₁γ : a₁ ∣[(2 : ℤ)] γ = a₁) (ha₀γ : a₀ ∣[(4 : ℤ)] γ = a₀)
    (hb₁γ : b₁ ∣[(2 : ℤ)] γ = b₁) (hb₀γ : b₀ ∣[(4 : ℤ)] γ = b₀) (j : Fin 4) :
    actualThirdCyclicRow a₁ a₀ b₁ b₀ j ∣[thirdCyclicCoefficientIntWeight j] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ j := by
  have hda₁γ := Derivative.serreDerivative_slash_invariant ha₁ ha₁γ
  have hda₀γ := Derivative.serreDerivative_slash_invariant ha₀ ha₀γ
  have hdb₁γ := Derivative.serreDerivative_slash_invariant hb₁ hb₁γ
  have hdb₀γ := Derivative.serreDerivative_slash_invariant hb₀ hb₀γ
  have hda₁γ' : Derivative.serreDerivative 2 a₁ ∣[(4 : ℤ)] γ =
      Derivative.serreDerivative 2 a₁ := by simpa using hda₁γ
  have hda₀γ' : Derivative.serreDerivative 4 a₀ ∣[(6 : ℤ)] γ =
      Derivative.serreDerivative 4 a₀ := by simpa using hda₀γ
  have hdb₁γ' : Derivative.serreDerivative 2 b₁ ∣[(4 : ℤ)] γ =
      Derivative.serreDerivative 2 b₁ := by simpa using hdb₁γ
  have hdb₀γ' : Derivative.serreDerivative 4 b₀ ∣[(6 : ℤ)] γ =
      Derivative.serreDerivative 4 b₀ := by simpa using hdb₀γ
  have ha₁a₀ : (a₁ * a₀) ∣[(6 : ℤ)] γ = a₁ * a₀ := by
    simpa using (ModularForm.mul_slash_SL2 2 4 γ a₁ a₀).trans
      (congrArg₂ (fun f g ↦ f * g) ha₁γ ha₀γ)
  have hb₁b₀ : (b₁ * b₀) ∣[(6 : ℤ)] γ = b₁ * b₀ := by
    simpa using (ModularForm.mul_slash_SL2 2 4 γ b₁ b₀).trans
      (congrArg₂ (fun f g ↦ f * g) hb₁γ hb₀γ)
  have ha₁sq : (a₁ ^ 2) ∣[(4 : ℤ)] γ = a₁ ^ 2 := by
    simpa [pow_two] using (ModularForm.mul_slash_SL2 2 2 γ a₁ a₁).trans
      (congrArg₂ (fun f g ↦ f * g) ha₁γ ha₁γ)
  have hb₁sq : (b₁ ^ 2) ∣[(4 : ℤ)] γ = b₁ ^ 2 := by
    simpa [pow_two] using (ModularForm.mul_slash_SL2 2 2 γ b₁ b₁).trans
      (congrArg₂ (fun f g ↦ f * g) hb₁γ hb₁γ)
  have h3a₀ : (3 * a₀) ∣[(4 : ℤ)] γ = 3 * a₀ := by
    change ((3 : ℂ) • a₀) ∣[(4 : ℤ)] γ = (3 : ℂ) • a₀
    rw [ModularForm.SL_smul_slash, ha₀γ]
  have h3b₀ : (3 * b₀) ∣[(4 : ℤ)] γ = 3 * b₀ := by
    change ((3 : ℂ) • b₀) ∣[(4 : ℤ)] γ = (3 : ℂ) • b₀
    rw [ModularForm.SL_smul_slash, hb₀γ]
  have hneg3sum : (-3 * (a₁ + b₁)) ∣[(2 : ℤ)] γ = -3 * (a₁ + b₁) := by
    change ((-3 : ℂ) • (a₁ + b₁)) ∣[(2 : ℤ)] γ =
      (-3 : ℂ) • (a₁ + b₁)
    rw [ModularForm.SL_smul_slash, SlashAction.add_slash, ha₁γ, hb₁γ]
  fin_cases j
  · change actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 ∣[(6 : ℤ)] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ 0
    rw [show actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 =
        -Derivative.serreDerivative 4 a₀ - Derivative.serreDerivative 4 b₀ + a₁ * a₀ +
          b₁ * b₀ from congrFun (actualThirdCyclicRow_eq a₁ a₀ b₁ b₀) 0]
    rw [SlashAction.add_slash, SlashAction.add_slash, SlashAction.sub_slash,
      SlashAction.neg_slash, hda₀γ', hdb₀γ', ha₁a₀, hb₁b₀]
  · change actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 ∣[(4 : ℤ)] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ 1
    rw [show actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 =
        a₁ ^ 2 - a₀ - 3 * b₀ - Derivative.serreDerivative 2 a₁ from
          congrFun (actualThirdCyclicRow_eq a₁ a₀ b₁ b₀) 1]
    rw [SlashAction.sub_slash, SlashAction.sub_slash, SlashAction.sub_slash,
      ha₁sq, ha₀γ, h3b₀, hda₁γ']
  · change actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 ∣[(4 : ℤ)] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ 2
    rw [show actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 =
        b₁ ^ 2 - 3 * a₀ - b₀ - Derivative.serreDerivative 2 b₁ from
          congrFun (actualThirdCyclicRow_eq a₁ a₀ b₁ b₀) 2]
    rw [SlashAction.sub_slash, SlashAction.sub_slash, SlashAction.sub_slash,
      hb₁sq, h3a₀, hb₀γ, hdb₁γ']
  · change actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 ∣[(2 : ℤ)] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ 3
    rw [show actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 = -3 * (a₁ + b₁) from
        congrFun (actualThirdCyclicRow_eq a₁ a₀ b₁ b₀) 3]
    exact hneg3sum

/-- The actual fourth row written in terms of the actual third row makes its graded weights
transparent. -/
theorem actualFourthCyclicRow_eq (a₁ a₀ b₁ b₀ : ℍ → ℂ) :
    actualFourthCyclicRow a₁ a₀ b₁ b₀ =
      ![Derivative.serreDerivative 6 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 0) -
          a₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 -
          b₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2,
        Derivative.serreDerivative 4 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 1) +
          actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 -
          a₁ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 -
          b₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3,
        Derivative.serreDerivative 4 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 2) +
          actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 -
          b₁ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 -
          a₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3,
        Derivative.serreDerivative 2 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 3) +
          actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 +
          actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 -
      (a₁ + b₁) * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3] := by
  rw [actualFourthCyclicRow, cyclicRowFour_eq]
  rfl

/-- Native covariance likewise derives the exact fourth-row weights `8,6,6,4`. -/
theorem actualFourthCyclicRow_slash_invariant (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (γ : SL(2, ℤ))
    (ha₁γ : a₁ ∣[(2 : ℤ)] γ = a₁) (ha₀γ : a₀ ∣[(4 : ℤ)] γ = a₀)
    (hb₁γ : b₁ ∣[(2 : ℤ)] γ = b₁) (hb₀γ : b₀ ∣[(4 : ℤ)] γ = b₀) (j : Fin 4) :
    actualFourthCyclicRow a₁ a₀ b₁ b₀ j ∣[fourthCyclicCoefficientIntWeight j] γ =
      actualFourthCyclicRow a₁ a₀ b₁ b₀ j := by
  have hC₀ := actualThirdCyclicRow_slash_invariant a₁ a₀ b₁ b₀
    ha₁ ha₀ hb₁ hb₀ γ ha₁γ ha₀γ hb₁γ hb₀γ 0
  have hC₁ := actualThirdCyclicRow_slash_invariant a₁ a₀ b₁ b₀
    ha₁ ha₀ hb₁ hb₀ γ ha₁γ ha₀γ hb₁γ hb₀γ 1
  have hC₂ := actualThirdCyclicRow_slash_invariant a₁ a₀ b₁ b₀
    ha₁ ha₀ hb₁ hb₀ γ ha₁γ ha₀γ hb₁γ hb₀γ 2
  have hC₃ := actualThirdCyclicRow_slash_invariant a₁ a₀ b₁ b₀
    ha₁ ha₀ hb₁ hb₀ γ ha₁γ ha₀γ hb₁γ hb₀γ 3
  change actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 ∣[(6 : ℤ)] γ =
    actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 at hC₀
  change actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 ∣[(4 : ℤ)] γ =
    actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 at hC₁
  change actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 ∣[(4 : ℤ)] γ =
    actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 at hC₂
  change actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 ∣[(2 : ℤ)] γ =
    actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 at hC₃
  have hDC₀ := Derivative.serreDerivative_slash_invariant
    (actualThirdCyclicRow_mdifferentiable a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ 0) hC₀
  have hDC₁ := Derivative.serreDerivative_slash_invariant
    (actualThirdCyclicRow_mdifferentiable a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ 1) hC₁
  have hDC₂ := Derivative.serreDerivative_slash_invariant
    (actualThirdCyclicRow_mdifferentiable a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ 2) hC₂
  have hDC₃ := Derivative.serreDerivative_slash_invariant
    (actualThirdCyclicRow_mdifferentiable a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ 3) hC₃
  have hC₀' : actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 ∣[(6 : ℤ)] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 := hC₀
  have hC₁' : actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 ∣[(4 : ℤ)] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 := hC₁
  have hC₂' : actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 ∣[(4 : ℤ)] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 := hC₂
  have hC₃' : actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 ∣[(2 : ℤ)] γ =
      actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 := hC₃
  have hDC₀' : Derivative.serreDerivative 6 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 0)
      ∣[(8 : ℤ)] γ = Derivative.serreDerivative 6 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 0) := by
    simpa using hDC₀
  have hDC₁' : Derivative.serreDerivative 4 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 1)
      ∣[(6 : ℤ)] γ = Derivative.serreDerivative 4 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 1) := by
    simpa using hDC₁
  have hDC₂' : Derivative.serreDerivative 4 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 2)
      ∣[(6 : ℤ)] γ = Derivative.serreDerivative 4 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 2) := by
    simpa using hDC₂
  have hDC₃' : Derivative.serreDerivative 2 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 3)
      ∣[(4 : ℤ)] γ = Derivative.serreDerivative 2 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 3) := by
    simpa using hDC₃
  have ha₀C₁ : (a₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1) ∣[(8 : ℤ)] γ =
      a₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 := by
    simpa using (ModularForm.mul_slash_SL2 4 4 γ a₀ _).trans
      (congrArg₂ (fun f g ↦ f * g) ha₀γ hC₁')
  have hb₀C₂ : (b₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2) ∣[(8 : ℤ)] γ =
      b₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 := by
    simpa using (ModularForm.mul_slash_SL2 4 4 γ b₀ _).trans
      (congrArg₂ (fun f g ↦ f * g) hb₀γ hC₂')
  have ha₁C₁ : (a₁ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1) ∣[(6 : ℤ)] γ =
      a₁ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 := by
    simpa using (ModularForm.mul_slash_SL2 2 4 γ a₁ _).trans
      (congrArg₂ (fun f g ↦ f * g) ha₁γ hC₁')
  have hb₀C₃ : (b₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3) ∣[(6 : ℤ)] γ =
      b₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 := by
    simpa using (ModularForm.mul_slash_SL2 4 2 γ b₀ _).trans
      (congrArg₂ (fun f g ↦ f * g) hb₀γ hC₃')
  have hb₁C₂ : (b₁ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2) ∣[(6 : ℤ)] γ =
      b₁ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 := by
    simpa using (ModularForm.mul_slash_SL2 2 4 γ b₁ _).trans
      (congrArg₂ (fun f g ↦ f * g) hb₁γ hC₂')
  have ha₀C₃ : (a₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3) ∣[(6 : ℤ)] γ =
      a₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 := by
    simpa using (ModularForm.mul_slash_SL2 4 2 γ a₀ _).trans
      (congrArg₂ (fun f g ↦ f * g) ha₀γ hC₃')
  have hsum : (a₁ + b₁) ∣[(2 : ℤ)] γ = a₁ + b₁ := by
    rw [SlashAction.add_slash, ha₁γ, hb₁γ]
  have hsumC₃ : ((a₁ + b₁) * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3) ∣[(4 : ℤ)] γ =
      (a₁ + b₁) * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 := by
    simpa using (ModularForm.mul_slash_SL2 2 2 γ (a₁ + b₁) _).trans
      (congrArg₂ (fun f g ↦ f * g) hsum hC₃')
  fin_cases j
  · change actualFourthCyclicRow a₁ a₀ b₁ b₀ 0 ∣[(8 : ℤ)] γ =
      actualFourthCyclicRow a₁ a₀ b₁ b₀ 0
    rw [show actualFourthCyclicRow a₁ a₀ b₁ b₀ 0 =
        Derivative.serreDerivative 6 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 0) -
          a₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 -
          b₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 from
            congrFun (actualFourthCyclicRow_eq a₁ a₀ b₁ b₀) 0]
    rw [SlashAction.sub_slash, SlashAction.sub_slash, hDC₀', ha₀C₁, hb₀C₂]
  · change actualFourthCyclicRow a₁ a₀ b₁ b₀ 1 ∣[(6 : ℤ)] γ =
      actualFourthCyclicRow a₁ a₀ b₁ b₀ 1
    rw [show actualFourthCyclicRow a₁ a₀ b₁ b₀ 1 =
        Derivative.serreDerivative 4 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 1) +
          actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 - a₁ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 -
          b₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 from
            congrFun (actualFourthCyclicRow_eq a₁ a₀ b₁ b₀) 1]
    rw [SlashAction.sub_slash, SlashAction.sub_slash, SlashAction.add_slash,
      hDC₁', hC₀', ha₁C₁, hb₀C₃]
  · change actualFourthCyclicRow a₁ a₀ b₁ b₀ 2 ∣[(6 : ℤ)] γ =
      actualFourthCyclicRow a₁ a₀ b₁ b₀ 2
    rw [show actualFourthCyclicRow a₁ a₀ b₁ b₀ 2 =
        Derivative.serreDerivative 4 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 2) +
          actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 - b₁ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 -
          a₀ * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 from
            congrFun (actualFourthCyclicRow_eq a₁ a₀ b₁ b₀) 2]
    rw [SlashAction.sub_slash, SlashAction.sub_slash, SlashAction.add_slash,
      hDC₂', hC₀', hb₁C₂, ha₀C₃]
  · change actualFourthCyclicRow a₁ a₀ b₁ b₀ 3 ∣[(4 : ℤ)] γ =
      actualFourthCyclicRow a₁ a₀ b₁ b₀ 3
    rw [show actualFourthCyclicRow a₁ a₀ b₁ b₀ 3 =
        Derivative.serreDerivative 2 (actualThirdCyclicRow a₁ a₀ b₁ b₀ 3) +
          actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 + actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 -
          (a₁ + b₁) * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 from
            congrFun (actualFourthCyclicRow_eq a₁ a₀ b₁ b₀) 3]
    rw [SlashAction.sub_slash, SlashAction.add_slash, SlashAction.add_slash,
      hDC₃', hC₁', hC₂', hsumC₃]

/-- Under the original modular covariance hypotheses, the actual cyclic matrix transforms by
the row weights `0,2,4,6` minus the tensor-coordinate shifts `0,2,2,4`. -/
theorem actualCyclicMatrix_apply_smul (a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (ha₁ : MDiff a₁) (ha₀ : MDiff a₀) (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (γ : SL(2, ℤ))
    (ha₁γ : a₁ ∣[(2 : ℤ)] γ = a₁) (ha₀γ : a₀ ∣[(4 : ℤ)] γ = a₀)
    (hb₁γ : b₁ ∣[(2 : ℤ)] γ = b₁) (hb₀γ : b₀ ∣[(4 : ℤ)] γ = b₀) (z : ℍ) :
    cyclicMatrix (a₁ (γ • z)) (a₀ (γ • z)) (b₁ (γ • z)) (b₀ (γ • z))
        (Derivative.serreDerivative 2 a₁ (γ • z))
        (Derivative.serreDerivative 4 a₀ (γ • z))
        (Derivative.serreDerivative 2 b₁ (γ • z))
        (Derivative.serreDerivative 4 b₀ (γ • z)) =
      fun i j ↦ denom γ z ^ (cyclicRowIntWeight i - tensorCoordinateIntWeight j) *
        cyclicMatrix (a₁ z) (a₀ z) (b₁ z) (b₀ z)
          (Derivative.serreDerivative 2 a₁ z) (Derivative.serreDerivative 4 a₀ z)
          (Derivative.serreDerivative 2 b₁ z) (Derivative.serreDerivative 4 b₀ z) i j := by
  have hda₁γ := Derivative.serreDerivative_slash_invariant ha₁ ha₁γ
  have hda₀γ := Derivative.serreDerivative_slash_invariant ha₀ ha₀γ
  have hdb₁γ := Derivative.serreDerivative_slash_invariant hb₁ hb₁γ
  have hdb₀γ := Derivative.serreDerivative_slash_invariant hb₀ hb₀γ
  have ha₁z := (ModularForm.slash_action_eq'_iff 2 a₁ γ z).mp (congrFun ha₁γ z)
  have ha₀z := (ModularForm.slash_action_eq'_iff 4 a₀ γ z).mp (congrFun ha₀γ z)
  have hb₁z := (ModularForm.slash_action_eq'_iff 2 b₁ γ z).mp (congrFun hb₁γ z)
  have hb₀z := (ModularForm.slash_action_eq'_iff 4 b₀ γ z).mp (congrFun hb₀γ z)
  have hda₁z := (ModularForm.slash_action_eq'_iff 4
    (Derivative.serreDerivative 2 a₁) γ z).mp (congrFun hda₁γ z)
  have hda₀z := (ModularForm.slash_action_eq'_iff 6
    (Derivative.serreDerivative 4 a₀) γ z).mp (congrFun hda₀γ z)
  have hdb₁z := (ModularForm.slash_action_eq'_iff 4
    (Derivative.serreDerivative 2 b₁) γ z).mp (congrFun hdb₁γ z)
  have hdb₀z := (ModularForm.slash_action_eq'_iff 6
    (Derivative.serreDerivative 4 b₀) γ z).mp (congrFun hdb₀γ z)
  have hC₃₀ := (ModularForm.slash_action_eq'_iff 6
    (actualThirdCyclicRow a₁ a₀ b₁ b₀ 0) γ z).mp (congrFun
      (actualThirdCyclicRow_slash_invariant a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ γ
        ha₁γ ha₀γ hb₁γ hb₀γ 0) z)
  have hC₃₁ := (ModularForm.slash_action_eq'_iff 4
    (actualThirdCyclicRow a₁ a₀ b₁ b₀ 1) γ z).mp (congrFun
      (actualThirdCyclicRow_slash_invariant a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ γ
        ha₁γ ha₀γ hb₁γ hb₀γ 1) z)
  have hC₃₂ := (ModularForm.slash_action_eq'_iff 4
    (actualThirdCyclicRow a₁ a₀ b₁ b₀ 2) γ z).mp (congrFun
      (actualThirdCyclicRow_slash_invariant a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ γ
        ha₁γ ha₀γ hb₁γ hb₀γ 2) z)
  have hC₃₃ := (ModularForm.slash_action_eq'_iff 2
    (actualThirdCyclicRow a₁ a₀ b₁ b₀ 3) γ z).mp (congrFun
      (actualThirdCyclicRow_slash_invariant a₁ a₀ b₁ b₀ ha₁ ha₀ hb₁ hb₀ γ
        ha₁γ ha₀γ hb₁γ hb₀γ 3) z)
  ext i j
  fin_cases i
  · fin_cases j <;> simp [cyclicMatrix, cyclicRowZero, cyclicRowIntWeight,
      tensorCoordinateIntWeight]
  · fin_cases j <;> simp [cyclicMatrix, cyclicRowOne, cyclicRowIntWeight,
      tensorCoordinateIntWeight]
  · fin_cases j
    · change -(a₀ (γ • z) + b₀ (γ • z)) =
        (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (4 : ℤ) * (-(a₀ z + b₀ z))
      rw [ha₀z, hb₀z]
      ring_nf
    · change -a₁ (γ • z) =
        (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (2 : ℤ) * (-a₁ z)
      rw [ha₁z]
      ring_nf
    · change -b₁ (γ • z) =
        (((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (2 : ℤ) * (-b₁ z)
      rw [hb₁z]
      ring_nf
    · simp [cyclicMatrix, cyclicRowTwo, cyclicRowIntWeight, tensorCoordinateIntWeight]
  · fin_cases j
    · change actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 (γ • z) =
        denom γ z ^ (6 : ℤ) * actualThirdCyclicRow a₁ a₀ b₁ b₀ 0 z
      exact hC₃₀
    · change actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 (γ • z) =
        denom γ z ^ (4 : ℤ) * actualThirdCyclicRow a₁ a₀ b₁ b₀ 1 z
      exact hC₃₁
    · change actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 (γ • z) =
        denom γ z ^ (4 : ℤ) * actualThirdCyclicRow a₁ a₀ b₁ b₀ 2 z
      exact hC₃₂
    · change actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 (γ • z) =
        denom γ z ^ (2 : ℤ) * actualThirdCyclicRow a₁ a₀ b₁ b₀ 3 z
      exact hC₃₃

/-- Two monic second-order Serre equations induce the displayed complete first-order system on
their tensor jet. -/
theorem serreTensorJetDerivative_eq_mulVec (k l : ℂ) (f g a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g)
    (hff : Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) =
      -a₁ * Derivative.serreDerivative k f - a₀ * f)
    (hgg : Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) =
      -b₁ * Derivative.serreDerivative l g - b₀ * g) :
    serreTensorJetDerivative k l f g =
      tensorSystemMatrix a₁ a₀ b₁ b₀ *ᵥ serreTensorJet k l f g := by
  have hDf := Derivative.serreDerivative_mdifferentiable k hf
  have hDg := Derivative.serreDerivative_mdifferentiable l hg
  have h₀ := Derivative.serreDerivative_mul k l hf hg
  have h₁ := Derivative.serreDerivative_mul (k + 2) l hDf hg
  have h₂ := Derivative.serreDerivative_mul k (l + 2) hf hDg
  have h₃ := Derivative.serreDerivative_mul (k + 2) (l + 2) hDf hDg
  have h₁' : Derivative.serreDerivative (k + l + 2) (Derivative.serreDerivative k f * g) =
      Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) * g +
        Derivative.serreDerivative k f * Derivative.serreDerivative l g := by
    convert h₁ using 1
    ring_nf
  have h₂' : Derivative.serreDerivative (k + l + 2) (f * Derivative.serreDerivative l g) =
      Derivative.serreDerivative k f * Derivative.serreDerivative l g +
        f * Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) := by
    convert h₂ using 1
    ring_nf
  have h₃' : Derivative.serreDerivative (k + l + 4)
      (Derivative.serreDerivative k f * Derivative.serreDerivative l g) =
      Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) *
          Derivative.serreDerivative l g +
        Derivative.serreDerivative k f *
          Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) := by
    convert h₃ using 1
    ring_nf
  rw [tensorSystemMatrix_mulVec]
  apply funext
  intro i
  fin_cases i
  · exact h₀
  · change Derivative.serreDerivative (k + l + 2) (Derivative.serreDerivative k f * g) =
      -a₀ * (f * g) - a₁ * (Derivative.serreDerivative k f * g) +
        Derivative.serreDerivative k f * Derivative.serreDerivative l g
    rw [h₁', hff]
    ring_nf
  · change Derivative.serreDerivative (k + l + 2) (f * Derivative.serreDerivative l g) =
      -b₀ * (f * g) - b₁ * (f * Derivative.serreDerivative l g) +
        Derivative.serreDerivative k f * Derivative.serreDerivative l g
    rw [h₂', hgg]
    ring_nf
  · change Derivative.serreDerivative (k + l + 4)
        (Derivative.serreDerivative k f * Derivative.serreDerivative l g) =
      -b₀ * (Derivative.serreDerivative k f * g) -
        a₀ * (f * Derivative.serreDerivative l g) -
        (a₁ + b₁) * (Derivative.serreDerivative k f * Derivative.serreDerivative l g)
    rw [h₃', hff, hgg]
    ring_nf

/-- The second iterated Serre derivative of a product. -/
@[expose] def productSerreDerivativeTwo (k l : ℂ) (f g : ℍ → ℂ) : ℍ → ℂ :=
  Derivative.serreDerivative (k + l + 2) (Derivative.serreDerivative (k + l) (f * g))

/-- The third iterated Serre derivative of a product. -/
@[expose] def productSerreDerivativeThree (k l : ℂ) (f g : ℍ → ℂ) : ℍ → ℂ :=
  Derivative.serreDerivative (k + l + 4) (productSerreDerivativeTwo k l f g)

/-- The fourth iterated Serre derivative of a product. -/
@[expose] def productSerreDerivativeFour (k l : ℂ) (f g : ℍ → ℂ) : ℍ → ℂ :=
  Derivative.serreDerivative (k + l + 6) (productSerreDerivativeThree k l f g)

/-- Coordinatewise Serre differentiation for tensor jets of base weight `K`. -/
@[expose] def tensorCoordinateDerivative (K : ℂ) (v : Fin 4 → ℍ → ℂ) : Fin 4 → ℍ → ℂ :=
  ![Derivative.serreDerivative K (v 0),
    Derivative.serreDerivative (K + 2) (v 1),
    Derivative.serreDerivative (K + 2) (v 2),
    Derivative.serreDerivative (K + 4) (v 3)]

/-- Differentiating a weighted row pairing advances the row by the graded recurrence. -/
theorem serreDerivative_dotProduct_eq_nextCyclicRow_dotProduct (K : ℂ)
    (M : Matrix (Fin 4) (Fin 4) (ℍ → ℂ)) (c v : Fin 4 → ℍ → ℂ)
    (hc : ∀ j, MDiff (c j)) (hv : ∀ j, MDiff (v j))
    (hsystem : tensorCoordinateDerivative K v = M *ᵥ v) :
    Derivative.serreDerivative (K + 6) (c ⬝ᵥ v) =
      nextCyclicRow thirdCyclicRowDerivative M c ⬝ᵥ v := by
  have hp₀ := Derivative.serreDerivative_mul 6 K (hc 0) (hv 0)
  have hp₁ := Derivative.serreDerivative_mul 4 (K + 2) (hc 1) (hv 1)
  have hp₂ := Derivative.serreDerivative_mul 4 (K + 2) (hc 2) (hv 2)
  have hp₃ := Derivative.serreDerivative_mul 2 (K + 4) (hc 3) (hv 3)
  have hp₀' : Derivative.serreDerivative (K + 6) (c 0 * v 0) =
      thirdCyclicRowDerivative 0 (c 0) * v 0 +
        c 0 * tensorCoordinateDerivative K v 0 := by
    convert hp₀ using 1
    · ring_nf
    · simp [thirdCyclicRowDerivative, thirdCyclicCoefficientWeight, tensorCoordinateDerivative]
  have hp₁' : Derivative.serreDerivative (K + 6) (c 1 * v 1) =
      thirdCyclicRowDerivative 1 (c 1) * v 1 +
        c 1 * tensorCoordinateDerivative K v 1 := by
    convert hp₁ using 1
    · ring_nf
    · simp [thirdCyclicRowDerivative, thirdCyclicCoefficientWeight, tensorCoordinateDerivative]
  have hp₂' : Derivative.serreDerivative (K + 6) (c 2 * v 2) =
      thirdCyclicRowDerivative 2 (c 2) * v 2 +
        c 2 * tensorCoordinateDerivative K v 2 := by
    convert hp₂ using 1
    · ring_nf
    · simp [thirdCyclicRowDerivative, thirdCyclicCoefficientWeight, tensorCoordinateDerivative]
  have hp₃' : Derivative.serreDerivative (K + 6) (c 3 * v 3) =
      thirdCyclicRowDerivative 3 (c 3) * v 3 +
        c 3 * tensorCoordinateDerivative K v 3 := by
    convert hp₃ using 1
    · ring_nf
    · simp [thirdCyclicRowDerivative, thirdCyclicCoefficientWeight, tensorCoordinateDerivative]
  have hcv₀ := (hc 0).mul (hv 0)
  have hcv₁ := (hc 1).mul (hv 1)
  have hcv₂ := (hc 2).mul (hv 2)
  have hcv₃ := (hc 3).mul (hv 3)
  have hdot : c ⬝ᵥ v = c 0 * v 0 + c 1 * v 1 + c 2 * v 2 + c 3 * v 3 := by
    ext z
    simp [dotProduct, Fin.sum_univ_four]
  rw [hdot,
    Derivative.serreDerivative_add (K + 6) ((hcv₀.add hcv₁).add hcv₂) hcv₃,
    Derivative.serreDerivative_add (K + 6) (hcv₀.add hcv₁) hcv₂,
    Derivative.serreDerivative_add (K + 6) hcv₀ hcv₁, hp₀', hp₁', hp₂', hp₃', hsystem]
  ext z
  simp [nextCyclicRow, thirdCyclicRowDerivative, dotProduct,
    Matrix.vecMul, Matrix.mulVec, Fin.sum_univ_four]
  ring_nf

/-- The zeroth cyclic row recovers the product coordinate. -/
theorem cyclicRowZero_dotProduct_serreTensorJet (k l : ℂ) (f g : ℍ → ℂ) :
    cyclicRowZero ⬝ᵥ serreTensorJet k l f g = f * g := by
  ext z
  simp [cyclicRowZero, serreTensorJet, dotProduct, Fin.sum_univ_four]

/-- The first cyclic row recovers the first Serre derivative of the product. -/
theorem cyclicRowOne_dotProduct_serreTensorJet (k l : ℂ) (f g : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g) :
    cyclicRowOne ⬝ᵥ serreTensorJet k l f g =
      Derivative.serreDerivative (k + l) (f * g) := by
  symm
  simpa [cyclicRowOne, serreTensorJet, dotProduct, Fin.sum_univ_four] using
    Derivative.serreDerivative_mul k l hf hg

/-- The explicit second cyclic row recovers the second iterated Serre derivative of every
product solution of the two supplied monic equations. -/
theorem cyclicRowTwo_dotProduct_serreTensorJet (k l : ℂ) (f g a₁ a₀ b₁ b₀ : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g)
    (hff : Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) =
      -a₁ * Derivative.serreDerivative k f - a₀ * f)
    (hgg : Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) =
      -b₁ * Derivative.serreDerivative l g - b₀ * g) :
    cyclicRowTwo a₁ a₀ b₁ b₀ ⬝ᵥ serreTensorJet k l f g =
      productSerreDerivativeTwo k l f g := by
  have hDf := Derivative.serreDerivative_mdifferentiable k hf
  have hDg := Derivative.serreDerivative_mdifferentiable l hg
  have h₀ := Derivative.serreDerivative_mul k l hf hg
  have h₁ := Derivative.serreDerivative_mul (k + 2) l hDf hg
  have h₂ := Derivative.serreDerivative_mul k (l + 2) hf hDg
  have h₁' : Derivative.serreDerivative (k + l + 2) (Derivative.serreDerivative k f * g) =
      Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) * g +
        Derivative.serreDerivative k f * Derivative.serreDerivative l g := by
    convert h₁ using 1
    ring_nf
  have h₂' : Derivative.serreDerivative (k + l + 2) (f * Derivative.serreDerivative l g) =
      Derivative.serreDerivative k f * Derivative.serreDerivative l g +
        f * Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) := by
    convert h₂ using 1
    ring_nf
  rw [productSerreDerivativeTwo, h₀,
    Derivative.serreDerivative_add (k + l + 2) (hDf.mul hg) (hf.mul hDg), h₁', h₂', hff,
    hgg]
  ext z
  simp [cyclicRowTwo, serreTensorJet, dotProduct, Fin.sum_univ_four]
  ring_nf

/-- The explicit third cyclic row recovers the third iterated Serre derivative.  The four new
arguments are exactly the weight-correct derivatives of the original equation coefficients. -/
theorem cyclicRowThree_dotProduct_serreTensorJet (k l : ℂ)
    (f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀)
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) =
      -a₁ * Derivative.serreDerivative k f - a₀ * f)
    (hgg : Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) =
      -b₁ * Derivative.serreDerivative l g - b₀ * g)
    (hda₁ : Derivative.serreDerivative 2 a₁ = da₁)
    (hda₀ : Derivative.serreDerivative 4 a₀ = da₀)
    (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁)
    (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀) :
    cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ⬝ᵥ serreTensorJet k l f g =
      productSerreDerivativeThree k l f g := by
  have hDf := Derivative.serreDerivative_mdifferentiable k hf
  have hDg := Derivative.serreDerivative_mdifferentiable l hg
  have hx₀ := hf.mul hg
  have hx₁ := hDf.mul hg
  have hx₂ := hf.mul hDg
  have hx₃ := hDf.mul hDg
  have ht₀ := (ha₀.add hb₀).mul hx₀
  have ht₁ := ha₁.mul hx₁
  have ht₂ := hb₁.mul hx₂
  have h₀ := Derivative.serreDerivative_mul k l hf hg
  have h₁ := Derivative.serreDerivative_mul (k + 2) l hDf hg
  have h₂ := Derivative.serreDerivative_mul k (l + 2) hf hDg
  have h₃ := Derivative.serreDerivative_mul (k + 2) (l + 2) hDf hDg
  have h₁' : Derivative.serreDerivative (k + l + 2) (Derivative.serreDerivative k f * g) =
      Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) * g +
        Derivative.serreDerivative k f * Derivative.serreDerivative l g := by
    convert h₁ using 1
    ring_nf
  have h₂' : Derivative.serreDerivative (k + l + 2) (f * Derivative.serreDerivative l g) =
      Derivative.serreDerivative k f * Derivative.serreDerivative l g +
        f * Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) := by
    convert h₂ using 1
    ring_nf
  have h₃' : Derivative.serreDerivative (k + l + 4)
      (Derivative.serreDerivative k f * Derivative.serreDerivative l g) =
      Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) *
          Derivative.serreDerivative l g +
        Derivative.serreDerivative k f *
          Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) := by
    convert h₃ using 1
    ring_nf
  have hA : Derivative.serreDerivative 4 (a₀ + b₀) = da₀ + db₀ := by
    rw [Derivative.serreDerivative_add 4 ha₀ hb₀, hda₀, hdb₀]
  have hC₂ : productSerreDerivativeTwo k l f g =
      (((-((a₀ + b₀) * (f * g)) - a₁ * (Derivative.serreDerivative k f * g)) -
          b₁ * (f * Derivative.serreDerivative l g)) +
        Derivative.serreDerivative k f * Derivative.serreDerivative l g) +
      Derivative.serreDerivative k f * Derivative.serreDerivative l g := by
    rw [← cyclicRowTwo_dotProduct_serreTensorJet k l f g a₁ a₀ b₁ b₀ hf hg hff hgg]
    ext z
    simp [cyclicRowTwo, serreTensorJet, dotProduct, Fin.sum_univ_four]
    ring_nf
  have hneg : Derivative.serreDerivative (k + l + 4) (-((a₀ + b₀) * (f * g))) =
      -Derivative.serreDerivative (k + l + 4) ((a₀ + b₀) * (f * g)) := by
    simpa using Derivative.serreDerivative_smul (k + l + 4) (-1) ht₀
  have hmul₀ : Derivative.serreDerivative (k + l + 4) ((a₀ + b₀) * (f * g)) =
      Derivative.serreDerivative 4 (a₀ + b₀) * (f * g) +
        (a₀ + b₀) * Derivative.serreDerivative (k + l) (f * g) := by
    convert Derivative.serreDerivative_mul 4 (k + l) (ha₀.add hb₀) hx₀ using 1
    ring_nf
  have hmul₁ : Derivative.serreDerivative (k + l + 4)
      (a₁ * (Derivative.serreDerivative k f * g)) =
      Derivative.serreDerivative 2 a₁ * (Derivative.serreDerivative k f * g) +
        a₁ * Derivative.serreDerivative (k + l + 2)
          (Derivative.serreDerivative k f * g) := by
    convert Derivative.serreDerivative_mul 2 (k + l + 2) ha₁ hx₁ using 1
    ring_nf
  have hmul₂ : Derivative.serreDerivative (k + l + 4)
      (b₁ * (f * Derivative.serreDerivative l g)) =
      Derivative.serreDerivative 2 b₁ * (f * Derivative.serreDerivative l g) +
        b₁ * Derivative.serreDerivative (k + l + 2)
          (f * Derivative.serreDerivative l g) := by
    convert Derivative.serreDerivative_mul 2 (k + l + 2) hb₁ hx₂ using 1
    ring_nf
  rw [productSerreDerivativeThree, hC₂,
    Derivative.serreDerivative_add (k + l + 4) (((ht₀.neg.sub ht₁).sub ht₂).add hx₃) hx₃,
    Derivative.serreDerivative_add (k + l + 4) ((ht₀.neg.sub ht₁).sub ht₂) hx₃,
    Derivative.serreDerivative_sub (k + l + 4) (ht₀.neg.sub ht₁) ht₂,
    Derivative.serreDerivative_sub (k + l + 4) ht₀.neg ht₁, hneg, hmul₀, hmul₁, hmul₂,
    hA, hda₁, hdb₁, h₀, h₁',
    h₂', h₃', hff, hgg]
  ext z
  simp [cyclicRowThree, serreTensorJet, dotProduct, Fin.sum_univ_four]
  ring_nf

/-- The graded fourth cyclic row recovers the fourth iterated Serre derivative. -/
theorem cyclicRowFour_dotProduct_serreTensorJet (k l : ℂ)
    (f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀)
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hda₁m : MDiff da₁) (hda₀m : MDiff da₀) (hdb₁m : MDiff db₁) (hdb₀m : MDiff db₀)
    (hff : Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) =
      -a₁ * Derivative.serreDerivative k f - a₀ * f)
    (hgg : Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) =
      -b₁ * Derivative.serreDerivative l g - b₀ * g)
    (hda₁ : Derivative.serreDerivative 2 a₁ = da₁)
    (hda₀ : Derivative.serreDerivative 4 a₀ = da₀)
    (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁)
    (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀) :
    cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ⬝ᵥ
        serreTensorJet k l f g = productSerreDerivativeFour k l f g := by
  let c := cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
  let v := serreTensorJet k l f g
  have hc : ∀ j, MDiff (c j) := by
    intro j
    fin_cases j
    · exact (((hda₀m.neg.sub hdb₀m).add (ha₁.mul ha₀)).add (hb₁.mul hb₀))
    · exact (((ha₁.pow 2).sub ha₀).sub (mdifferentiable_const.mul hb₀)).sub hda₁m
    · exact (((hb₁.pow 2).sub (mdifferentiable_const.mul ha₀)).sub hb₀).sub hdb₁m
    · change MDiff (fun z ↦ -3 * (a₁ z + b₁ z))
      exact mdifferentiable_const.mul (ha₁.add hb₁)
  have hv : ∀ j, MDiff (v j) := by
    intro j
    have hDf := Derivative.serreDerivative_mdifferentiable k hf
    have hDg := Derivative.serreDerivative_mdifferentiable l hg
    fin_cases j
    · exact hf.mul hg
    · exact hDf.mul hg
    · exact hf.mul hDg
    · exact hDf.mul hDg
  have htensor : tensorCoordinateDerivative (k + l) v = serreTensorJetDerivative k l f g := by
    ext j
    fin_cases j <;> simp [tensorCoordinateDerivative, v, serreTensorJet, serreTensorJetDerivative]
  have hsystem : tensorCoordinateDerivative (k + l) v =
      tensorSystemMatrix a₁ a₀ b₁ b₀ *ᵥ v := by
    rw [htensor]
    exact serreTensorJetDerivative_eq_mulVec k l f g a₁ a₀ b₁ b₀ hf hg hff hgg
  have hrec := serreDerivative_dotProduct_eq_nextCyclicRow_dotProduct (k + l)
    (tensorSystemMatrix a₁ a₀ b₁ b₀) c v hc hv hsystem
  have hthree := cyclicRowThree_dotProduct_serreTensorJet k l f g a₁ a₀ b₁ b₀
    da₁ da₀ db₁ db₀ hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀
  calc
    cyclicRowFour thirdCyclicRowDerivative a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ⬝ᵥ
        serreTensorJet k l f g =
        Derivative.serreDerivative (k + l + 6) (c ⬝ᵥ v) := hrec.symm
    _ = Derivative.serreDerivative (k + l + 6) (productSerreDerivativeThree k l f g) := by
      rw [show c ⬝ᵥ v = productSerreDerivativeThree k l f g by exact hthree]
    _ = productSerreDerivativeFour k l f g := rfl

/-- The first four product derivatives, in the order represented by the cyclic matrix. -/
@[expose] def productSerreDerivativeVector (k l : ℂ) (f g : ℍ → ℂ) : Fin 4 → ℍ → ℂ :=
  ![f * g, Derivative.serreDerivative (k + l) (f * g),
    productSerreDerivativeTwo k l f g, productSerreDerivativeThree k l f g]

/-- The cyclic matrix converts the tensor jet into the first four product derivatives. -/
theorem cyclicMatrix_mulVec_serreTensorJet (k l : ℂ)
    (f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ : ℍ → ℂ)
    (hf : MDiff f) (hg : MDiff g) (ha₁ : MDiff a₁) (ha₀ : MDiff a₀)
    (hb₁ : MDiff b₁) (hb₀ : MDiff b₀)
    (hff : Derivative.serreDerivative (k + 2) (Derivative.serreDerivative k f) =
      -a₁ * Derivative.serreDerivative k f - a₀ * f)
    (hgg : Derivative.serreDerivative (l + 2) (Derivative.serreDerivative l g) =
      -b₁ * Derivative.serreDerivative l g - b₀ * g)
    (hda₁ : Derivative.serreDerivative 2 a₁ = da₁)
    (hda₀ : Derivative.serreDerivative 4 a₀ = da₀)
    (hdb₁ : Derivative.serreDerivative 2 b₁ = db₁)
    (hdb₀ : Derivative.serreDerivative 4 b₀ = db₀) :
    cyclicMatrix a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ *ᵥ serreTensorJet k l f g =
      productSerreDerivativeVector k l f g := by
  apply funext
  intro j
  fin_cases j
  · change cyclicRowZero ⬝ᵥ serreTensorJet k l f g = f * g
    exact cyclicRowZero_dotProduct_serreTensorJet k l f g
  · change cyclicRowOne ⬝ᵥ serreTensorJet k l f g =
      Derivative.serreDerivative (k + l) (f * g)
    exact cyclicRowOne_dotProduct_serreTensorJet k l f g hf hg
  · change cyclicRowTwo a₁ a₀ b₁ b₀ ⬝ᵥ serreTensorJet k l f g =
      productSerreDerivativeTwo k l f g
    exact cyclicRowTwo_dotProduct_serreTensorJet k l f g a₁ a₀ b₁ b₀ hf hg hff hgg
  · change cyclicRowThree a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀ ⬝ᵥ serreTensorJet k l f g =
      productSerreDerivativeThree k l f g
    exact cyclicRowThree_dotProduct_serreTensorJet k l f g a₁ a₀ b₁ b₀ da₁ da₀ db₁ db₀
      hf hg ha₁ ha₀ hb₁ hb₀ hff hgg hda₁ hda₀ hdb₁ hdb₀


end TauCeti.BinaryTensorCyclicity
