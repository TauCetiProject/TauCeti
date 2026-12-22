/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Hyperbolic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Jacobson
import TauCeti.LinearAlgebra.QuadraticForm.TensorProduct
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Decomposition

/-!
# Regression examples: signatures of Hermitian spaces over `ℂ/ℝ`

Over `ℂ/ℝ`, for complex conjugation `Complex.conjAe`, the quadratic form
`TauCeti.SignedHermitianSpace.toQuadraticForm`, `x ↦ h(x, x)` on the underlying real space, of a
Hermitian space has twice its Hermitian signature.

* `h = ⟨1, -1⟩` has quadratic form `⟨1, 1⟩ ⊗ ⟨1, -1⟩ ≅ ⟨1, 1, -1, -1⟩`, by Jacobson's
  tensor-product model `TauCeti.SignedHermitianSpace.toQuadraticForm_equivalent_tmul` with `d = -1`
  and `s = i`; its signature is `(2, 2)`, twice that of `h`.
* In the hyperbolic plane `H` (Gram matrix `[[0, 1], [1, 0]]`) the vectors `(1, 1)`, `(1, -1)` are
  orthogonal with values `2` and `-2`. Since `H ≅ ⟨1, -1⟩`, its quadratic form also has signature
  `(2, 2)`.
-/

public section

open TauCeti SignedHermitianSpace QuadraticMap

namespace TauCeti.Examples.ComplexSignature

/-- Complex conjugation, as a ring endomorphism, is its own inverse. -/
local instance instRingHomInvPairConjAe :
    RingHomInvPair (Complex.conjAe : ℂ →+* ℂ) (Complex.conjAe : ℂ →+* ℂ) :=
  ⟨by ext; simp, by ext; simp⟩

/-- The diagonal Hermitian plane `⟨1, -1⟩` over `ℂ/ℝ`. -/
noncomputable abbrev plusMinus : SignedHermitianSpace ℂ (Fin 2 → ℂ) (Complex.conjAe : ℂ →+* ℂ) 1 :=
  diagonal _ 1 ![1, -1] (fun i ↦ by fin_cases i <;> simp)
    (fun i ↦ by fin_cases i <;> simp)

/-- A real quadratic form equivalent to `⟨1, 1⟩ ⊗ ⟨1, -1⟩` has signature `(2, 2)`. -/
theorem sigPos_eq_two_and_sigNeg_eq_two_of_equivalent_weightedSumSquares {M : Type*}
    [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}
    (h : Q.Equivalent (weightedSumSquares ℝ fun p : Fin 2 × Fin 2 ↦
      (![1, 1] : Fin 2 → ℝ) p.1 * ![1, -1] p.2)) :
    sigPos Q = 2 ∧ sigNeg Q = 2 := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares h,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h]
  constructor
  · rw [show {p : Fin 2 × Fin 2 | 0 < (![1, 1] : Fin 2 → ℝ) p.1 * ![1, -1] p.2} =
      {(0, 0), (1, 0)} by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp]
    exact Set.ncard_pair (by decide)
  · rw [show {p : Fin 2 × Fin 2 | (![1, 1] : Fin 2 → ℝ) p.1 * ![1, -1] p.2 < 0} =
      {(0, 1), (1, 1)} by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp]
    exact Set.ncard_pair (by decide)

/-- `⟨1, -1⟩` has quadratic form `⟨1, 1⟩ ⊗ ⟨1, -1⟩`. -/
theorem plusMinus_toQuadraticForm_equivalent :
    (plusMinus.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)).Equivalent
      (weightedSumSquares ℝ fun p : Fin 2 × Fin 2 ↦
        (![1, 1] : Fin 2 → ℝ) p.1 * (![1, -1] : Fin 2 → ℝ) p.2) := by
  have h := plusMinus.toQuadraticForm_equivalent_tmul TauCeti.conjAe_ne_one (d := -1)
    (by simp) (s := Complex.I) (by simp)
    (Pi.basisFun ℂ (Fin 2))
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [Function.onFun] at hij ⊢)
    ![1, -1] (fun i ↦ by fin_cases i <;> simp)
  have h' : (plusMinus.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)).Equivalent
      (QuadraticForm.tmul (weightedSumSquares ℝ (![1, 1] : Fin 2 → ℝ))
        (weightedSumSquares ℝ (![1, -1] : Fin 2 → ℝ))) := by
    simpa using h
  exact h'.trans (QuadraticForm.tmul_weightedSumSquares_equivalent _ _)

-- `⟨1, -1⟩` over `ℂ/ℝ` has quadratic form `⟨1, 1, -1, -1⟩`, of signature `(2, 2)`.
example : sigPos (plusMinus.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)) = 2 ∧
    sigNeg (plusMinus.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)) = 2 :=
  sigPos_eq_two_and_sigNeg_eq_two_of_equivalent_weightedSumSquares
    plusMinus_toQuadraticForm_equivalent

/-! ### The hyperbolic plane -/

/-- The hyperbolic plane `H` over `ℂ/ℝ`, with Gram matrix `[[0, 1], [1, 0]]`. -/
noncomputable abbrev plane :
    SignedHermitianSpace ℂ ((Fin 1 → ℂ) × (Fin 1 → ℂ)) (Complex.conjAe : ℂ →+* ℂ) 1 :=
  hyperbolic ℂ _ 1 (Fin 1)

/-- The vectors `(1, 1)` and `(1, -1)` of `H`. -/
noncomputable abbrev planeVec : Fin 2 → (Fin 1 → ℂ) × (Fin 1 → ℂ) := ![(1, 1), (1, -1)]

/-- In `H`, the vectors `(1, 1)` and `(1, -1)` are orthogonal, with values `2` and `-2`. -/
theorem plane_form_planeVec :
    plane.form (planeVec 0) (planeVec 0) = 2 ∧ plane.form (planeVec 1) (planeVec 1) = -2 ∧
      plane.form (planeVec 0) (planeVec 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- `H ≅ ⟨1, -1⟩`, so `H` has quadratic form `⟨1, 1⟩ ⊗ ⟨1, -1⟩`. -/
theorem plane_toQuadraticForm_equivalent :
    (plane.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)).Equivalent
      (weightedSumSquares ℝ fun p : Fin 2 × Fin 2 ↦
        (![1, 1] : Fin 2 → ℝ) p.1 * (![1, -1] : Fin 2 → ℝ) p.2) :=
  (equivalent_hyperbolic_diagonal ⟨Complex.I, by norm_num [Complex.ext_iff]⟩ (a := 1) (by simp)
    one_ne_zero).toQuadraticForm.trans plusMinus_toQuadraticForm_equivalent

-- The quadratic form of the hyperbolic plane over `ℂ/ℝ` has signature `(2, 2)`, twice the
-- Hermitian signature `(1, 1)`.
example : sigPos (plane.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)) = 2 ∧
    sigNeg (plane.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)) = 2 :=
  sigPos_eq_two_and_sigNeg_eq_two_of_equivalent_weightedSumSquares
    plane_toQuadraticForm_equivalent

end TauCeti.Examples.ComplexSignature

end
