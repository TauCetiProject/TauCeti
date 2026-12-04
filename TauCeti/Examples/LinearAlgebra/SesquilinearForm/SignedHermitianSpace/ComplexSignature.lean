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

/-!
# Regression examples: signatures of Hermitian spaces over `ℂ/ℝ`

Checks of HermitianFormsAndLattices §§1.2–1.3 over `ℂ/ℝ`, for complex conjugation
`Complex.conjAe`. The quadratic form of a Hermitian space is
`TauCeti.SignedHermitianSpace.toQuadraticForm`, `x ↦ h(x, x)` on the underlying real space.

* (§1.3) `h = ⟨1, -1⟩` has quadratic form `⟨1, 1⟩ ⊗ ⟨1, -1⟩ ≅ ⟨1, 1, -1, -1⟩`, by Jacobson's
  tensor-product model `TauCeti.SignedHermitianSpace.toQuadraticForm_equivalent_tmul` with `d = -1`
  and `s = i`; its signature is `(2, 2)`, twice that of `h`.
* (§1.2) The hyperbolic plane `H` (Gram matrix `[[0, 1], [1, 0]]`) has the orthogonal basis
  `(1, 1)`, `(1, -1)` with values `2` and `-2`, so its Hermitian signature is `(1, 1)`, and its
  quadratic form `⟨1, 1⟩ ⊗ ⟨2, -2⟩` has signature `(2, 2)`.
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

/-- Complex conjugation is not the identity. -/
theorem conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h ↦ by
  have := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ ↦ σ Complex.I) h
  simp only [AlgEquiv.one_apply, Complex.conjAe_coe, Complex.conj_I] at this
  exact Complex.I_ne_zero (by linear_combination (-1 / 2 : ℂ) * this)

/-- A tensor product of two weighted sums of squares in two variables is the weighted sum of
squares on `Fin 2 × Fin 2` with weights `u i * w j`. -/
theorem tmul_equivalent {u w : Fin 2 → ℝ} :
    (QuadraticForm.tmul (weightedSumSquares ℝ u) (weightedSumSquares ℝ w)).Equivalent
      (weightedSumSquares ℝ fun p : Fin 2 × Fin 2 ↦ u p.1 * w p.2) := by
  have h := QuadraticForm.basisRepr_tmul_tensorProduct
    (v := Pi.basisFun ℝ (Fin 2)) (w := Pi.basisFun ℝ (Fin 2))
    (isOrthoᵢ_associated_weightedSumSquares u) (isOrthoᵢ_associated_weightedSumSquares w)
  simp only [Pi.basisFun_apply, weightedSumSquares_apply_single, smul_eq_mul, mul_one] at h
  exact ⟨h ▸ (QuadraticForm.tmul (weightedSumSquares ℝ u)
    (weightedSumSquares ℝ w)).isometryEquivBasisRepr _⟩

/-- For `c > 0` the weights of `⟨1, 1⟩ ⊗ ⟨c, -c⟩` give signature `(2, 2)`. -/
theorem sig_eq_two_of_equivalent {M : Type*} [AddCommGroup M] [Module ℝ M]
    {Q : QuadraticForm ℝ M} {c : ℝ} (hc : 0 < c)
    (h : Q.Equivalent (weightedSumSquares ℝ fun p : Fin 2 × Fin 2 ↦
      (![1, 1] : Fin 2 → ℝ) p.1 * ![c, -c] p.2)) :
    sigPos Q = 2 ∧ sigNeg Q = 2 := by
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares h,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h]
  constructor
  · rw [show {p : Fin 2 × Fin 2 | 0 < (![1, 1] : Fin 2 → ℝ) p.1 * ![c, -c] p.2} =
      {(0, 0), (1, 0)} by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [hc, hc.le]]
    exact Set.ncard_pair (by decide)
  · rw [show {p : Fin 2 × Fin 2 | (![1, 1] : Fin 2 → ℝ) p.1 * ![c, -c] p.2 < 0} =
      {(0, 1), (1, 1)} by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [hc, hc.le]]
    exact Set.ncard_pair (by decide)

/-- `⟨1, -1⟩` has quadratic form `⟨1, 1⟩ ⊗ ⟨1, -1⟩`. -/
theorem plusMinus_toQuadraticForm_equivalent :
    (plusMinus.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)).Equivalent
      (weightedSumSquares ℝ fun p : Fin 2 × Fin 2 ↦
        (![1, 1] : Fin 2 → ℝ) p.1 * (![1, -1] : Fin 2 → ℝ) p.2) := by
  have h := plusMinus.toQuadraticForm_equivalent_tmul conjAe_ne_one (d := -1)
    (by simp) (s := Complex.I) (by simp)
    (Pi.basisFun ℂ (Fin 2))
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [Function.onFun] at hij ⊢)
    ![1, -1] (fun i ↦ by fin_cases i <;> simp)
  simp at h
  exact h.trans tmul_equivalent

-- `⟨1, -1⟩` over `ℂ/ℝ` has quadratic form `⟨1, 1, -1, -1⟩`, of signature `(2, 2)`.
example : sigPos (plusMinus.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)) = 2 ∧
    sigNeg (plusMinus.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)) = 2 :=
  sig_eq_two_of_equivalent one_pos (by simpa using plusMinus_toQuadraticForm_equivalent)

/-! ### The hyperbolic plane -/

/-- The hyperbolic plane `H` over `ℂ/ℝ`, with Gram matrix `[[0, 1], [1, 0]]`. -/
noncomputable abbrev plane :
    SignedHermitianSpace ℂ ((Fin 1 → ℂ) × (Fin 1 → ℂ)) (Complex.conjAe : ℂ →+* ℂ) 1 :=
  hyperbolic ℂ _ 1 (Fin 1)

/-- The vectors `(1, 1)` and `(1, -1)` of `H`. -/
noncomputable abbrev planeVec : Fin 2 → (Fin 1 → ℂ) × (Fin 1 → ℂ) := ![(1, 1), (1, -1)]

/-- The vectors `(1, 1)` and `(1, -1)` are linearly independent. -/
theorem linearIndependent_planeVec : LinearIndependent ℂ planeVec := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrFun (congrArg Prod.fst hst) 0
  have h2 := congrFun (congrArg Prod.snd hst) 0
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, Pi.one_apply, Pi.neg_apply, smul_eq_mul, mul_one, mul_neg, Prod.fst_zero,
    Prod.snd_zero, Pi.zero_apply] at h1 h2
  exact ⟨by linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2,
    by linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2⟩

/-- The basis `(1, 1)`, `(1, -1)` of `H`. -/
noncomputable def planeBasis : Module.Basis (Fin 2) ℂ ((Fin 1 → ℂ) × (Fin 1 → ℂ)) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_planeVec (by simp)

/-- The basis vectors are `(1, 1)` and `(1, -1)`. -/
theorem planeBasis_apply (i : Fin 2) : planeBasis i = planeVec i := by
  simp [planeBasis]

/-- In `H`, the vectors `(1, 1)` and `(1, -1)` are orthogonal, with values `2` and `-2`: the
Hermitian signature of `H` is `(1, 1)`. -/
theorem plane_form_planeVec :
    plane.form (planeVec 0) (planeVec 0) = 2 ∧ plane.form (planeVec 1) (planeVec 1) = -2 ∧
      plane.form (planeVec 0) (planeVec 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- `H` has quadratic form `⟨1, 1⟩ ⊗ ⟨2, -2⟩`. -/
theorem plane_toQuadraticForm_equivalent :
    (plane.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)).Equivalent
      (weightedSumSquares ℝ fun p : Fin 2 × Fin 2 ↦
        (![1, 1] : Fin 2 → ℝ) p.1 * ![2, -2] p.2) := by
  have h := plane.toQuadraticForm_equivalent_tmul conjAe_ne_one (d := -1)
    (by simp) (s := Complex.I) (by simp) planeBasis
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [Function.onFun, planeBasis_apply] at hij ⊢)
    ![2, -2] (fun i ↦ by fin_cases i <;> simp [planeBasis_apply] <;> norm_num)
  simp at h
  exact h.trans tmul_equivalent

-- The quadratic form of the hyperbolic plane over `ℂ/ℝ` has signature `(2, 2)`, twice the
-- Hermitian signature `(1, 1)`.
example : sigPos (plane.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)) = 2 ∧
    sigNeg (plane.toQuadraticForm (F := ℝ) (σ := Complex.conjAe)) = 2 :=
  sig_eq_two_of_equivalent two_pos plane_toQuadraticForm_equivalent

end TauCeti.Examples.ComplexSignature

end
