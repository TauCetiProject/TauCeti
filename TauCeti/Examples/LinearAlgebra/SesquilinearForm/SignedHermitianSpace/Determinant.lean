/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Determinant

/-!
# Regression examples: Gram determinants of hyperbolic spaces

Checks of HermitianFormsAndLattices §1.4 for hermitian spaces (`ε = 1`) over a commutative ring
`K` with involution `σ`, in the standard bases:

* the hyperbolic plane `H` has Gram determinant `det H = -1`;
* `det (H^r ⊥ ⟨a⟩) = (-1) ^ r * a`, by `TauCeti.SignedHermitianSpace.det_toMatrix₂_prod` and
  `TauCeti.SignedHermitianSpace.det_toMatrix₂_hyperbolic`.
-/

public section

open TauCeti SignedHermitianSpace Module

namespace TauCeti.Examples.HermitianDeterminant

variable {K : Type*} [CommRing K] {σ : K →+* K} [RingHomInvPair σ σ]

/-- The standard basis of `H^r = (Fin r → K) × (Fin r → K)`. -/
noncomputable abbrev hyperbolicBasis (K : Type*) [CommRing K] (r : ℕ) :
    Basis (Fin r ⊕ Fin r) K ((Fin r → K) × (Fin r → K)) :=
  (Pi.basisFun K (Fin r)).prod (Pi.basisFun K (Fin r))

-- The hyperbolic plane has Gram determinant `-1`.
example : (LinearMap.toMatrix₂ (hyperbolicBasis K 1) (hyperbolicBasis K 1)
    (hyperbolic K σ 1 (Fin 1)).form).det = -1 := by
  simp [det_toMatrix₂_hyperbolic]

/-- The Gram matrix of `⟨a₁, …, aₙ⟩` in the standard basis is `diag (a₁, …, aₙ)`. -/
theorem toMatrix₂_diagonal {ε : ℤˣ} {n : Type*} [Fintype n] [DecidableEq n] (a : n → K)
    (ha : ∀ i, σ (a i) = ε • a i) (ha₀ : ∀ i, a i ∈ nonZeroDivisors K) :
    LinearMap.toMatrix₂ (Pi.basisFun K n) (Pi.basisFun K n) (diagonal σ ε a ha ha₀).form =
      Matrix.diagonal a := by
  ext i j
  simp only [LinearMap.toMatrix₂_apply, Pi.basisFun_apply, diagonal_form_apply,
    Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    simp [Pi.single_apply]
  · simp [Pi.single_apply, Ne.symm h]

/-- **`det (H^r ⊥ ⟨a⟩) = (-1) ^ r * a`.** -/
theorem det_hyperbolic_prod_diagonal (r : ℕ) {a : K} (ha : σ a = a)
    (ha₀ : a ∈ nonZeroDivisors K) :
    (LinearMap.toMatrix₂ ((hyperbolicBasis K r).prod (Pi.basisFun K (Fin 1)))
      ((hyperbolicBasis K r).prod (Pi.basisFun K (Fin 1)))
      ((hyperbolic K σ 1 (Fin r)).prod
        (diagonal σ 1 ![a] (fun i ↦ by fin_cases i; simpa using ha)
          (fun i ↦ by fin_cases i; exact ha₀))).form).det = (-1) ^ r * a := by
  rw [det_toMatrix₂_prod, det_toMatrix₂_hyperbolic, toMatrix₂_diagonal]
  simp

end TauCeti.Examples.HermitianDeterminant

end
