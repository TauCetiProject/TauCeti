/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gu Jin Cheng
-/
module
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.ContinuousMap.Compact
/-!
# Polynomial continuation representation
This file constructs the degree-`k` polynomial representation and its actual continuation
components. The `i`-th row of the matrix of `γ` is the coefficient vector of the homogeneous
substitution `Polynomial.homogSubst` of `X ^ i` along `γ`, namely of
`(aX + b)^i (cX + d)^(k-i)`, with the convention matching Mathlib's left action on the upper
half-plane. The representation is bundled through `MonoidHom.toHomUnits`.
-/
open scoped Manifold Matrix MatrixGroups Topology
noncomputable section
public section
namespace ModularForm.PositiveWeightPolynomialContinuation
open Complex Polynomial UpperHalfPlane
/-- The degree-`k` polynomial continuation matrix in the ordered basis `1, X, ..., X^k`: its
`i`-th row is the coefficient vector of the homogeneous substitution of `X ^ i` along `γ`. -/
@[expose] def continuationMatrix (k : ℕ) (γ : SL(2, ℤ)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  fun i j ↦ ((X ^ (i : ℕ)).homogSubst k
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ : Matrix (Fin 2) (Fin 2) ℂ)).coeff j
/-- The homogeneous substitution of a monomial of degree at most `k` along `M`. -/
private theorem homogSubst_X_pow {k i : ℕ} (hi : i ≤ k) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (X ^ i : ℂ[X]).homogSubst k M =
      (C (M 0 0) * X + C (M 0 1)) ^ i * (C (M 1 0) * X + C (M 1 1)) ^ (k - i) := by
  rw [homogSubst_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [coeff_X_pow, hji]
  · intro hi'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'
/-- The entries of the continuation matrix have the coefficient formula from the roadmap. -/
theorem continuationMatrix_apply (k : ℕ) (γ : SL(2, ℤ)) (i j : Fin (k + 1)) :
    continuationMatrix k γ i j = ((C (γ 0 0 : ℂ) * X + C (γ 0 1 : ℂ)) ^ (i : ℕ) *
        (C (γ 1 0 : ℂ) * X + C (γ 1 1 : ℂ)) ^ (k - (i : ℕ))).coeff j := by
  simp [continuationMatrix, homogSubst_X_pow (Fin.is_le i)]
/-- The actual component `τ^i h(τ)` attached to a function on the upper half-plane. -/
@[expose] def continuationFunction (h : ℍ → ℂ) (i : ℕ) : ℍ → ℂ := fun τ ↦ (τ : ℂ) ^ i * h τ
/-- The polynomial power vector transforms by the coefficient matrix after multiplication by
the weight-`k` denominator. -/
theorem powerVector_transform (k : ℕ) (γ : SL(2, ℤ)) (i : Fin (k + 1)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) ^ (i : ℕ) * UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k =
      ∑ j : Fin (k + 1), continuationMatrix k γ i j * (τ : ℂ) ^ (j : ℕ) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) γ
  have hD := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  simp only [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL,
    Matrix.SpecialLinearGroup.toGL] at hD ⊢
  have hxy : algebraMap ℂ ℂ (M 0 0) * (τ : ℂ) + algebraMap ℂ ℂ (M 0 1) =
      (algebraMap ℂ ℂ (M 1 0) * τ + algebraMap ℂ ℂ (M 1 1)) * ((γ • τ : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [M, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      eq_intCast, algebraMap_int_eq, ofReal_intCast] at hD ⊢
    rw [mul_div_cancel₀ _ (by simpa using hD)]
  have hev := aeval_homogSubst_of_eq_mul ((natDegree_X_pow_le (R := ℂ) _).trans (Fin.is_le i))
    M hxy (n := k)
  rw [aeval_def, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (natDegree_homogSubst_le _ _ _)),
    ← Fin.sum_univ_eq_sum_range] at hev
  simpa [M, continuationMatrix, mul_comm] using hev.symm
/-- The monomial power vector evaluated at a point of the upper half-plane. -/
def powerVector (k : ℕ) (τ : ℍ) : Fin (k + 1) → ℂ := fun i ↦ (τ : ℂ) ^ (i : ℕ)
/-- Matrix form of the transformation law for the monomial power vector. -/
theorem continuationMatrix_mulVec_powerVector (k : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    continuationMatrix k γ *ᵥ powerVector k τ =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k •
        powerVector k (γ • τ) := by
  funext i
  change (∑ j, continuationMatrix k γ i j * (τ : ℂ) ^ (j : ℕ)) = _
  calc
    _ = ((γ • τ : ℍ) : ℂ) ^ (i : ℕ) *
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ ^ k :=
      (powerVector_transform k γ i τ).symm
    _ = _ := mul_comm _ _
/-- The coefficient matrices form a genuine multiplicative representation. -/
theorem continuationMatrix_mul (k : ℕ) (γ δ : SL(2, ℤ)) :
    continuationMatrix k (γ * δ) = continuationMatrix k γ * continuationMatrix k δ := by
  ext i j
  rw [continuationMatrix, map_mul, Matrix.SpecialLinearGroup.coe_mul,
    homogSubst_mul_matrix, homogSubst_eq_sum, finsetSum_coeff, Matrix.mul_apply,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [coeff_C_mul, ← homogSubst_X_pow (Fin.is_le l)]
  rfl
/-- The coefficient matrix of the identity is the identity matrix. -/
@[simp]
theorem continuationMatrix_one (k : ℕ) :
    continuationMatrix k 1 = 1 := by
  ext i j
  rw [continuationMatrix, map_one, Matrix.SpecialLinearGroup.coe_one,
    homogSubst_one _ ((natDegree_X_pow_le _).trans (Fin.is_le i)), coeff_X_pow, Matrix.one_apply]
  simp [Fin.ext_iff, eq_comm]
/-- The degree-`k` polynomial continuation as a matrix-valued monoid homomorphism. -/
@[expose] def continuationMonoidHom (k : ℕ) :
    SL(2, ℤ) →* Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ where
  toFun := continuationMatrix k
  map_one' := continuationMatrix_one k
  map_mul' := continuationMatrix_mul k
/-- The underlying function of the bundled continuation is the coefficient matrix. -/
@[simp]
theorem continuationMonoidHom_apply (k : ℕ) (γ : SL(2, ℤ)) :
    continuationMonoidHom k γ = continuationMatrix k γ := rfl
/-- The degree-`k` polynomial continuation is a group representation. -/
@[expose] def continuationRepresentation (k : ℕ) : SL(2, ℤ) →* GL (Fin (k + 1)) ℂ :=
  (continuationMonoidHom k).toHomUnits
/-- The matrix underlying the continuation representation is the coefficient matrix. -/
@[simp]
theorem continuationRepresentation_apply (k : ℕ) (γ : SL(2, ℤ)) :
    (continuationRepresentation k γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      continuationMatrix k γ := rfl
/-- The inverse of the invertible continuation matrix is the continuation matrix of the
inverse. -/
@[simp]
theorem continuationRepresentation_inv_apply (k : ℕ) (γ : SL(2, ℤ)) :
    (((continuationRepresentation k γ)⁻¹ : GL (Fin (k + 1)) ℂ) :
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) = continuationMatrix k γ⁻¹ := by
  rw [← map_inv]
  rfl
end ModularForm.PositiveWeightPolynomialContinuation
