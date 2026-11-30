/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Homogeneity of determinants and Kronecker powers

For matrices with entries homogeneous of a fixed degree, determinants and Kronecker powers
multiply that degree by the size of the matrix or the number of factors, respectively.
-/

public section

open MvPolynomial

namespace Matrix

/-- The determinant of a matrix with entries homogeneous of degree `k` is homogeneous of
degree `Fintype.card n * k`. -/
theorem isHomogeneous_det {σ R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {k : ℕ}
    (M : Matrix n n (MvPolynomial σ R)) (hM : ∀ i j, (M i j).IsHomogeneous k) :
    M.det.IsHomogeneous (Fintype.card n * k) := by
  rw [det_apply']
  apply IsHomogeneous.sum
  intro s _
  have hp := IsHomogeneous.prod Finset.univ (fun i ↦ M (s i) i) (fun _ ↦ k)
    (fun i _ ↦ hM (s i) i)
  simpa using hp.C_mul ((Equiv.Perm.sign s : ℤ) : R)

/-- Every entry of a `κ`-indexed Kronecker power of a matrix of homogeneous polynomials of
degree `k` is homogeneous of degree `Fintype.card κ * k`. -/
theorem isHomogeneous_kroneckerPower {σ R m n κ : Type*} [CommSemiring R] [Fintype κ] {k : ℕ}
    (M : Matrix m n (MvPolynomial σ R)) (hM : ∀ i j, (M i j).IsHomogeneous k)
    (a : κ → m) (b : κ → n) :
    (M.kroneckerPower κ a b).IsHomogeneous (Fintype.card κ * k) := by
  rw [kroneckerPower_eq_kroneckerPi, TauCeti.kroneckerPi_apply]
  simpa using IsHomogeneous.prod Finset.univ (fun i ↦ M (a i) (b i)) (fun _ ↦ k)
    (fun i _ ↦ hM (a i) (b i))

end Matrix
