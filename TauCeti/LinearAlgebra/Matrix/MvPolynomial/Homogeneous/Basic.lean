/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Homogeneity of Kronecker powers

For a matrix with entries homogeneous of a fixed degree, the entries of a Kronecker power multiply
that degree by the number of factors. The corresponding statement for determinants is
`Matrix.isHomogeneous_det`, in `TauCeti.LinearAlgebra.Matrix.MvPolynomial.Basic`.
-/

public section

open MvPolynomial

namespace Matrix

/-- Every entry of a `κ`-indexed Kronecker power of a matrix of homogeneous polynomials of
degree `k` is homogeneous of degree `Fintype.card κ * k`. -/
theorem isHomogeneous_kroneckerPower {σ R m n κ : Type*} [CommSemiring R] [Fintype κ] {k : ℕ}
    (M : Matrix m n (MvPolynomial σ R)) (hM : ∀ i j, (M i j).IsHomogeneous k)
    (a : κ → m) (b : κ → n) :
    (M.kroneckerPower κ a b).IsHomogeneous (Fintype.card κ * k) := by
  rw [kroneckerPower_apply]
  simpa using IsHomogeneous.prod Finset.univ (fun i ↦ M (a i) (b i)) (fun _ ↦ k)
    (fun i _ ↦ hM (a i) (b i))

end Matrix
