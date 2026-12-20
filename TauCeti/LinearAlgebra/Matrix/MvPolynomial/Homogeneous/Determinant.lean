/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Determinants with row and column weights

Unlike the constant-degree setting of `Matrix.isHomogeneous_det`, the entries of a symbol
matrix for a system of mixed orders can have different degrees. When each degree is the sum
of a row weight and a column weight, every determinant term still has the same degree. We allow
any additive commutative monoid of degrees, in particular integer weights for differential
systems with entries forced to vanish in negative degrees.
-/

public section

namespace Matrix

open MvPolynomial

/-- If entry `(i, j)` has weighted degree `s i + t j`, the determinant is weighted homogeneous
of degree the sum of all row and column weights. -/
theorem isWeightedHomogeneous_det {σ R n M : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [AddCommMonoid M] (A : Matrix n n (MvPolynomial σ R)) {w : σ → M} (s t : n → M)
    (hA : ∀ i j, (A i j).IsWeightedHomogeneous w (s i + t j)) :
    A.det.IsWeightedHomogeneous w ((∑ i, s i) + ∑ j, t j) := by
  rw [det_apply']
  apply IsWeightedHomogeneous.sum
  intro p _
  have hp := IsWeightedHomogeneous.prod Finset.univ (fun j ↦ A (p j) j)
    (fun j ↦ s (p j) + t j) (fun j _ ↦ hA (p j) j)
  rw [Finset.sum_add_distrib, Equiv.sum_comp p s] at hp
  simpa using hp.C_mul ((Equiv.Perm.sign p : ℤ) : R)

end Matrix
