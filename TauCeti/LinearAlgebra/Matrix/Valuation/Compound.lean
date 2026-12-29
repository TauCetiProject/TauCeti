/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Compound
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Valuation bounds for minors of a matrix product

The Cauchy–Binet formula bounds the valuations of the minors of a product by the product of
the respective bounds on the minors of its factors.
-/

public section

namespace Matrix

variable {R Γ ι κ ν : Type*} [CommRing R] [LinearOrderedCommMonoidWithZero Γ]
  [LinearOrder ι] [LinearOrder κ] [LinearOrder ν] [Fintype κ]

/-- Uniform upper bounds on the valuations of the size-`k` minors of two matrices give
their product as a bound for the size-`k` minors of the matrix product. -/
theorem valuation_compound_mul_le (A : Matrix ι κ R) (B : Matrix κ ν R) (v : Valuation R Γ)
    {k : ℕ} {a b : Γ}
    (hA : ∀ S T, v (A.compound k S T) ≤ a) (hB : ∀ T U, v (B.compound k T U) ≤ b)
    (S : Set.powersetCard ι k) (U : Set.powersetCard ν k) :
    v ((A * B).compound k S U) ≤ a * b := by
  rw [compound_mul, Matrix.mul_apply]
  exact v.map_sum_le fun T _ ↦ by
    rw [map_mul]
    exact mul_le_mul' (hA S T) (hB T U)

end Matrix
