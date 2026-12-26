/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Genericity.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration

/-!
# Rank-two genericity via trace and determinant

The product of the two differences of eigenvalues `α - q β` and `β - q α` is
`(q + 1)² det A - q (trace A)²`. This yields a test for genericity over the original
coefficient field, using `Matrix.IsEigenvalueEnumeration` over an algebraic closure.
-/

public section

namespace Matrix

/-- A two-by-two matrix is generic at `q` exactly when the trace and determinant do not satisfy
the equation for two characteristic roots proportional by the factor `q`. -/
theorem isGenericAt_iff_mul_trace_sq_ne {k : Type*} [Field k]
    (A : Matrix (Fin 2) (Fin 2) k) (q : k) :
    A.IsGenericAt q ↔ q * A.trace ^ 2 ≠ (q + 1) ^ 2 * A.det := by
  let f := algebraMap k (AlgebraicClosure k)
  obtain ⟨α, hα⟩ := (A.map f).exists_isEigenvalueEnumeration
  have htr := hα.sum_eq_trace
  have hdet := hα.prod_eq_det
  rw [Fin.sum_univ_two, ← AddMonoidHom.map_trace f] at htr
  rw [Fin.prod_univ_two, ← RingHom.mapMatrix_apply, ← f.map_det] at hdet
  rw [isGenericAt_iff_of_charpoly_map_eq_prod
    (isEigenvalueEnumeration_iff_charpoly_eq_prod.mp hα), ← f.injective.ne_iff]
  simp only [map_mul, map_pow, map_add, map_one, ← htr, ← hdet]
  rw [TauCeti.isGenericEigenvalues_iff]
  have hprod : (α 0 - f q * α 1) * (α 1 - f q * α 0) =
      (f q + 1) ^ 2 * (α 0 * α 1) - f q * (α 0 + α 1) ^ 2 := by ring
  rw [ne_comm, ← sub_ne_zero, ← hprod, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 1 0 (by decide)⟩
  · rintro ⟨h₀, h₁⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]

end Matrix
