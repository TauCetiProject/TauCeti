/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Bounding eigenvalues by a quadratic form

A positive definite quadratic form lets us bound the eigenvalues of an endomorphism over a
linearly ordered commutative ring without choosing a norm on the module.
-/

public section

/-- If a positive definite quadratic form satisfies `Q (f y) ≤ c ^ 2 * Q y` for every `y` and
`0 ≤ c`, then every eigenvalue of `f` has absolute value at most `c`. -/
theorem QuadraticMap.PosDef.abs_le_of_hasEigenvalue {K V : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}
    (hpos : Q.PosDef) {f : Module.End K V} {c : K} (hc : 0 ≤ c)
    (h : ∀ y, Q (f y) ≤ c ^ 2 * Q y) {μ : K} (hμ : f.HasEigenvalue μ) : |μ| ≤ c := by
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  have h' := h y
  rw [hy.apply_eq_smul, Q.map_smul] at h'
  refine abs_le_of_sq_le_sq (le_of_mul_le_mul_right ?_ (hpos y hy.2)) hc
  simpa [_root_.sq, mul_assoc] using h'
