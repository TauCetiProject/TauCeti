/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Eigenvalues of left multiplication

For a finite-dimensional algebra `A` over a field `K`, the eigenvalues of left
multiplication by `x` are exactly the spectrum of `x`
(`Algebra.hasEigenvalue_lmul_iff_mem_spectrum`).
-/

public section

namespace Algebra

/-- In a finite-dimensional algebra `A` over a field `K`, left multiplication by `x` has
eigenvalue `μ` exactly when `μ` belongs to the spectrum of `x` in `A`. -/
theorem hasEigenvalue_lmul_iff_mem_spectrum {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] {x : A} {μ : K} :
    (Algebra.lmul K A x).HasEigenvalue μ ↔ μ ∈ spectrum K x := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  simp only [spectrum.mem_iff, ← (Algebra.lmul K A).commutes, ← map_sub, Algebra.lmul_isUnit_iff]

end Algebra
