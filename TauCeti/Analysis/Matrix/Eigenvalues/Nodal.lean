/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The characteristic polynomial as the nodal polynomial of the eigenvalues

The characteristic polynomial of a self-adjoint matrix over `ℝ` or `ℂ` is `∏ᵢ (X - λᵢ)`, the
polynomial `Lagrange.nodal` of its ordered eigenvalues. Mathlib's and Tau Ceti's results on nodal
polynomials, their derivatives and nodal weights then apply to the spectrum.

## Main results

* `selfAdjoint.charpoly_eq_nodal_orderedEigenvalues`: this formula for the characteristic
  polynomial.
-/

public section

namespace selfAdjoint

/-- The characteristic polynomial of a self-adjoint matrix is the nodal polynomial of its ordered
eigenvalues. -/
theorem charpoly_eq_nodal_orderedEigenvalues {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    (A : Matrix (Fin n) (Fin n) 𝕜).charpoly =
      Lagrange.nodal Finset.univ fun i ↦ (orderedEigenvalues A i : 𝕜) := by
  rw [(isHermitian_coe A).charpoly_eq_prod_eigenvalues₀, Lagrange.nodal_eq]
  exact (Fintype.prod_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun i ↦ by simp).symm

end selfAdjoint
