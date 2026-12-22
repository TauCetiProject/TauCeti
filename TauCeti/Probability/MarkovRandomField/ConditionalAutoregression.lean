/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Positive definiteness of conditional autoregressions

A Gaussian conditional autoregression on a finite set of sites `S` has full conditionals with
regression coefficients `C i j` (zero diagonal) and conditional variances `κ i > 0`. It defines a
joint law exactly when `C i j κ j = C j i κ i` for all sites and the precision matrix
`Q = M⁻¹ (I - C)`, with `M = diag(κ)`, is positive definite. This file gives an eigenvalue
criterion for the second condition: under the symmetry condition, `Q` is positive definite if and
only if every real eigenvalue of `I - C` is positive, since `I - C = M Q` is similar to the
symmetric matrix `M^{1/2} Q M^{1/2}`, which is congruent to `Q`.

For `C = φ N` with `N` the adjacency matrix of a simple graph and `φ ≠ 0`, the symmetry condition
forces `κ` to be constant on each connected component
(`SimpleGraph.eq_of_reachable_of_adjMatrix`), and **Gershgorin's sufficient condition**
(`SimpleGraph.posDef_of_abs_mul_degree_lt_one`) gives positive definiteness when `κ > 0` is equal
at adjacent sites and `|φ| deg(i) < 1` at every site, since every eigenvalue of `I - φ N` lies in
a Gershgorin disc of centre `1` and radius `|φ| deg(i) < 1`. Both are general facts about
adjacency matrices and live with them.

## Main results

* `TauCeti.posDef_iff_forall_hasEigenvalue_pos`: the eigenvalue criterion.

## References

* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, CRC Press, 2019,
  Example 3.2, p. 50.
* H. Rue and L. Held, *Gaussian Markov Random Fields: Theory and Applications*, Chapman &
  Hall/CRC, 2005, Theorem 2.6, pp. 28–29.
-/

public section

open Matrix

variable {S : Type*}

namespace TauCeti

variable [Fintype S] [DecidableEq S]

/-- **Eigenvalue criterion for conditional autoregressions.** Let `κ > 0` and let `C` satisfy the
symmetry condition `C i j κ j = C j i κ i`. Then `diag(κ)⁻¹ (I - C)` is positive definite if and
only if every real eigenvalue of `I - C` is positive. No condition on the diagonal of `C` is
needed. -/
theorem posDef_iff_forall_hasEigenvalue_pos {C : Matrix S S ℝ} {κ : S → ℝ}
    (hκ : ∀ i, 0 < κ i) (hsymm : ∀ i j, C i j * κ j = C j i * κ i) :
    ((diagonal κ)⁻¹ * (1 - C)).PosDef ↔
      ∀ r : ℝ, Module.End.HasEigenvalue (toLin' (1 - C)) r → 0 < r := by
  have hH : ((diagonal κ)⁻¹ * (1 - C)).IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    rw [inv_diagonal_of_ne_zero fun i ↦ (hκ i).ne', diagonal_mul, diagonal_mul, star_trivial]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · rw [Matrix.sub_apply, Matrix.sub_apply, one_apply_ne hij, one_apply_ne hij.symm,
        Pi.inv_apply, Pi.inv_apply]
      field_simp [(hκ i).ne', (hκ j).ne']
      linarith [hsymm i j]
  simp only [Module.End.hasEigenvalue_iff_mem_spectrum, toLin'_apply', spectrum_mulVecLin]
  exact posDef_diagonal_inv_mul_iff_forall_mem_spectrum_pos hκ hH

end TauCeti

