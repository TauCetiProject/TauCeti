/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# The adjacency matrix of a box product

The adjacency matrix of the box (Cartesian) product `G □ H` is the Kronecker sum
`A(G) ⊗ I + I ⊗ A(H)`.

## Main results

* `SimpleGraph.adjMatrix_boxProd`: `A(G □ H) = A(G) ⊗ I + I ⊗ A(H)`.
* `SimpleGraph.adjMatrix_boxProd_mulVec`: pointwise product of solutions to the eigenvalue
  equations of `G` and `H` solves the eigenvalue equation of `G □ H` with eigenvalue `a + b`.

The commutativity of the two summands is `Matrix.commute_kronecker_one_one_kronecker`,
in `TauCeti.LinearAlgebra.Matrix.Kronecker.Basic`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §1.4.6, p. 10.
-/

public section

open Matrix
open scoped Kronecker

namespace SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The adjacency matrix of the box product `G □ H` is the Kronecker sum
`A(G) ⊗ I + I ⊗ A(H)`. -/
theorem adjMatrix_boxProd [DecidableRel (G □ H).Adj] (R : Type*) [NonAssocSemiring R] :
    (G □ H).adjMatrix R =
      G.adjMatrix R ⊗ₖ (1 : Matrix W W R) + (1 : Matrix V V R) ⊗ₖ H.adjMatrix R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [adjMatrix_apply, boxProd_adj]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]

omit [DecidableEq V] [DecidableEq W] in
/-- The pointwise product of solutions to `G.adjMatrix R *ᵥ u = a • u` and
`H.adjMatrix R *ᵥ w = b • w` satisfies the eigenvalue equation of `G □ H` with eigenvalue
`a + b`. -/
theorem adjMatrix_boxProd_mulVec [Fintype V] [Fintype W] [DecidableRel (G □ H).Adj]
    (R : Type*) [CommSemiring R] {u : V → R} {w : W → R} {a b : R}
    (hu : G.adjMatrix R *ᵥ u = a • u) (hw : H.adjMatrix R *ᵥ w = b • w) :
    (G □ H).adjMatrix R *ᵥ (fun x => u x.1 * w x.2) =
      (a + b) • (fun x : V × W => u x.1 * w x.2) := by
  classical
  rw [adjMatrix_boxProd R, add_mulVec, kronecker_mulVec_mul, kronecker_mulVec_mul,
    hu, hw, one_mulVec, one_mulVec, add_smul]
  ext ⟨i, j⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end SimpleGraph
