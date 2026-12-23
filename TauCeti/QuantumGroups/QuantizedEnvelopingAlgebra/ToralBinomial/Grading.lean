/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Grading
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.ToralBinomial
import TauCeti.Algebra.MonoidAlgebra.LaurentEval

/-!
# The degree of the toral binomials

In the root-lattice grading of `QuantizedEnvelopingAlgebra D q`, the toral binomials
`[K_y; c choose m]` and `[Kᵢ; 0 choose m]` have degree `0`, for every `q`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.toralBinomial_mem_gradedPiece`,
  `TauCeti.QuantizedEnvelopingAlgebra.simpleToralBinomial_mem_gradedPiece`: the degrees.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K]

theorem toralBinomial_mem_gradedPiece (q u : K) (y : Y) (c : ℤ) (m : ℕ) :
    toralBinomial D q u y c m ∈ gradedPiece D q 0 := by
  have h : (torusAlgHom D q).comp (groupAlgebraEval K y) =
      laurentEval (kUnitsHom D q (.ofAdd y)) := by
    rw [comp_laurentEval]
    congr 1
    exact Units.ext (by simp)
  rw [toralBinomial_def, ← h, AlgHom.comp_apply]
  exact AddMonoidAlgebra.torusAlgHom_mem_gradedPiece _

theorem simpleToralBinomial_mem_gradedPiece (q : K) (i : ι) (m : ℕ) :
    simpleToralBinomial D q i m ∈ gradedPiece D q 0 := by
  rw [simpleToralBinomial_def]
  exact toralBinomial_mem_gradedPiece _ _ _ _ _

end TauCeti.QuantizedEnvelopingAlgebra
