/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pair.Basic
import Mathlib.Tactic.NormNum

/-!
# Trace coordinates of explicit pairs of matrices

We compute the trace coordinates `(tr A, tr B, tr (A B))` of some pairs in `SL₂`.

* The identity pair has coordinates `(2, 2, 2)` over every ring
  (`TauCeti.TraceCoordinatesExample.evalSL2Pair_one_one`).
* The standard elementary generators `!![1, 1; 0, 1]` and `!![1, 0; 1, 1]` have coordinates
  `(2, 2, 3)` over `ℤ` and `(0, 0, 1)` modulo two
  (`TauCeti.TraceCoordinatesExample.evalSL2Pair_elementary_int` and
  `TauCeti.TraceCoordinatesExample.evalSL2Pair_elementary_zmod_two`).
* The pair `(!![1, 1; 0, 1], 1)` has the same coordinates as the identity pair, hence the same
  values on all polynomials in them, but it is not conjugate to the identity pair over a nontrivial
  ring (`TauCeti.TraceCoordinatesExample.evalSL2Pair_unipotent_one` and
  `TauCeti.TraceCoordinatesExample.conjAct_one_ne_unipotent`). So trace coordinates generate the
  invariant functions, but they do not classify pairs up to conjugation.
-/

public section

open Matrix
open Matrix.SpecialLinearGroup (toGLExtension)
open scoped MatrixGroups

namespace TauCeti.TraceCoordinatesExample

variable (R : Type*) [CommRing R]

/-- The elementary matrix `!![1, 1; 0, 1]`. -/
def upper : SL(2, R) := ⟨!![1, 1; 0, 1], by simp⟩

@[simp]
theorem coe_upper : (upper R : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 0, 1] := (rfl)

/-- The elementary matrix `!![1, 0; 1, 1]`. -/
def lower : SL(2, R) := ⟨!![1, 0; 1, 1], by simp⟩

@[simp]
theorem coe_lower : (lower R : Matrix (Fin 2) (Fin 2) R) = !![1, 0; 1, 1] := (rfl)

/-- The identity pair has trace coordinates `(2, 2, 2)`. -/
theorem evalSL2Pair_one_one : evalSL2Pair R 1 1 ∘ traceCoordinates R = ![(2 : R), 2, 2] := by
  simp [evalSL2Pair_comp_traceCoordinates]

/-- The trace coordinates of the pair of elementary matrices. -/
theorem evalSL2Pair_elementary :
    evalSL2Pair R (upper R) (lower R) ∘ traceCoordinates R = ![(2 : R), 2, 3] := by
  funext i
  fin_cases i <;> simp [trace_fin_two] <;> norm_num

/-- Over the integers, the pair of elementary matrices has trace coordinates `(2, 2, 3)`. -/
theorem evalSL2Pair_elementary_int :
    evalSL2Pair ℤ (upper ℤ) (lower ℤ) ∘ traceCoordinates ℤ = ![2, 2, 3] :=
  evalSL2Pair_elementary ℤ

/-- Modulo two, the pair of elementary matrices has trace coordinates `(0, 0, 1)`. -/
theorem evalSL2Pair_elementary_zmod_two :
    evalSL2Pair (ZMod 2) (upper (ZMod 2)) (lower (ZMod 2)) ∘ traceCoordinates (ZMod 2) =
      ![0, 0, 1] :=
  (evalSL2Pair_elementary (ZMod 2)).trans (by decide)

/-- A unipotent matrix paired with the identity has the trace coordinates of the identity pair. -/
theorem evalSL2Pair_unipotent_one :
    evalSL2Pair R (upper R) 1 ∘ traceCoordinates R = evalSL2Pair R 1 1 ∘ traceCoordinates R := by
  rw [evalSL2Pair_one_one]
  funext i
  fin_cases i <;> simp [trace_fin_two] <;> norm_num

/-- Over a nontrivial ring, no conjugate of the identity is the unipotent matrix `!![1, 1; 0, 1]`.
In particular, the pairs `(1, 1)` and `(!![1, 1; 0, 1], 1)` are not conjugate. -/
theorem conjAct_one_ne_unipotent [Nontrivial R] (P : GL (Fin 2) R) :
    (toGLExtension (Fin 2) R).conjAct P 1 ≠ upper R := by
  rw [map_one]
  intro h
  simpa using congrArg (fun A : SL(2, R) ↦ A 0 1) h

end TauCeti.TraceCoordinatesExample
