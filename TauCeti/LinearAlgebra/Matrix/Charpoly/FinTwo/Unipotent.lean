/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Regular
public import Mathlib.Topology.DenseEmbedding
public import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
public import TauCeti.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Testing unipotent inertia on a generator

For a continuous two-dimensional representation of a monoid generated topologically by `τ`,
the unipotent characteristic polynomial condition can be tested on `τ`. If the upper-right
entry of `ρ τ` is regular, the test is just that `ρ τ - 1` squares to zero.

This applies to a protected lift after inertia factors through its procyclic tame quotient.
The upper-right entry is then a unit because it reduces to one. Over a nonreduced ring the
entry hypothesis matters: a diagonal matrix with entries `1 + ε` and `1` for a nonzero
square-zero `ε` passes the square-zero test but has trace `2 + ε`.
-/

public section

open Polynomial

namespace Matrix

variable {R : Type*} [CommRing R]

/-- A square-zero difference from the identity and a regular upper-right entry force
the unipotent characteristic polynomial for every natural power. -/
theorem charpoly_pow_of_sub_one_sq_eq_zero_fin_two {A : Matrix (Fin 2) (Fin 2) R}
    (hreg : IsRightRegular (A 0 1)) (hsq : (A - 1) ^ 2 = 0) (n : ℕ) :
    (A ^ n).charpoly = (X - 1) ^ 2 := by
  have h := sq_eq_trace_smul_sub_det_smul_one_fin_two (A - 1)
  rw [hsq, eq_comm, sub_eq_zero] at h
  have ht : (A - 1).trace = 0 := by
    apply hreg.mul_right_eq_zero_iff.mp
    simpa [one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
  have hd : (A - 1).det = 0 := by
    simpa [ht] using congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h.symm
  have htr : A.trace = 2 := by
    simpa [trace_sub, trace_one, sub_eq_zero] using ht
  have hdet : A.det = 1 := by
    have e := det_one_add_fin_two (A - 1)
    rw [add_comm 1 (A - 1), sub_add_cancel, ht, hd, add_zero, add_zero] at e
    exact e
  have heq : (A ^ n).charpoly = (1 : Matrix (Fin 2) (Fin 2) R).charpoly := by
    rw [charpoly_eq_charpoly_iff_fin_two]
    simp [trace_pow_eq_two_of_trace_eq_two hdet htr, det_pow, hdet, trace_one]
  simpa [charpoly_one] using heq

/-- For a continuous representation with a regular upper-right entry at a dense generator,
the unipotent characteristic polynomial condition is equivalent to a square-zero test there. -/
theorem forall_charpoly_eq_iff_sub_one_sq_eq_zero_of_denseRange_pow
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {G : Type*} [Monoid G] [TopologicalSpace G] {τ : G}
    (hτ : DenseRange (fun n : ℕ => τ ^ n)) (ρ : G →* Matrix (Fin 2) (Fin 2) R)
    (hρ : Continuous ρ) (hreg : IsRightRegular (ρ τ 0 1)) :
    (∀ g, (ρ g).charpoly = (X - 1) ^ 2) ↔ (ρ τ - 1) ^ 2 = 0 := by
  constructor
  · intro h
    simpa only [h τ, map_pow, map_sub, aeval_X, map_one] using (ρ τ).aeval_self_charpoly
  · intro hsq
    refine isClosed_property hτ ((isClosed_setOf_charpoly_eq _).preimage hρ) ?_
    intro n
    rw [map_pow]
    exact charpoly_pow_of_sub_one_sq_eq_zero_fin_two hreg hsq n

end Matrix
