/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import Mathlib.Tactic.Ring

/-!
# Traces of powers after a rank-one perturbation

If `A u = c u`, adding `u vᵀ` changes the traces of powers exactly as replacing one
occurrence of `c` by `c + vᵀu`. The identity needs neither diagonalizability nor a
nonzero eigenvector, and holds over every commutative ring. It allows spectral comparisons
of regular graphs after adding or subtracting the all-ones matrix.
-/

public section

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A rank-one perturbation along an eigenvector replaces the contribution `c ^ p` to the
trace of a power by `(c + v ⬝ᵥ u) ^ p`. The formula also holds for `p = 0` and `u = 0`. -/
theorem trace_pow_add_vecMulVec_of_mulVec_eq_smul {A : Matrix ι ι R} {u : ι → R} {c : R}
    (hu : A *ᵥ u = c • u) (v : ι → R) (p : ℕ) :
    ((A + vecMulVec u v) ^ p).trace =
      (A ^ p).trace + (c + v ⬝ᵥ u) ^ p - c ^ p := by
  -- The difference of the powers has every column proportional to `u`. Track its row
  -- factor and its pairing with `u` together; the latter is its trace.
  have h (p : ℕ) : ∃ w : ι → R,
      (A + vecMulVec u v) ^ p = A ^ p + vecMulVec u w ∧
        w ⬝ᵥ u = (c + v ⬝ᵥ u) ^ p - c ^ p := by
    induction p with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ p ih =>
      obtain ⟨w, hw, hwu⟩ := ih
      refine ⟨(c + v ⬝ᵥ u) • w + v ᵥ* A ^ p, ?_, ?_⟩
      · simp only [pow_succ', hw, mul_add, add_mul, mul_vecMulVec, hu,
          vecMulVec_mulVec, vecMulVec_mul]
        ext i j
        simp only [Matrix.add_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, op_smul_eq_mul]
        ring
      · rw [add_dotProduct, smul_dotProduct, ← dotProduct_mulVec,
          pow_mulVec_eq_pow_smul hu, dotProduct_smul, hwu]
        simp only [smul_eq_mul, pow_succ]
        ring
  obtain ⟨w, hw, hwu⟩ := h p
  rw [hw, trace_add, trace_vecMulVec, dotProduct_comm u w, hwu]
  ring

end Matrix
