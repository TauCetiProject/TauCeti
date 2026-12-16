/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel

/-!
# Chiral symmetry of a staggered Dirac chain

Proves the algebraic staggered-mass identity `(H + m • S)² = H² + m² • 1` and chiral
conjugation `S * H * S = -H` for a matrix `H` anticommuting with an involution `S`.

## Main results

* `Matrix.add_smul_sq_of_anticommute`: `(H + m • S)² = H² + m² • 1` when `S² = 1` and
  `H * S + S * H = 0`.
* `Matrix.chiral_conj_eq_neg`: `S * H * S = -H`.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*}

/-! ## Staggered Dirac identity -/

/-- Squaring `H + m • S` eliminates the cross term when `S * S = 1` and `H * S + S * H = 0`:
`(H + m • S)² = H² + m² • 1`. -/
lemma add_smul_sq_of_anticommute [CommSemiring R] (H S : Matrix n n R) (m : R)
    (hS : S * S = 1) (hanti : H * S + S * H = 0) :
    (H + m • S) * (H + m • S) = H * H + (m ^ 2) • (1 : Matrix n n R) := by
  have h1 : (H + m • S) * (H + m • S) =
      H * H + m • (H * S + S * H) + (m * m) • (S * S) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    abel
  rw [h1, hanti, hS, smul_zero, add_zero, sq]

/-! ## Chiral conjugation -/

/-- Chiral conjugation: `S * H * S = -H` follows from `S² = 1` and `{H, S} = 0`. -/
lemma chiral_conj_eq_neg [Ring R] (H S : Matrix n n R)
    (hS : S * S = 1) (hanti : H * S + S * H = 0) :
    S * H * S = -H := by
  have hHS : H * S = -(S * H) := eq_neg_of_add_eq_zero_left hanti
  calc
    S * H * S = S * (H * S) := by rw [Matrix.mul_assoc]
    _ = S * (-(S * H)) := by rw [hHS]
    _ = -((S * S) * H) := by simp [Matrix.mul_assoc]
    _ = -H := by rw [hS, Matrix.one_mul]

end Matrix
