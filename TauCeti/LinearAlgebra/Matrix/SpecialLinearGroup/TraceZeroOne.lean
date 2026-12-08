/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Elements of `SL(2, R)` of trace `0` and `1`

Over any commutative ring `R`, an element `A` of `SL(2, R)` satisfies `A ^ 2 = (trace A) • A - 1`
by the Cayley–Hamilton theorem in size two. Hence `A ^ 2 = -1` when `trace A = 0`, and
`A ^ 3 = -1` when `trace A = 1`, as for `S = !![0, -1; 1, 0]` and `S * T = !![0, -1; 1, 1]` in
`SL(2, ℤ)`. These identities hold over every commutative ring, in particular over `ZMod N`, where
they verify relations among the images of the generators of `SL(2, ℤ)` by matrix computation.

## Main results

* `Matrix.SpecialLinearGroup.sq_eq_neg_one_of_trace_eq_zero`: trace `0` gives `A ^ 2 = -1`.
* `Matrix.SpecialLinearGroup.pow_three_eq_neg_one_of_trace_eq_one`: trace `1` gives `A ^ 3 = -1`.
-/

public section

open Matrix
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- An element of `SL(2, R)` of trace `0` squares to `-1`. -/
theorem sq_eq_neg_one_of_trace_eq_zero {A : SL(2, R)}
    (h : (A : Matrix (Fin 2) (Fin 2) R).trace = 0) : A ^ 2 = -1 := by
  refine Subtype.ext ?_
  rw [coe_pow, sq_eq_trace_smul_sub_det_smul_one_fin_two, h, A.det_coe, coe_neg, coe_one]
  simp

/-- An element of `SL(2, R)` of trace `1` has cube `-1`. -/
theorem pow_three_eq_neg_one_of_trace_eq_one {A : SL(2, R)}
    (h : (A : Matrix (Fin 2) (Fin 2) R).trace = 1) : A ^ 3 = -1 := by
  refine Subtype.ext ?_
  have hsq := sq_eq_trace_smul_sub_det_smul_one_fin_two (A : Matrix (Fin 2) (Fin 2) R)
  rw [h, A.det_coe, one_smul, one_smul] at hsq
  rw [coe_pow, pow_succ, hsq, sub_mul, ← sq, hsq, one_mul, coe_neg, coe_one, sub_sub_cancel_left]

end Matrix.SpecialLinearGroup
