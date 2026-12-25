/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Trace
import TauCeti.FieldTheory.Finite.UnitsSum

/-!
# Upper-triangular invertible matrices with a given trace over `𝔽₂` and `𝔽₃`

Two upper-triangular elements of `GL₂(𝔽₂)` have trace zero. Among the `216` upper-triangular
elements of `GL₃(𝔽₃)`, `54` have trace zero and `81` have trace one, so the trace is not
equidistributed on the upper-triangular group, the double coset `B P_w B` with `w = 1`.
-/

public section

namespace TauCeti.UpperTriangularTraceExamples

open Matrix

/-- Two upper-triangular elements of `GL₂(𝔽₂)` have trace zero. -/
theorem natCard_upperTriangularGroup_zmod_two_fin_two_trace_eq_zero :
    Nat.card {g : upperTriangularGroup (Fin 2) (ZMod 2) //
      ((g : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 0} = 2 := by
  have h := natCard_mul_natCard_units_sum_eq_zero (F := ZMod 2) (ι := Fin 2)
  rw [natCard_upperTriangularGroup_trace_eq]
  norm_num [Nat.card_zmod] at h ⊢
  lia

/-- Among the upper-triangular elements of `GL₃(𝔽₃)`, `54` have trace zero. -/
theorem natCard_upperTriangularGroup_zmod_three_fin_three_trace_eq_zero :
    Nat.card {g : upperTriangularGroup (Fin 3) (ZMod 3) //
      ((g : GL (Fin 3) (ZMod 3)) : Matrix (Fin 3) (Fin 3) (ZMod 3)).trace = 0} = 54 := by
  have h := natCard_mul_natCard_units_sum_eq_zero (F := ZMod 3) (ι := Fin 3)
  rw [natCard_upperTriangularGroup_trace_eq]
  norm_num [Nat.card_zmod, Nat.choose] at h ⊢
  lia

/-- Among the upper-triangular elements of `GL₃(𝔽₃)`, `81` have trace one, against `54` of trace
zero: the trace is not equidistributed on the upper-triangular group. -/
theorem natCard_upperTriangularGroup_zmod_three_fin_three_trace_eq_one :
    Nat.card {g : upperTriangularGroup (Fin 3) (ZMod 3) //
      ((g : GL (Fin 3) (ZMod 3)) : Matrix (Fin 3) (Fin 3) (ZMod 3)).trace = 1} = 81 := by
  have h := natCard_mul_natCard_units_sum_eq (ι := Fin 3) (1 : ZMod 3)
  rw [natCard_upperTriangularGroup_trace_eq]
  norm_num [Nat.card_zmod, Nat.choose] at h ⊢
  lia

end TauCeti.UpperTriangularTraceExamples

end
