/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Trace
import TauCeti.FieldTheory.Finite.UnitsSum
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Invertible matrices of trace zero over `𝔽₂` and `𝔽₃`

Four of the six elements of `GL₂(𝔽₂)` have trace zero, the identity and the three involutions, and
two of these four are upper triangular. In `GL₃(𝔽₃)`, of order `11232`, the elements of trace zero
number `3726`. Among the `216` upper-triangular ones, `54` have trace zero and `81` have trace one,
so the trace is not equidistributed on the upper-triangular group, the double coset `B P_w B` with
`w = 1`.
-/

public section

namespace TauCeti.TraceZeroExamples

open Matrix

/-- No invertible matrix of size one has trace zero. -/
theorem natCard_GL_fin_one_trace_eq_zero (K : Type*) [Field K] :
    Nat.card {g : GL (Fin 1) K // (g : Matrix (Fin 1) (Fin 1) K).trace = 0} = 0 := by
  have : IsEmpty {g : GL (Fin 1) K // (g : Matrix (Fin 1) (Fin 1) K).trace = 0} :=
    ⟨fun ⟨g, hg⟩ ↦ (g.isUnit.map detMonoidHom).ne_zero (by simpa [trace_fin_one] using hg)⟩
  exact Nat.card_of_isEmpty

/-- Four elements of `GL₂(𝔽₂)` have trace zero. -/
theorem natCard_GL_zmod_two_fin_two_trace_eq_zero :
    Nat.card {g : GL (Fin 2) (ZMod 2) // (g : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 0} = 4 := by
  have h := natCard_mul_natCard_GL_trace_eq_zero (m := Fin 2) (K := ZMod 2)
  rw [natCard_GL_fin_two_of_card_eq_two (Nat.card_zmod 2), Nat.card_zmod, Fintype.card_fin,
    Nat.choose_self] at h
  lia

/-- Two upper-triangular elements of `GL₂(𝔽₂)` have trace zero. -/
theorem natCard_upperTriangularGroup_zmod_two_fin_two_trace_eq_zero :
    Nat.card {g : upperTriangularGroup (Fin 2) (ZMod 2) //
      ((g : GL (Fin 2) (ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)).trace = 0} = 2 := by
  have h := natCard_mul_natCard_units_sum_eq_zero (F := ZMod 2) (ι := Fin 2)
  rw [natCard_upperTriangularGroup_trace_eq]
  norm_num [Nat.card_zmod] at h ⊢
  lia

/-- In `GL₃(𝔽₃)` there are `3726` elements of trace zero. -/
theorem natCard_GL_zmod_three_fin_three_trace_eq_zero :
    Nat.card {g : GL (Fin 3) (ZMod 3) // (g : Matrix (Fin 3) (Fin 3) (ZMod 3)).trace = 0} =
      3726 := by
  have h := natCard_mul_natCard_GL_trace_eq_zero (m := Fin 3) (K := ZMod 3)
  simp only [natCard_GL, Nat.card_zmod, Fintype.card_fin, Nat.choose_two_right,
    Finset.prod_range_succ, Finset.prod_range_zero] at h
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

end TauCeti.TraceZeroExamples

end
