/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
-- Non-public: the diagonals of trace `c` are the tuples of units with sum `c`.
import TauCeti.FieldTheory.Finite.UnitsSum
-- Non-public: the passage from linear automorphisms to matrices.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
-- Non-public: the order of the upper-triangular group, and the trace on it and off it.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Index
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Trace
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Card
-- Non-public: reindexing a matrix along an equivalence keeps its trace.
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Invertible matrices with a given trace

Let `K` be a field with `q` elements. The number of elements of `GLₙ(K)` of trace `c` is computed by
splitting along the upper-triangular group `B`: off `B` the trace is equidistributed, and on `B` it
is the sum of the diagonal entries, a tuple of units. The same numbers count the linear
automorphisms of an `n`-dimensional space with a given trace.

## Main results

* `TauCeti.natCard_mul_natCard_GL_trace_eq`, `TauCeti.natCard_mul_natCard_GL_trace_eq_zero`:
  the elements of trace `c`, and of trace zero, in `GLₙ(K)`.
* `TauCeti.sub_one_mul_natCard_GL_trace_eq_add_natCard_GL_trace_eq_zero`: all nonzero traces are
  equally frequent.
* `TauCeti.natCard_mul_natCard_generalLinearGroup_trace_eq`,
  `TauCeti.natCard_mul_natCard_generalLinearGroup_trace_eq_zero`: the linear automorphisms of
  trace `c`, and of trace zero.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Proposition 1.10.15.
-/

public section

namespace TauCeti

open Matrix Module

/-- The count of `natCard_mul_natCard_GL_trace_eq` for a linearly ordered index type, which gives
a meaning to upper-triangular matrices: the trace is equidistributed off the upper-triangular group,
and on it the trace is that of the diagonal. -/
private theorem natCard_mul_natCard_GL_trace_eq_of_linearOrder {m : Type*} [Fintype m]
    [LinearOrder m] {K : Type*} [Field K] [Finite K] [DecidableEq K] (c : K) :
    (Nat.card K : ℤ) * Nat.card {g : GL m K // (g : Matrix m m K).trace = c} =
      Nat.card (GL m K) + (-1) ^ Fintype.card m * (if c = 0 then (Nat.card K : ℤ) - 1 else -1) *
        Nat.card K ^ (Fintype.card m).choose 2 := by
  classical
  set B := upperTriangularGroup m K
  have hoff := natCard_mul_natCard_trace_eq_of_forall_mul_mem (S := (B : Set (GL m K))ᶜ)
    (fun u hu g hg h ↦ hg ((Subgroup.mul_mem_cancel_left _
      (UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu)).mp h))
    disjoint_compl_left c
  have hon := natCard_upperTriangularGroup_trace_eq (m := m) c
  have hdiag := natCard_mul_natCard_units_sum_eq (ι := m) c
  have hcard : Nat.card B = (Nat.card K - 1) ^ Fintype.card m *
      Nat.card K ^ (Fintype.card m).choose 2 := by
    have h := Subgroup.relIndex_mul_card (upperUnitriangularGroup m K) B
    rwa [inf_eq_left.mpr UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup,
      UpperTriangularGroup.relIndex_upperUnitriangularGroup, Nat.card_units,
      natCard_upperUnitriangularGroup, eq_comm] at h
  have hGL : Nat.card B + Nat.card ((B : Set (GL m K))ᶜ : Set (GL m K)) = Nat.card (GL m K) := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
  have htrace : Nat.card {g : B // ((g : GL m K) : Matrix m m K).trace = c} +
      Nat.card {g : GL m K // g ∈ (B : Set (GL m K))ᶜ ∧ (g : Matrix m m K).trace = c} =
        Nat.card {g : GL m K // (g : Matrix m m K).trace = c} := by
    have hB : {g : GL m K | g ∈ B ∧ (g : Matrix m m K).trace = c} =
        {g : GL m K | (g : Matrix m m K).trace = c} ∩ B := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, and_comm]
    have hBc : {g : GL m K | g ∈ (B : Set (GL m K))ᶜ ∧ (g : Matrix m m K).trace = c} =
        {g : GL m K | (g : Matrix m m K).trace = c} \ B := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_compl_iff, and_comm]
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ B)
      fun g : GL m K ↦ (g : Matrix m m K).trace = c), ← Set.ncard_ofPred, ← Set.ncard_ofPred,
      ← Set.ncard_ofPred, hB, hBc, Set.ncard_inter_add_ncard_sdiff_eq_ncard]
  rw [← htrace, ← hGL, hcard, hon, ← hoff]
  push_cast [Nat.cast_sub (Nat.card_pos (α := K))]
  linear_combination (Nat.card K : ℤ) ^ (Fintype.card m).choose 2 * hdiag

variable {m : Type*} [Fintype m] [DecidableEq m] {K : Type*} [Field K] [Finite K]

/-- **The number of invertible matrices of trace `c`** over a field with `q` elements, multiplied by
`q`, is `|GLₙ(K)| + (-1) ^ n * (q - 1) * q ^ (n.choose 2)` for `c = 0` and
`|GLₙ(K)| - (-1) ^ n * q ^ (n.choose 2)` for `c ≠ 0`. -/
theorem natCard_mul_natCard_GL_trace_eq [DecidableEq K] (c : K) :
    (Nat.card K : ℤ) * Nat.card {g : GL m K // (g : Matrix m m K).trace = c} =
      Nat.card (GL m K) + (-1) ^ Fintype.card m * (if c = 0 then (Nat.card K : ℤ) - 1 else -1) *
        Nat.card K ^ (Fintype.card m).choose 2 := by
  let e := (Fintype.equivFin m).reindexGL K
  have he : {g : GL m K // (g : Matrix m m K).trace = c} ≃
      {g : GL (Fin (Fintype.card m)) K //
        (g : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) K).trace = c} :=
    e.toEquiv.subtypeEquiv fun g ↦ by
      have h := trace_reindex_self (Fintype.equivFin m) (g : Matrix m m K)
      rw [reindex_apply] at h
      simp [e, h]
  rw [Nat.card_congr he, Nat.card_congr e.toEquiv, natCard_mul_natCard_GL_trace_eq_of_linearOrder,
    Fintype.card_fin]

/-- **The number of invertible matrices of trace zero** over a field with `q` elements, multiplied
by `q`, is `|GLₙ(K)| + (-1) ^ n * (q - 1) * q ^ (n.choose 2)`. -/
theorem natCard_mul_natCard_GL_trace_eq_zero :
    (Nat.card K : ℤ) * Nat.card {g : GL m K // (g : Matrix m m K).trace = 0} =
      Nat.card (GL m K) + (-1) ^ Fintype.card m * ((Nat.card K : ℤ) - 1) *
        Nat.card K ^ (Fintype.card m).choose 2 := by
  classical
  simpa using natCard_mul_natCard_GL_trace_eq (m := m) (0 : K)

/-- Every nonzero `c` is the trace of the same number of invertible matrices over a field with `q`
elements: the invertible matrices of nonzero trace number `q - 1` times those of trace `c`. -/
theorem sub_one_mul_natCard_GL_trace_eq_add_natCard_GL_trace_eq_zero {c : K} (hc : c ≠ 0) :
    (Nat.card K - 1) * Nat.card {g : GL m K // (g : Matrix m m K).trace = c} +
      Nat.card {g : GL m K // (g : Matrix m m K).trace = 0} = Nat.card (GL m K) := by
  classical
  have h := natCard_mul_natCard_GL_trace_eq (m := m) c
  have h0 := natCard_mul_natCard_GL_trace_eq_zero (m := m) (K := K)
  rw [ite_eq_right hc] at h
  have hq : (Nat.card K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  zify [Nat.card_pos (α := K)]
  apply mul_left_cancel₀ hq
  linear_combination ((Nat.card K : ℤ) - 1) * h + h0

/-- **The number of linear automorphisms of trace `c`** of an `n`-dimensional space over a field
with `q` elements, multiplied by `q`, is `|GL(V)| + (-1) ^ n * (q - 1) * q ^ (n.choose 2)` for
`c = 0` and `|GL(V)| - (-1) ^ n * q ^ (n.choose 2)` for `c ≠ 0`. -/
theorem natCard_mul_natCard_generalLinearGroup_trace_eq [DecidableEq K] (V : Type*)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (c : K) :
    (Nat.card K : ℤ) *
        Nat.card {f : LinearMap.GeneralLinearGroup K V // LinearMap.trace K V f = c} =
      Nat.card (LinearMap.GeneralLinearGroup K V) +
        (-1) ^ finrank K V * (if c = 0 then (Nat.card K : ℤ) - 1 else -1) *
          Nat.card K ^ (finrank K V).choose 2 := by
  rw [(finBasis K V).natCard_generalLinearGroup_trace_eq,
    ← Nat.card_congr (Matrix.GeneralLinearGroup.toLin' (finBasis K V)).toEquiv,
    natCard_mul_natCard_GL_trace_eq, Fintype.card_fin]

/-- **The number of linear automorphisms of trace zero** of an `n`-dimensional space over a field
with `q` elements, multiplied by `q`, is
`|GL(V)| + (-1) ^ n * (q - 1) * q ^ (n.choose 2)`. -/
theorem natCard_mul_natCard_generalLinearGroup_trace_eq_zero (V : Type*) [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    (Nat.card K : ℤ) *
        Nat.card {f : LinearMap.GeneralLinearGroup K V // LinearMap.trace K V f = 0} =
      Nat.card (LinearMap.GeneralLinearGroup K V) +
        (-1) ^ finrank K V * ((Nat.card K : ℤ) - 1) * Nat.card K ^ (finrank K V).choose 2 := by
  classical
  simpa using natCard_mul_natCard_generalLinearGroup_trace_eq V (0 : K)

end TauCeti

end
