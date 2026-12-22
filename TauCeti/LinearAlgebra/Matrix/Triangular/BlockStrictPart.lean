/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Order.OrderDual

/-!
# Strict triangular parts inside blocks

A labelling partitions the coordinate indices into blocks. The strict upper part of a matrix
within these blocks keeps only entries with matching labels and strictly increasing ranks.
The ranking need not be injective.
-/

public section

namespace Matrix

/-- The strict upper part for a ranking `o`, restricted to entries within the same block of `ε`. -/
def blockStrictUpperPart {ι α β R : Type*} [Zero R] [LT α] [DecidableLT α]
    [DecidableEq β] (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) : Matrix ι ι R :=
  of fun i j ↦ if ε i = ε j ∧ o i < o j then Z i j else 0

/-- The entries of the strict upper part within the blocks. -/
@[simp]
theorem blockStrictUpperPart_apply {ι α β R : Type*} [Zero R] [LT α] [DecidableLT α]
    [DecidableEq β] (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) (i j : ι) :
    Z.blockStrictUpperPart ε o i j = if ε i = ε j ∧ o i < o j then Z i j else 0 :=
  (rfl)

/-- The blockwise strict upper part of the zero matrix is zero. -/
@[simp]
theorem blockStrictUpperPart_zero {ι α β R : Type*} [Zero R] [LT α] [DecidableLT α]
    [DecidableEq β] (ε : ι → β) (o : ι → α) :
    (0 : Matrix ι ι R).blockStrictUpperPart ε o = 0 := by
  ext i j
  simp

/-- The blockwise strict upper part vanishes on the diagonal. -/
@[simp high] -- Simplify diagonal entries before expanding `blockStrictUpperPart_apply`.
theorem blockStrictUpperPart_apply_self {ι α β R : Type*} [Zero R] [LT α] [DecidableLT α]
    [Std.Irrefl ((· < ·) : α → α → Prop)] [DecidableEq β]
    (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) (i : ι) : Z.blockStrictUpperPart ε o i i = 0 := by
  simp [irrefl]

/-- The diagonal of the blockwise strict upper part is the zero vector. -/
@[simp]
theorem diag_blockStrictUpperPart {ι α β R : Type*} [Zero R] [LT α] [DecidableLT α]
    [Std.Irrefl ((· < ·) : α → α → Prop)] [DecidableEq β]
    (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) : (Z.blockStrictUpperPart ε o).diag = 0 := by
  funext i
  exact blockStrictUpperPart_apply_self Z ε o i

/-- The trace of the blockwise strict upper part is zero. -/
@[simp]
theorem trace_blockStrictUpperPart {ι α β R : Type*} [Fintype ι] [AddCommMonoid R]
    [LT α] [DecidableLT α] [Std.Irrefl ((· < ·) : α → α → Prop)] [DecidableEq β]
    (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) : (Z.blockStrictUpperPart ε o).trace = 0 := by
  simp [trace]

/-- The blockwise strict upper part is block triangular for the chosen ranking. -/
theorem blockTriangular_blockStrictUpperPart {ι α β R : Type*} [Zero R] [LT α]
    [DecidableLT α] [Std.Asymm ((· < ·) : α → α → Prop)] [DecidableEq β]
    (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) :
    (Z.blockStrictUpperPart ε o).BlockTriangular o :=
  fun _ _ h ↦ by simp [asymm h]

/-- Subtracting the blockwise strict upper and lower parts does not change the trace
against a diagonal matrix. -/
theorem trace_diagonal_mul_sub_blockStrictUpperPart_sub {ι α β R : Type*}
    [Fintype ι] [DecidableEq ι] [LT α] [DecidableLT α] [Std.Irrefl ((· < ·) : α → α → Prop)]
    [DecidableEq β] [NonUnitalNonAssocRing R]
    (Z : Matrix ι ι R) (ε : ι → β) (o : ι → α) (d : ι → R) :
    (diagonal d * (Z - Z.blockStrictUpperPart ε o -
      Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o))).trace = (diagonal d * Z).trace := by
  simp only [trace, diag_apply, diagonal_mul, Matrix.sub_apply, blockStrictUpperPart_apply_self,
    sub_zero]

end Matrix
