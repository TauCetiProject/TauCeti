/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Integral frames

Let `O` be a subring of a ring `F`, such as the integers of a finite product of non-archimedean
local fields. An **integral frame** over `O` consists of matrices `K, I, L` and `K^∨, I^∨, L^∨`
such that `P = (K | I | L)` and `Q = (K^∨; I^∨; L^∨)` have entries in `O` and `PQ = QP = 1`. Each
block of `Q` is then a left inverse of its own block of `P` and vanishes on the other two, and a
matrix `z` is integral exactly when its coordinate blocks `zK`, `zI`, `zL` are. The **standard
datum** of a function `G` is `x ↦ G(x (K | I))` on integral `x`, and `0` elsewhere.

## Main definitions

* `TauCeti.IntegralFrame O m n p`: integral frames over `O`.
* `TauCeti.IntegralFrame.stdDatum`: the standard datum `x ↦ G(x (K | I))` on integral `x`.

## Main results

* `TauCeti.IntegralFrame.dualK_mul_K`, ..., `TauCeti.IntegralFrame.dualL_mul_L`: the nine block
  relations; `TauCeti.IntegralFrame.mem_K`, ...: the six blocks are integral.
* `TauCeti.IntegralFrame.mem_iff_blocks`: `z` is integral exactly when `zK`, `zI`, `zL` are.
* `TauCeti.IntegralFrame.stdDatum_blocks`: the standard datum at `k K^∨ + w I^∨ + l L^∨` is
  `G (k | w)` if `k, w, l` are integral, and `0` otherwise.

## Attribution

`TauCeti.IntegralFrame`, `TauCeti.IntegralFrame.stdDatum` and their lemmas are adapted from
`New.Exchange.IntegralFrame` and `New.Exchange.IntegralFrame.stdDatum` and their lemmas in
`src/Lib/Weil/TameGaussSum.lean` and `src/Lib/Weil/MixedModel/Slices.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here `O` is any subring of any ring, and `G` takes values in any type with a zero.
-/

public section

open Matrix

namespace TauCeti

variable {F : Type*} [Ring F] (O : Subring F)

/-- An **integral frame** over the subring `O`: matrices `K, I, L` and `dualK, dualI, dualL` such
that `P = (K | I | L)` and `Q = (dualK; dualI; dualL)` have entries in `O` and are inverse to each
other. The blocks `K` and `L` have `p` columns and `I` has `n`. -/
structure IntegralFrame (m n p : Type*) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] where
  /-- The first block of columns of `P`. -/
  K : Matrix m p F
  /-- The middle block of columns of `P`. -/
  I : Matrix m n F
  /-- The last block of columns of `P`. -/
  L : Matrix m p F
  /-- The first block of rows of `Q`, dual to `K`. -/
  dualK : Matrix p m F
  /-- The middle block of rows of `Q`, dual to `I`. -/
  dualI : Matrix n m F
  /-- The last block of rows of `Q`, dual to `L`. -/
  dualL : Matrix p m F
  /-- `P = (K | I | L)` has entries in `O`. -/
  mem_P : ∀ i j, fromCols K (fromCols I L) i j ∈ O
  /-- `Q = (dualK; dualI; dualL)` has entries in `O`. -/
  mem_Q : ∀ i j, fromRows dualK (fromRows dualI dualL) i j ∈ O
  /-- `P Q = 1`. -/
  P_mul_Q : fromCols K (fromCols I L) * fromRows dualK (fromRows dualI dualL) = 1
  /-- `Q P = 1`. -/
  Q_mul_P : fromRows dualK (fromRows dualI dualL) * fromCols K (fromCols I L) = 1

namespace IntegralFrame

variable {O} {m n p a : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p] (A : IntegralFrame O m n p)

attribute [simp] mem_P mem_Q P_mul_Q
@[simp] theorem mem_K (i : m) (j : p) : A.K i j ∈ O := A.mem_P i (.inl j)
@[simp] theorem mem_I (i : m) (j : n) : A.I i j ∈ O := A.mem_P i (.inr (.inl j))
@[simp] theorem mem_L (i : m) (j : p) : A.L i j ∈ O := A.mem_P i (.inr (.inr j))
@[simp] theorem mem_dualK (i : p) (j : m) : A.dualK i j ∈ O := A.mem_Q (.inl i) j
@[simp] theorem mem_dualI (i : n) (j : m) : A.dualI i j ∈ O := A.mem_Q (.inr (.inl i)) j
@[simp] theorem mem_dualL (i : p) (j : m) : A.dualL i j ∈ O := A.mem_Q (.inr (.inr i)) j

/-- The entry `(i, j)` of `Q P` is `1` if `i = j` and `0` otherwise. -/
private theorem QP_apply (i j : p ⊕ n ⊕ p) :
    (fromRows A.dualK (fromRows A.dualI A.dualL) * fromCols A.K (fromCols A.I A.L)) i j =
      if i = j then 1 else 0 := by
  rw [A.Q_mul_P, Matrix.one_apply]

@[simp] theorem dualK_mul_K : A.dualK * A.K = 1 :=
  ext fun i j ↦ by simpa [Matrix.one_apply] using A.QP_apply (.inl i) (.inl j)
@[simp] theorem dualI_mul_K : A.dualI * A.K = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inr (.inl i)) (.inl j)
@[simp] theorem dualL_mul_K : A.dualL * A.K = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inr (.inr i)) (.inl j)
@[simp] theorem dualK_mul_I : A.dualK * A.I = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inl i) (.inr (.inl j))
@[simp] theorem dualI_mul_I : A.dualI * A.I = 1 :=
  ext fun i j ↦ by simpa [Matrix.one_apply] using A.QP_apply (.inr (.inl i)) (.inr (.inl j))
@[simp] theorem dualL_mul_I : A.dualL * A.I = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inr (.inr i)) (.inr (.inl j))
@[simp] theorem dualK_mul_L : A.dualK * A.L = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inl i) (.inr (.inr j))
@[simp] theorem dualI_mul_L : A.dualI * A.L = 0 :=
  ext fun i j ↦ by simpa using A.QP_apply (.inr (.inl i)) (.inr (.inr j))
@[simp] theorem dualL_mul_L : A.dualL * A.L = 1 :=
  ext fun i j ↦ by simpa [Matrix.one_apply] using A.QP_apply (.inr (.inr i)) (.inr (.inr j))

/-- An integral frame is determined by `K`, `I` and `L`, since `Q` is the inverse of `P`. -/
@[ext] theorem ext {B : IntegralFrame O m n p} (hK : A.K = B.K) (hI : A.I = B.I) (hL : A.L = B.L) :
    A = B := by
  have h := congrArg (· * fromRows B.dualK (fromRows B.dualI B.dualL)) A.Q_mul_P
  simp only [hK, hI, hL, Matrix.mul_assoc, B.P_mul_Q, Matrix.mul_one, Matrix.one_mul,
    fromRows_ext_iff] at h
  cases A; cases B; simp_all

/-- `P Q = 1` in blocks: `K K^∨ + I I^∨ + L L^∨ = 1`. -/
@[simp] theorem K_mul_dualK_add_I_mul_dualI_add_L_mul_dualL :
    A.K * A.dualK + (A.I * A.dualI + A.L * A.dualL) = 1 := by
  simpa only [fromCols_mul_fromRows] using A.P_mul_Q

/-- A matrix is recovered from its blocks of coordinates: `z = zK K^∨ + zI I^∨ + zL L^∨`. -/
theorem reconstruct (z : Matrix a m F) :
    z * A.K * A.dualK + (z * A.I * A.dualI + z * A.L * A.dualL) = z := by
  simp [Matrix.mul_assoc, ← Matrix.mul_add]

/-- A matrix has entries in `O` exactly when its three blocks of coordinates `zK`, `zI`, `zL` in an
integral frame do. -/
theorem mem_iff_blocks (z : Matrix a m F) :
    (∀ i j, z i j ∈ O) ↔
      (∀ i j, (z * A.K) i j ∈ O) ∧ (∀ i j, (z * A.I) i j ∈ O) ∧ (∀ i j, (z * A.L) i j ∈ O) := by
  refine ⟨fun hz ↦ ⟨Matrix.mul_apply_mem hz A.mem_K, Matrix.mul_apply_mem hz A.mem_I,
    Matrix.mul_apply_mem hz A.mem_L⟩, fun ⟨hK, hI, hL⟩ i j ↦ ?_⟩
  rw [← A.reconstruct z]
  exact O.add_mem (Matrix.mul_apply_mem hK A.mem_dualK i j)
    (O.add_mem (Matrix.mul_apply_mem hI A.mem_dualI i j) (Matrix.mul_apply_mem hL A.mem_dualL i j))

/-- The **standard datum** of a function `G` on matrices with `p + n` columns: the function of an
`a × m` matrix `x` equal to `G (x (K | I))` if `x` has entries in `O` and `0` otherwise. -/
noncomputable def stdDatum {V : Type*} [Zero V] (G : Matrix a (p ⊕ n) F → V) (x : Matrix a m F) :
    V :=
  Set.indicator {y | ∀ i j, y i j ∈ O} (fun y ↦ G (y * fromCols A.K A.I)) x

open scoped Classical in
/-- The defining formula of the standard datum. -/
theorem stdDatum_apply {V : Type*} [Zero V] (G : Matrix a (p ⊕ n) F → V) (x : Matrix a m F) :
    A.stdDatum G x = if ∀ i j, x i j ∈ O then G (x * fromCols A.K A.I) else 0 := by
  simp only [stdDatum, Set.indicator_apply, Set.mem_ofPred_eq]

open scoped Classical in
/-- At the matrix `k K^∨ + w I^∨ + l L^∨` with blocks of coordinates `k`, `w`, `l` in the frame,
the standard datum of `G` is `G (k | w)` if the three blocks have entries in `O` and `0`
otherwise. -/
theorem stdDatum_blocks {V : Type*} [Zero V] (G : Matrix a (p ⊕ n) F → V) (k l : Matrix a p F)
    (w : Matrix a n F) :
    A.stdDatum G (k * A.dualK + w * A.dualI + l * A.dualL) =
      if (∀ i j, k i j ∈ O) ∧ (∀ i j, w i j ∈ O) ∧ (∀ i j, l i j ∈ O) then G (fromCols k w)
      else 0 := by
  rw [stdDatum_apply, mul_fromCols]
  simp only [A.mem_iff_blocks]
  simp [Matrix.add_mul, Matrix.mul_assoc]

end IntegralFrame

end TauCeti
