/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Dual Bessel frames with prescribed Gram matrix

The cross Gram against the standard frame fixes the dual isotropic rows and the negative
row. The remaining rows realize a prescribed Hermitian matrix `T` whenever its last diagonal
entry is at least `-1`. This gives continuous coordinates for integrating over frames.
The coefficient at the positive coordinate is arbitrary, so the normalized frame can
use the same construction.

## Provenance

Adapted from [ShortProof], `New.RealPlace.dualFrameOfGram` and
`New.RealPlace.gram_dualFrameOfGram` in `grh/src/New/Spanning/Bessel/MeanValue.lean`,
https://github.com/lsernau/grh-lean at revision `72fead102f663d5c7a407964a13dc0cf9d977207`
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

@[expose] public section

open Matrix Fin

namespace TauCeti

variable {r : ℕ} {κ : Type*} [DecidableEq κ]

variable (k : κ) (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (t : ℂ)

/-- The frame dual to the standard Bessel frame, with arbitrary complex coefficient `t`
at the positive coordinate `k`. The isotropic rows come from `T`, with entries outside the
last column halved. For Hermitian `T` and `|t|² = 1 + T_{rr}`, the self-Gram is `T`
(`besselDualFrameOfGram_gram`). -/
@[no_expose] noncomputable def besselDualFrameOfGram : Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  of fun i ↦ match i with
  | .inl j => lastCases (T j.castSucc (last r)) (fun l ↦ T j.castSucc l.castSucc / 2)
  | .inr (.inl (.inl j)) => Pi.single (last r) (if j = k then t else 0)
  | .inr (.inl (.inr _)) => Pi.single (last r) (-1)
  | .inr (.inr j) => Pi.single j.castSucc 1

/-- Rows of the dual frame, for computing products with a matrix on the right. -/
theorem besselDualFrameOfGram_apply (i : BesselIndex r κ) :
    besselDualFrameOfGram k T t i = match i with
      | .inl j => lastCases (T j.castSucc (last r)) (fun l ↦ T j.castSucc l.castSucc / 2)
      | .inr (.inl (.inl j)) => Pi.single (last r) (if j = k then t else 0)
      | .inr (.inl (.inr _)) => Pi.single (last r) (-1)
      | .inr (.inr j) => Pi.single j.castSucc 1 := by
  rcases i with i | ((i | i) | i) <;> rfl

/-- The isotropic rows halve the entries outside the last column. -/
@[simp] theorem besselDualFrameOfGram_apply_inl (i : Fin r) (j : Fin (r + 1)) :
    besselDualFrameOfGram k T t (.inl i) j =
      if j = last r then T i.castSucc j else T i.castSucc j / 2 := by
  induction j using Fin.lastCases <;> simp [besselDualFrameOfGram]

/-- The positive component is supported at `k` in the last column. -/
@[simp] theorem besselDualFrameOfGram_apply_x (i : κ) (j : Fin (r + 1)) :
    besselDualFrameOfGram k T t (.inr (.inl (.inl i))) j =
      if j = last r ∧ i = k then t else 0 := by
  simp [besselDualFrameOfGram, Pi.single_apply, ite_and]

/-- The negative row pairs to one with the last frame vector. -/
@[simp] theorem besselDualFrameOfGram_apply_z (j : Fin (r + 1)) :
    besselDualFrameOfGram k T t (BesselIndex.z r κ) j = if j = last r then -1 else 0 := by
  simp [besselDualFrameOfGram, BesselIndex.z, Pi.single_apply]

/-- Each dual isotropic row selects the corresponding column. -/
@[simp] theorem besselDualFrameOfGram_apply_eStar (i : Fin r) (j : Fin (r + 1)) :
    besselDualFrameOfGram k T t (.inr (.inr i)) j = if j = i.castSucc then 1 else 0 := by
  simp [besselDualFrameOfGram, Pi.single_apply]

/-- The dual frame depends jointly continuously on the matrix `T` and coefficient `t`. -/
@[fun_prop]
theorem continuous_besselDualFrameOfGram :
    Continuous (fun p : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ × ℂ ↦
      besselDualFrameOfGram k p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  induction j using Fin.lastCases <;> rcases i with i | ((i | i) | i) <;>
    simp only [besselDualFrameOfGram, of_apply, lastCases_last, lastCases_castSucc,
      Pi.single_apply] <;>
    first | fun_prop | split_ifs <;> fun_prop

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))

variable [Fintype κ]

/-- The cross Gram is the identity for every choice of parameters. -/
theorem besselDualFrameOfGram_cross :
    (J * besselDualFrameOfGram k T t).submatrix besselFrame id = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [splitGram_mul_apply_inl, splitGram_mul_apply_middle, Fintype.sum_sum_type,
      besselDualFrameOfGram, Matrix.one_apply, Pi.single_apply, eq_comm]

variable {T t}

/-- For Hermitian `T` and `|t|² = 1 + T_{rr}`, the dual frame has self-Gram `T`. -/
theorem besselDualFrameOfGram_gram (hT : T.IsHermitian)
    (ht : star t * t = 1 + T (last r) (last r)) :
    (besselDualFrameOfGram k T t)ᴴ * J * besselDualFrameOfGram k T t = T := by
  have hc (i j) : starRingEnd ℂ (T i j) = T j i := hT.apply _ _
  rw [Complex.star_def] at ht
  rw [Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_sum_type, splitGram_mul_apply_inl,
    splitGram_mul_apply_eStar, splitGram_mul_apply_middle]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [besselDualFrameOfGram, Pi.single_apply, Matrix.one_apply, castSucc_ne_last,
      (castSucc_lt_last _).ne', ht, hc]

/-- The nonnegative square root realizes any Hermitian matrix with last entry at least `-1`. -/
theorem besselDualFrameOfGram_gram_sqrt (hT : T.IsHermitian)
    (ht : 0 ≤ 1 + (T (last r) (last r)).re) :
    (besselDualFrameOfGram k T (Real.sqrt (1 + (T (last r) (last r)).re)))ᴴ * J *
      besselDualFrameOfGram k T (Real.sqrt (1 + (T (last r) (last r)).re)) = T := by
  refine besselDualFrameOfGram_gram k hT ?_
  have hreal : ((T (last r) (last r)).re : ℂ) = T (last r) (last r) :=
    hT.coe_re_apply_self _
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt ht, hreal]

end TauCeti
