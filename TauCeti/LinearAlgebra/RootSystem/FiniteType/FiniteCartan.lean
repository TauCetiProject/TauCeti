/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import Mathlib.Algebra.Order.Star.Rat
import TauCeti.Data.Rat.NumDenDvd

/-!
# `TauCeti.IsFiniteType` is Mathlib's `Matrix.IsFiniteCartan`

On a finite index type, the matrix-level predicate `TauCeti.IsFiniteType` (a positive rational
symmetrizer with positive definite symmetrization over `ℚ`) agrees with Mathlib's
`Matrix.IsFiniteCartan` (a positive integer symmetrizer with positive definite symmetrization over
`ℤ`).

## Main results

* `TauCeti.isFiniteType_iff_isFiniteCartan`: the two finite-type predicates agree on a finite
  index type.
-/

public section

open scoped Matrix

namespace TauCeti

variable {B : Type*} {A : Matrix B B ℤ}

/-- **`TauCeti.IsFiniteType` is Mathlib's `Matrix.IsFiniteCartan`.** The two conditions differ only
in the ring of the symmetrizer and of the positivity test: Mathlib asks for a positive integer
vector `d` with `diagonal d * A` positive definite over `ℤ`, and `TauCeti.IsFiniteType` for a
positive rational one with the symmetrization positive definite over `ℚ`. -/
theorem isFiniteType_iff_isFiniteCartan [Fintype B] [DecidableEq B] :
    IsFiniteType A ↔ A.IsFiniteCartan := by
  -- A rational symmetrizer becomes integral after multiplying by a common denominator `N`
  -- of its entries; `posDef_map_intCast_iff` moves positive definiteness between `ℤ` and `ℚ`.
  constructor
  · intro h
    have hA := h.isGeneralizedCartan
    obtain ⟨d, hd, hpd⟩ := h.exists_symmetrizer
    obtain ⟨N, e, hN, he⟩ := Finset.univ.exists_nat_mul_eq_natCast fun i _ ↦ (hd i).le
    replace he (i : B) : (e i : ℚ) = N * d i := (he i (Finset.mem_univ i)).symm
    replace hN : (0 : ℚ) < N := Nat.cast_pos.mpr hN
    refine Matrix.IsFiniteCartan.mk_of_exists_posDef hA.diag hA.offDiag_nonpos
      ⟨fun i ↦ e i, fun i ↦ Int.natCast_pos.mpr <| Nat.cast_pos.mp <|
        (he i).symm ▸ mul_pos hN (hd i), ?_⟩
    rw [← Matrix.posDef_map_intCast_iff (K := ℚ)]
    convert hpd.smul hN using 1
    ext i j
    simp [Matrix.diagonal_mul, he, mul_assoc]
  · intro hM
    obtain ⟨d, hd, hpd⟩ := hM.exists_posDef
    refine isFiniteType_of hM.diag hM.offDiag_nonpos (d := fun i ↦ d i)
      (fun i ↦ Int.cast_pos.mpr (hd i)) ?_
    convert (Matrix.posDef_map_intCast_iff (K := ℚ)).mpr hpd using 1
    ext i j
    simp [Matrix.diagonal_mul]

end TauCeti
