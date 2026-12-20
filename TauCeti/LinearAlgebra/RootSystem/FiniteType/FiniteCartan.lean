/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import Mathlib.Algebra.Order.Star.Rat

/-!
# `TauCeti.IsFiniteType` is Mathlib's `Matrix.IsFiniteCartan`

On a finite index type, the matrix-level predicate `TauCeti.IsFiniteType` (a positive rational
symmetrizer with positive definite symmetrization over `ℚ`) agrees with Mathlib's
`Matrix.IsFiniteCartan` (a positive integer symmetrizer with positive definite symmetrization over
`ℤ`).

## Main results

* `TauCeti.isFiniteType_iff_isFiniteCartan`: the two finite-type predicates agree; the rational
  symmetrizer is made integral by clearing denominators.
-/

public section

open scoped Matrix

namespace TauCeti

variable {B : Type*} {A : Matrix B B ℤ}

/-- **`TauCeti.IsFiniteType` is Mathlib's `Matrix.IsFiniteCartan`.** The two conditions differ only
in the ring of the symmetrizer and of the positivity test: Mathlib asks for a positive integer
vector `d` with `diagonal d * A` positive definite over `ℤ`, and `TauCeti.IsFiniteType` for a
positive rational one with the symmetrization positive definite over `ℚ`. A rational symmetrizer
becomes integral after multiplying by the product of the denominators of its entries, and
`TauCeti.Matrix.posDef_map_intCast_iff` moves positive definiteness between `ℤ` and `ℚ`. -/
theorem isFiniteType_iff_isFiniteCartan [Fintype B] [DecidableEq B] :
    IsFiniteType A ↔ A.IsFiniteCartan := by
  constructor
  · intro h
    have hA := h.isGeneralizedCartan
    obtain ⟨d, hd, hpd⟩ := h.exists_symmetrizer
    let N : ℕ := ∏ j, (d j).den
    have hN : (0 : ℚ) < N := Nat.cast_pos.mpr (Finset.prod_pos fun j _ ↦ (d j).den_pos)
    have he (i : B) : ∃ e : ℤ, (e : ℚ) = N * d i :=
      ⟨(d i).num * ∏ j ∈ Finset.univ.erase i, ((d j).den : ℤ), by
        rw [show (N : ℚ) = (d i).den * ∏ j ∈ Finset.univ.erase i, ((d j).den : ℚ) by
          rw [Nat.cast_prod]
          exact (Finset.mul_prod_erase _ (fun j ↦ ((d j).den : ℚ)) (Finset.mem_univ i)).symm]
        push_cast
        rw [← Rat.mul_den_eq_num]
        ring⟩
    choose e he using he
    refine Matrix.IsFiniteCartan.mk_of_exists_posDef hA.diag hA.offDiag_nonpos
      ⟨e, fun i ↦ by exact_mod_cast he i ▸ mul_pos hN (hd i), ?_⟩
    rw [← Matrix.posDef_map_intCast_iff]
    convert hpd.smul hN using 1
    ext i j
    simp [Matrix.diagonal_mul, he, mul_assoc]
  · intro hM
    obtain ⟨d, hd, hpd⟩ := hM.exists_posDef
    refine isFiniteType_of hM.diag hM.offDiag_nonpos (d := fun i ↦ d i)
      (fun i ↦ Int.cast_pos.mpr (hd i)) ?_
    convert Matrix.posDef_map_intCast_iff.mpr hpd using 1
    ext i j
    simp [Matrix.diagonal_mul]

end TauCeti
