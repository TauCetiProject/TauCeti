/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.Index

/-!
# Fibres of a vector-matrix product in the matrix

Fix a nonzero vector `m : κ → F` over a finite field `F`. The map `G ↦ m ᵥ* G` from `κ × ι`
matrices to `ι → F` is additive and onto, so all its fibres have the size of its kernel, which is
`q^((|κ| - 1) n)` when `F` has `q` elements and `ι` has `n`. In other words, `m ᵥ* G` is
equidistributed as `G` runs over the matrices. This is the counting step in the proof of the
Gilbert–Varshamov bound for linear codes.

## Main results

* `Matrix.card_filter_vecMul_mem`: for a nonzero `m : κ → F` and a set `s` of words, exactly
  `q^((|κ| - 1) n) |s|` matrices `G` give `m ᵥ* G ∈ s`.
-/

public section

open Finset

namespace Matrix

variable {κ ι F : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [Field F]
  [Fintype F] [DecidableEq F]

/-- For a nonzero `m : κ → F`, the words `m ᵥ* G` with `G` running over the matrices `κ × ι`
are equidistributed: for every set `s` of words, exactly `q^((|κ| - 1) n) |s|` matrices `G` give
`m ᵥ* G ∈ s`, where `F` has `q` elements and `ι` has `n`. -/
theorem card_filter_vecMul_mem {m : κ → F} (hm : m ≠ 0) (s : Finset (ι → F)) :
    #{G : Matrix κ ι F | m ᵥ* G ∈ s} =
      Fintype.card F ^ ((Fintype.card κ - 1) * Fintype.card ι) * #s := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
  rw [Pi.zero_apply] at hj
  let φ : Matrix κ ι F →+ (ι → F) := AddMonoidHom.mk' (fun G ↦ m ᵥ* G) fun A B ↦ vecMul_add A B m
  -- `φ` is onto: put `(m j)⁻¹ • y` in row `j` and zero elsewhere.
  have hsurj (y : ι → F) : y ∈ Set.range φ := by
    refine ⟨of fun i c ↦ if i = j then (m j)⁻¹ * y c else 0, funext fun c ↦ ?_⟩
    simp [φ, vecMul, dotProduct, mul_ite, mul_inv_cancel_left₀ hj]
  -- So all fibres of `φ` have the size `c` of its kernel.
  set c := #{G : Matrix κ ι F | φ G = 0}
  have hfib (y : ι → F) : #{G : Matrix κ ι F | φ G = y} = c :=
    AddMonoidHom.card_fiber_eq_of_mem_range φ (hsurj y) (hsurj 0)
  have hsum (t : Finset (ι → F)) : #{G : Matrix κ ι F | φ G ∈ t} = #t * c := by
    rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl fun y _ ↦ hfib y, sum_const,
      smul_eq_mul]
  -- Counting all matrices fibrewise gives `q^(|κ| n) = q^n c`.
  have hκ : 0 < Fintype.card κ := Fintype.card_pos_iff.2 ⟨j⟩
  have hc : Fintype.card F ^ Fintype.card ι * c =
      Fintype.card F ^ Fintype.card ι *
        Fintype.card F ^ ((Fintype.card κ - 1) * Fintype.card ι) := by
    have := hsum univ
    simp only [mem_univ, filter_true, card_univ, Fintype.card_congr of.symm, Fintype.card_fun,
      ← pow_mul] at this
    rw [← this, Nat.sub_one_mul, pow_mul_pow_sub _ (Nat.le_mul_of_pos_left _ hκ), mul_comm]
  have hc' := Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _) hc
  rw [← hc', mul_comm, ← hsum]
  simp [φ]

end Matrix
