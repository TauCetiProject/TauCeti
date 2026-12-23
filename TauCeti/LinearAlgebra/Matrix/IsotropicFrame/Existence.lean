/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subsemiring.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.Star.Pi

/-!
# Isotropic frames from an element of norm `-1`

Let `A` be a star ring and `ε` an element with `star ε * ε = -1`. For `2 * card n ≤ card m` the
`m × n` matrix whose column `j` has `1` in one row and `ε` in another, all `2 * card n` rows
distinct, is isotropic for the standard hermitian form: `xᴴ * x = 0`. Its rows of the first kind
form the identity matrix, and its entries lie in every additive submonoid containing `1` and `ε`,
for instance in a subring of integral elements containing `ε`.

## Main results

* `Matrix.exists_isotropic_frame_of_star_mul_self_eq_neg_one`: the frame built from `ε`.

## Provenance

Adapted from `exists_integral_isotropic_frame` in `src/Lib/SiegelWeil/RallisInner/Doubling.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), which is stated
for the finite adeles of a CM field.
-/

public section

namespace Matrix

variable {A S : Type*} [Ring A] [StarRing A] [SetLike S A] [AddSubmonoidWithOneClass S A]
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Let `s` be an additive submonoid of a star ring containing `1`, such as a subring, and let
`ε ∈ s` have `star ε * ε = -1`. If `2 * card n ≤ card m`, there is an `m × n` matrix `x` with
entries in `s` and `xᴴ * x = 0` (an isotropic frame), some `n` of whose rows form the identity
matrix. -/
theorem exists_isotropic_frame_of_star_mul_self_eq_neg_one {s : S} {ε : A} (hεs : ε ∈ s)
    (hε : star ε * ε = -1) (h_rank : 2 * Fintype.card n ≤ Fintype.card m) :
    ∃ x : Matrix m n A, (∀ i j, x i j ∈ s) ∧ xᴴ * x = 0 ∧
      ∃ u : n ↪ m, ∀ i : n, x (u i) = Pi.single i 1 := by
  classical
  -- Pick `2 n` distinct rows; column `j` of `x` has `1` in row `ι (inl j)` and `ε` in row
  -- `ι (inr j)`.
  obtain ⟨ι⟩ : Nonempty (n ⊕ n ↪ m) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_sum]; omega)
  let col (j : n) : m → A := Pi.single (ι (.inl j)) 1 + Pi.single (ι (.inr j)) ε
  have h_inl (j k : n) : col k (ι (.inl j)) = if j = k then 1 else 0 := by
    simp [col, Pi.single_apply, ι.injective.eq_iff]
  have h_inr (j k : n) : col k (ι (.inr j)) = if j = k then ε else 0 := by
    simp [col, Pi.single_apply, ι.injective.eq_iff]
  refine ⟨(of col)ᵀ, fun i j ↦ ?_, ?_, Function.Embedding.inl.trans ι, fun i ↦ ?_⟩
  · have h_single (a : m) {c : A} (hc : c ∈ s) : (Pi.single a c : m → A) i ∈ s := by
      rw [Pi.single_apply]
      split_ifs
      exacts [hc, zero_mem _]
    exact add_mem (h_single _ (one_mem _)) (h_single _ hεs)
  · -- Distinct columns have disjoint supports, and a column has norm `1 + star ε * ε = 0`.
    refine Matrix.ext fun j k ↦ ?_
    have h_star : star (col j) = Pi.single (ι (.inl j)) 1 + Pi.single (ι (.inr j)) (star ε) := by
      rw [star_add, ← Pi.single_star, ← Pi.single_star, star_one]
    calc ((of col)ᵀᴴ * (of col)ᵀ) j k = star (col j) ⬝ᵥ col k := Matrix.mul_apply'
      _ = col k (ι (.inl j)) + star ε * col k (ι (.inr j)) := by
        rw [h_star, add_dotProduct, single_one_dotProduct, single_dotProduct]
      _ = 0 := by
        rw [h_inl, h_inr]
        split_ifs
        · rw [hε, add_neg_cancel]
        · rw [mul_zero, add_zero]
  · refine funext fun j ↦ (h_inl i j).trans ?_
    rw [Pi.single_apply]
    simp only [eq_comm]

end Matrix
