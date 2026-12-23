/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

/-!
# Integral isotropic frames

Let `E` be a CM field and `ε` an integral finite adele with `conj ε * ε = -1`; one exists if `E`
contains a primitive fourth and a primitive seventh root of unity
(`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`). For `2 * card n ≤ card m` the
`m × n` matrix whose column `j` has `1` in one row and `ε` in another, all `2 * card n` rows
distinct, is integral and isotropic for the standard hermitian form: `xᴴ * x = 0`. Its rows of the
first kind form the identity matrix. The theta lift translates the vacuum of the Weil representation
by multiples of such a frame.

## Main results

* `NumberField.IsCMField.exists_integral_isotropic_frame_of_star_mul_self_eq_neg_one`: the frame
  built from a given `ε`.
* `NumberField.IsCMField.exists_integral_isotropic_frame`: an integral isotropic `m × n` frame,
  `n` of whose rows form the identity matrix, if `E` contains the roots of unity.

## Provenance

Adapted from `exists_integral_isotropic_frame` in `src/Lib/SiegelWeil/RallisInner/Doubling.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix IsDedekindDomain.FiniteAdeleRing NumberField
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n m : Type*} [Fintype n]
  [DecidableEq n] [Fintype m]

/-- Let `ε` be an integral finite adele with `conj ε * ε = -1`. If `2 * card n ≤ card m`, there is
an `m × n` matrix `x` over the integral finite adeles with `xᴴ * x = 0` (an integral isotropic
frame), some `n` of whose rows form the identity matrix. -/
theorem exists_integral_isotropic_frame_of_star_mul_self_eq_neg_one {ε : 𝔸ᶠ[E]}
    (hεO : ε ∈ integralAdeles (NumberField.RingOfIntegers E) E) (hε : star ε * ε = -1)
    (h_rank : 2 * Fintype.card n ≤ Fintype.card m) :
    ∃ x : Matrix m n 𝔸ᶠ[E], (∀ i j, x i j ∈ integralAdeles (NumberField.RingOfIntegers E) E) ∧
      xᴴ * x = 0 ∧ ∃ u : n ↪ m, ∀ i : n, x (u i) = Pi.single i 1 := by
  classical
  -- Pick `2 n` distinct rows; column `j` of `x` has `1` in row `ι (inl j)` and `ε` in row
  -- `ι (inr j)`.
  obtain ⟨ι⟩ : Nonempty (n ⊕ n ↪ m) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_sum]; omega)
  let col (j : n) : m → 𝔸ᶠ[E] := Pi.single (ι (.inl j)) 1 + Pi.single (ι (.inr j)) ε
  have h_inl (j k : n) : col k (ι (.inl j)) = if j = k then 1 else 0 := by
    simp [col, Pi.single_apply, ι.injective.eq_iff]
  have h_inr (j k : n) : col k (ι (.inr j)) = if j = k then ε else 0 := by
    simp [col, Pi.single_apply, ι.injective.eq_iff]
  refine ⟨(of col)ᵀ, fun i j ↦ ?_, ?_, Function.Embedding.inl.trans ι, fun i ↦ ?_⟩
  · have h_single (a : m) {c : 𝔸ᶠ[E]} (hc : c ∈ integralAdeles (NumberField.RingOfIntegers E) E) :
        (Pi.single a c : m → 𝔸ᶠ[E]) i ∈ integralAdeles (NumberField.RingOfIntegers E) E := by
      rw [Pi.single_apply]
      split_ifs
      exacts [hc, zero_mem _]
    exact add_mem (h_single _ (one_mem _)) (h_single _ hεO)
  · -- Distinct columns have disjoint supports, and a column has norm `1 + conj ε * ε = 0`.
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

/-- If `E` contains a primitive fourth and a primitive seventh root of unity and
`2 * card n ≤ card m`, there is an `m × n` matrix `x` over the integral finite adeles with
`xᴴ * x = 0` (an integral isotropic frame), some `n` of whose rows form the identity matrix. -/
theorem exists_integral_isotropic_frame {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (h_rank : 2 * Fintype.card n ≤ Fintype.card m) :
    ∃ x : Matrix m n 𝔸ᶠ[E], (∀ i j, x i j ∈ integralAdeles (NumberField.RingOfIntegers E) E) ∧
      xᴴ * x = 0 ∧ ∃ u : n ↪ m, ∀ i : n, x (u i) = Pi.single i 1 := by
  obtain ⟨ν, hν⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  exact exists_integral_isotropic_frame_of_star_mul_self_eq_neg_one (SetLike.coe_mem _)
    (coe_star_mul_self_eq_neg_one hν) h_rank

end NumberField.IsCMField
