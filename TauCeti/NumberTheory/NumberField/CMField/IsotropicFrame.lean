/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

/-!
# Integral isotropic frames

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity. Then
some integral finite adele `ε` has `conj ε * ε = -1`
(`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`), and for `2 * card n ≤ card m` the
`m × n` matrix whose column `j` has `1` in one row and `ε` in another, all `2 * card n` rows
distinct, is integral and isotropic for the standard hermitian form: `xᴴ * x = 0`. Its rows of the
first kind form the identity matrix (`NumberField.IsCMField.exists_integral_isotropic_frame`). The
theta lift (GaloisRep 7.1) translates the vacuum of the Weil representation by multiples of such
a frame.

## Main results

* `NumberField.IsCMField.exists_integral_isotropic_frame`: an integral isotropic `m × n` frame,
  `n` of whose rows form the identity matrix.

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

/-- If `E` contains a primitive fourth and a primitive seventh root of unity and
`2 * card n ≤ card m`, there is an `m × n` matrix `x` over the integral finite adeles with
`xᴴ * x = 0` (an integral isotropic frame), some `n` of whose rows form the identity matrix. -/
theorem exists_integral_isotropic_frame {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (h_rank : 2 * Fintype.card n ≤ Fintype.card m) :
    ∃ x : Matrix m n 𝔸ᶠ[E], (∀ i j, x i j ∈ integralAdeles (NumberField.RingOfIntegers E) E) ∧
      xᴴ * x = 0 ∧ ∃ u : n ↪ m, ∀ i : n, x (u i) = Pi.single i 1 := by
  classical
  -- Pick `2 n` distinct rows; column `j` of `x` has `1` in row `ι (inl j)` and an integral
  -- element `ε` of norm `-1` in row `ι (inr j)`.
  obtain ⟨ι⟩ : Nonempty (n ⊕ n ↪ m) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_sum]; omega)
  obtain ⟨ν, hν⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  set ε : 𝔸ᶠ[E] := ((ν : integralAdeles (NumberField.RingOfIntegers E) E) : 𝔸ᶠ[E]) with hε
  have hεO : ε ∈ integralAdeles (NumberField.RingOfIntegers E) E := SetLike.coe_mem _
  let col (j : n) : m → 𝔸ᶠ[E] := Pi.single (ι (.inl j)) 1 + Pi.single (ι (.inr j)) ε
  refine ⟨(of col)ᵀ, fun i j ↦ ?_, ?_, Function.Embedding.inl.trans ι, fun i ↦ ?_⟩
  · have h_single (a : m) {c : 𝔸ᶠ[E]} (hc : c ∈ integralAdeles (NumberField.RingOfIntegers E) E) :
        (Pi.single a c : m → 𝔸ᶠ[E]) i ∈ integralAdeles (NumberField.RingOfIntegers E) E := by
      rw [Pi.single_apply]
      split_ifs
      exacts [hc, zero_mem _]
    exact add_mem (h_single _ (one_mem _)) (h_single _ hεO)
  · -- Distinct columns have disjoint supports, and a column has norm `1 + conj ε * ε = 0`.
    ext j k
    have h_entry : ((of col)ᵀᴴ * (of col)ᵀ) j k = if j = k then 1 + star ε * ε else 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, of_apply, col,
        Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply,
        apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ι.injective.eq_iff,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false]
      split_ifs <;> simp_all
    rw [h_entry, coe_star_mul_self_eq_neg_one hν]
    simp
  · ext j
    simp [col, Pi.single_apply, eq_comm]

end NumberField.IsCMField
