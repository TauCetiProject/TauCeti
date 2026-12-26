/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm

import TauCeti.LinearAlgebra.Matrix.IsotropicFrame.Existence

/-!
# Integral isotropic frames

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity. Then some
integral finite adele `ε` has `conj ε * ε = -1`
(`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`), so for `2 * card n ≤ card m` there is an
integral `m × n` matrix `x` that is isotropic for the standard hermitian form, `xᴴ * x = 0`, and has
`n` rows forming the identity matrix
(`Matrix.exists_isotropic_frame_of_star_mul_self_eq_neg_one`). The theta lift translates the vacuum
of the Weil representation by multiples of such a frame.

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
  obtain ⟨ν, hν⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  exact Matrix.exists_isotropic_frame_of_star_mul_self_eq_neg_one (SetLike.coe_mem _)
    (coe_star_mul_self_eq_neg_one hν) h_rank

end NumberField.IsCMField
