/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm
import TauCeti.LinearAlgebra.Matrix.IsotropicFrame.Shear

/-!
# Integral isotropic frames over the finite adeles of a CM field

Let `E` be a CM field with integral finite adeles `Ô`. If `E` contains a primitive fourth and a
primitive seventh root of unity, then `-1 = conj ν · ν` for a unit `ν` of `Ô`
(`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`), and `2 |n| ≤ |m|` gives an `m × n`
matrix `x` over `Ô` with `x* x = 0`, `n` of whose rows form the identity matrix: an isotropic frame
over `Ô` (`NumberField.IsCMField.exists_integral_isotropic_frame`).

## Main results

* `NumberField.IsCMField.exists_integral_isotropic_frame`: an isotropic frame over `Ô`.

## Attribution

Adapted from `New.SiegelWeil.exists_integral_isotropic_frame` in
`src/Lib/SiegelWeil/RallisInner/Doubling.lean`,
of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6`, which descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **An integral isotropic frame.** If `E` contains a primitive fourth and a primitive seventh
root of unity and `2 |n| ≤ |m|`, there is an `m × n` matrix `x` over the integral finite adeles `Ô`
with `x* x = 0`, some `n` of whose rows form the identity matrix. -/
theorem exists_integral_isotropic_frame {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (h_rank : 2 * Fintype.card n ≤ Fintype.card m) :
    ∃ x : Matrix m n 𝔸ᶠ[E], (∀ i j, x i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E) ∧
      xᴴ * x = 0 ∧ ∃ u : n ↪ m, ∀ i, x (u i) = Pi.single i 1 := by
  obtain ⟨ν, hν⟩ := exists_star_mul_self_eq_neg_one h₄ h₇
  obtain ⟨x, hx, hx_iso, hu⟩ :=
    TauCeti.exists_isotropic_frame (coe_star_mul_self_eq_neg_one hν) h_rank
  refine ⟨x, fun i j ↦ ?_, hx_iso, hu⟩
  rcases hx i j with h | h | h <;> rw [h]
  exacts [zero_mem _, one_mem _, (ν : FiniteAdeleRing.integralAdeles (𝓞 E) E).property]

end NumberField.IsCMField
