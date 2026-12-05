/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Absolute norms of principal ideals in CM fields

When an algebraic integer times its complex conjugate is a natural number, the absolute norm
of its principal ideal is that number raised to the number of infinite places.
-/

public section

open NumberField NumberField.IsCMField

namespace Ideal

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- If `δ * conj δ = N` in a CM field, the absolute norm of the ideal `(δ)` is `N` raised
to the number of infinite places. -/
theorem absNorm_span_singleton_of_mul_complexConj {δ : 𝓞 E} {N : ℕ}
    (hδ : (δ : E) * complexConj E (δ : E) = N) :
    absNorm (span {δ}) = N ^ Fintype.card (InfinitePlace E) := by
  have h (v : InfinitePlace E) : v (δ : E) ^ v.mult = (N : ℝ) := by
    calc
      v (δ : E) ^ v.mult = v ((δ : E) * complexConj E (δ : E)) := by
        rw [IsTotallyComplex.mult_eq, pow_two, map_mul, infinitePlace_complexConj]
      _ = (N : ℝ) := by rw [hδ, v.map_natCast]
  have heq := InfinitePlace.prod_eq_abs_norm (δ : E)
  simp only [h, Finset.prod_const, Finset.card_univ, ← Algebra.coe_norm_int] at heq
  rw [absNorm_span_singleton]
  rw [← Int.natCast_inj, Int.natCast_natAbs]
  exact_mod_cast heq.symm

end Ideal
