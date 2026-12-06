/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over

import TauCeti.FieldTheory.Minpoly.IdealContraction

/-!
# Vanishing of algebraic integers from ideal contractions

`NumberField.RingOfIntegers.eq_zero_of_infinite_ideal_contractions_le_span` shows that an
algebraic integer lying in a prime ideal over each of infinitely many rational primes is zero.
More generally, neither the natural numbers nor the ideals need be prime: the contractions
only need to lie in the corresponding principal ideals of `ℤ`.
-/

public section

namespace NumberField.RingOfIntegers

/-- An algebraic integer is zero if, for infinitely many natural numbers `p`, it belongs to
an ideal whose contraction to `ℤ` is contained in `(p)`. -/
theorem eq_zero_of_infinite_ideal_contractions_le_span {K : Type*} [Field K]
    {x : 𝓞 K} {s : Set ℕ} (hs : s.Infinite)
    (h : ∀ p ∈ s, ∃ I : Ideal (𝓞 K), x ∈ I ∧ I.under ℤ ≤ Ideal.span {(p : ℤ)}) : x = 0 :=
  x.isIntegral.eq_zero_of_infinite_ideal_contractions_le_span hs h

end NumberField.RingOfIntegers
