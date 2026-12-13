/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.Data.Int.Divisibility
import TauCeti.FieldTheory.Minpoly

/-!
# Vanishing of integral elements from ideal contractions

`IsIntegral.eq_zero_of_infinite_ideal_contractions_le_span` detects zero for elements integral
over `ℤ` in a ring without zero divisors, using ideal contractions contained in `(p)` for
infinitely many natural numbers `p`.
-/

public section

/-- An element integral over `ℤ` in a ring without zero divisors is zero if,
for infinitely many natural numbers `p`, it belongs to an ideal whose contraction to `ℤ` is
contained in `(p)`. -/
theorem IsIntegral.eq_zero_of_infinite_ideal_contractions_le_span {A : Type*}
    [CommRing A] [NoZeroDivisors A] {x : A} (hx : IsIntegral ℤ x) {s : Set ℕ} (hs : s.Infinite)
    (h : ∀ p ∈ s, ∃ I : Ideal A, x ∈ I ∧ I.under ℤ ≤ Ideal.span {(p : ℤ)}) : x = 0 := by
  have hdvd (p : ℕ) (hp : p ∈ s) : (p : ℤ) ∣ (minpoly ℤ x).coeff 0 := by
    obtain ⟨I, hxI, hI⟩ := h p hp
    have hmem : (minpoly ℤ x).coeff 0 ∈ I.under ℤ :=
      Ideal.coeff_zero_mem_comap_of_root_mem hxI (minpoly.aeval ℤ x)
    exact Ideal.mem_span_singleton.mp (hI hmem)
  have hc : (minpoly ℤ x).coeff 0 = 0 :=
    Int.eq_zero_of_infinite_dvd ((minpoly ℤ x).coeff 0) hs hdvd
  by_contra hne
  exact minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors hx (mem_nonZeroDivisors_of_ne_zero hne) hc
