/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Fib.Zeckendorf
public import TauCeti.Dynamics.Rotation.ThreeGap.ContFract
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio

/-!
# The gaps of the golden rotation

For the golden ratio `φ` every partial quotient is `1`, the convergent denominators are the
Fibonacci numbers `qₖ = Fₖ₊₁` and the signed errors are `eₖ = -ψ ^ (k + 1)`, so that
`|eₖ| = φ |eₖ₊₁|`. For `qₖ₊₁ < N ≤ qₖ₊₂` the integer `m = (N - 1 - qₖ) / qₖ₊₁` of
`TauCeti.Rotation.gaps_toFinset_subset_of_convDen_lt` vanishes, because `qₖ₊₂ = qₖ₊₁ + qₖ`, so
the gaps are among `|eₖ₊₁|`, `|eₖ| = φ |eₖ₊₁|` and `|eₖ| + |eₖ₊₁| = φ ^ 2 |eₖ₊₁|`. Hence any two
gaps differ by a factor of at most `φ ^ 2`.

## Main statements

* `TauCeti.Rotation.gaps_goldenRatio_le_sq_mul`: every gap of the first `N` points of the
  golden rotation is at most `φ ^ 2` times every other gap.
-/

public section

open scoped goldenRatio
open Real

namespace TauCeti

namespace Rotation

/-- **The gaps of the golden rotation.** Every gap between the points `Int.fract (n * φ)`,
`n < N`, is at most `φ ^ 2` times every other gap. -/
theorem gaps_goldenRatio_le_sq_mul (N : ℕ) :
    ∀ s ∈ gaps φ N, ∀ t ∈ gaps φ N, s ≤ φ ^ 2 * t := by
  intro s hs t ht
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
    · simp [gaps_zero] at hs
    · rw [gaps_one, Multiset.mem_singleton] at hs ht
      subst hs ht
      nlinarith [one_lt_goldenRatio]
  -- Locate `N` between two consecutive convergent denominators (Fibonacci numbers):
  -- `Nat.greatestFib (N - 1) = k + 2` gives `fib (k + 2) < N ≤ fib (k + 3)`.
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le'
    (Nat.le_greatestFib.2 (by rw [Nat.fib_two]; omega) : 2 ≤ Nat.greatestFib (N - 1))
  have hlo : Real.convDen φ (k + 1) < N := by
    have h : Nat.fib (k + 1 + 1) ≤ N - 1 := by
      rw [← hk]
      exact Nat.fib_greatestFib_le (N - 1)
    rw [Real.convDen_goldenRatio]
    omega
  have hup : N ≤ Real.convDen φ (k + 2) := by
    have h := Nat.lt_fib_greatestFib_add_one (N - 1)
    rw [hk] at h
    rw [Real.convDen_goldenRatio]
    omega
  -- The integer `m` vanishes, since `qₖ₊₂ = qₖ₊₁ + qₖ`.
  have hm : (N - 1 - Real.convDen φ k) / Real.convDen φ (k + 1) = 0 := by
    apply Nat.div_eq_of_lt
    have h3 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := Nat.fib_add_two
    have h4 : 0 < Nat.fib (k + 1 + 1) := Nat.fib_pos.2 (by omega)
    simp only [Real.convDen_goldenRatio] at hup ⊢
    omega
  have hsub := gaps_toFinset_subset_of_convDen_lt hlo hup
  rw [hm, Nat.cast_zero, zero_mul, sub_zero,
    Real.abs_convErr_goldenRatio_eq_goldenRatio_mul k] at hsub
  have hs' := hsub (Multiset.mem_toFinset.2 hs)
  have ht' := hsub (Multiset.mem_toFinset.2 ht)
  set e := |Real.convErr φ (k + 1)|
  have he : 0 ≤ e := abs_nonneg _
  have hφ := one_lt_goldenRatio
  have hsq : φ ^ 2 = φ + 1 := goldenRatio_sq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs' ht'
  have h2 : φ * (φ * e) = φ * e + e := by rw [← mul_assoc, ← sq, hsq, add_one_mul]
  rw [hsq]
  rcases hs' with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
    nlinarith [le_mul_of_one_le_left he hφ.le]

end Rotation

end TauCeti
