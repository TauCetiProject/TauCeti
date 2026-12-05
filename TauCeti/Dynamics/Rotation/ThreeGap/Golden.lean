/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

* `TauCeti.Rotation.gaps_goldenRatio_le_sq_mul`: for `0 < N`, every gap of the first `N` points
  of the golden rotation is at most `φ ^ 2` times every other gap.
-/

public section

open scoped goldenRatio
open Real

namespace TauCeti

namespace Rotation

/-- The signed errors of the golden ratio satisfy `|eₖ| = φ |eₖ₊₁|`. -/
private theorem abs_convErr_goldenRatio_eq (k : ℕ) :
    |Real.convErr φ k| = φ * |Real.convErr φ (k + 1)| := by
  have h (n : ℕ) : |Real.convErr φ n| = (-ψ) ^ (n + 1) := by
    have := den_convergent_goldenRatio_mul_sub_num n
    rw [Real.convErr_def, Real.convNum_def, Real.convDen_def, this, abs_neg,
      abs_pow, abs_of_neg goldenConj_neg]
  have h1 : φ * -ψ = 1 := by linarith [goldenRatio_mul_goldenConj]
  rw [h, h, pow_succ' _ (k + 1), ← mul_assoc, h1, one_mul]

/-- **The gaps of the golden rotation.** For `0 < N`, every gap between the points
`Int.fract (n * φ)`, `n < N`, is at most `φ ^ 2` times every other gap. -/
theorem gaps_goldenRatio_le_sq_mul {N : ℕ} (hN : 0 < N) :
    ∀ s ∈ gaps φ N, ∀ t ∈ gaps φ N, s ≤ φ ^ 2 * t := by
  intro s hs t ht
  rcases Nat.lt_or_ge N 2 with hN2 | hN2
  · obtain rfl : N = 1 := by omega
    rw [gaps_one, Multiset.mem_singleton] at hs ht
    subst hs ht
    nlinarith [one_lt_goldenRatio]
  -- Locate `N` between two consecutive Fibonacci numbers.
  have hex : ∃ j, N ≤ Nat.fib (j + 1) := ⟨N + 1, Nat.fib_add_two_strictMono.id_le N⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 2 := by
    have h0 : Nat.find hex ≠ 0 := fun h => by
      have := Nat.find_spec hex; rw [h] at this; simp at this; omega
    have h1 : Nat.find hex ≠ 1 := fun h => by
      have := Nat.find_spec hex; rw [h] at this; simp at this; omega
    exact ⟨Nat.find hex - 2, by omega⟩
  have hup : N ≤ Real.convDen φ (k + 2) := by
    rw [Real.convDen_goldenRatio, ← hk]; exact Nat.find_spec hex
  have hlo : Real.convDen φ (k + 1) < N := by
    rw [Real.convDen_goldenRatio]
    exact not_le.1 (Nat.find_min hex (by omega : k + 1 < Nat.find hex))
  -- The integer `m` vanishes, since `qₖ₊₂ = qₖ₊₁ + qₖ`.
  have hm : (N - 1 - Real.convDen φ k) / Real.convDen φ (k + 1) = 0 := by
    apply Nat.div_eq_of_lt
    have h3 : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := Nat.fib_add_two
    have h4 : 0 < Nat.fib (k + 1 + 1) := Nat.fib_pos.2 (by omega)
    simp only [Real.convDen_goldenRatio] at hup ⊢
    omega
  have hsub := gaps_toFinset_subset_of_convDen_lt hlo hup
  rw [hm, Nat.cast_zero, zero_mul, sub_zero, abs_convErr_goldenRatio_eq k] at hsub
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
