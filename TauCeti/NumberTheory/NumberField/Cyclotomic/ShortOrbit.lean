/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
import TauCeti.NumberTheory.Harmonic.Progressions

/-!
# Logarithmic prime weight of short signed Frobenius orbits

When a cyclotomic subextension contains the real part of a large dyadic layer,
short signed Frobenius orbits restrict the eligible primes to two sparse residue
classes at a lower layer. Summing `log p / p` over these classes bounds the
cost of discarding the short orbits in a theta-chain loss estimate. The restriction
argument is the dyadic cyclotomic one (Washington, *Introduction to Cyclotomic Fields*,
Chapter 3).

The estimate needs only the two sign classes modulo `2 ^ (n + 2)`
(`sum_log_div_le_of_natCast_eq_one_or_neg_one_two_pow`), so it applies to any family of
discarded primes that are `±1` at that level.

This adapts the formalization by @sqrt-of-2 in
https://github.com/TauCetiProject/TauCeti/pull/48077: the finite estimate
`sum_log_div_le_of_not_two_pow_dvd_orderOf_cyclotomicArtin` here, the dyadic sign-power
criterion in `TauCeti.Data.ZMod.DyadicOrder`, the restriction argument for signed Artin orders
in `TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield`, and the sign-class sum bounds in
`TauCeti.NumberTheory.Harmonic.Progressions`.
-/

public section

open IntermediateField NumberField _root_.IsCyclotomicExtension.Rat

namespace TauCeti

/-- The `log p / p` sum over a finite set whose elements `p ≥ 2` are at most `X` and congruent to
`±1` modulo `2 ^ (n + 2)` is at most `log X * (1 + log X) / 2 ^ n`. -/
theorem sum_log_div_le_of_natCast_eq_one_or_neg_one_two_pow {n : ℕ} {s : Finset ℕ} {X : ℝ}
    (hX : 1 ≤ X) (hs : ∀ p ∈ s, 2 ≤ p → (p : ℝ) ≤ X ∧
      ((p : ZMod (2 ^ (n + 2))) = 1 ∨ (p : ZMod (2 ^ (n + 2))) = -1)) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log X * (1 + Real.log X) / (2 : ℝ) ^ n := by
  calc
    _ ≤ _ := sum_log_div_le_mul_harmonic_of_natCast_eq_one_or_neg_one hs
    _ ≤ Real.log X * ((4 / (↑(2 ^ (n + 2) : ℕ) : ℝ)) * (1 + Real.log X)) := by
      gcongr
      · exact Real.log_nonneg hX
      · exact harmonic_floor_le_one_add_log X hX
    _ = _ := by push_cast; rw [pow_add]; ring

end TauCeti

namespace TauCeti.IsCyclotomicExtension.Rat

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [_root_.IsCyclotomicExtension {N} ℚ L]

/-- Let `E` contain the real cyclotomic subfield of level `2 ^ (n + k + 2)`. Consider a finite
set whose elements `p ≥ 2` are at most `X`, coprime to `N`, and have signed Artin order on `E` not
divisible by `2 ^ (k + 1)` (for instance, short orbits of length less than `2 ^ (k + 1)`). Its
`log p / p` sum is at most `log X * (1 + log X) / 2 ^ n`. -/
theorem sum_log_div_le_of_not_two_pow_dvd_orderOf_cyclotomicArtin {n k : ℕ}
    (h : 2 ^ (n + k + 2) ∣ N) (E : IntermediateField ℚ L) (hE : realCyclotomicSubfield h ≤ E)
    {s : Finset ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hs : ∀ p ∈ s, 2 ≤ p → (p : ℝ) ≤ X ∧ ∃ hp : p.Coprime N,
      ¬ 2 ^ (k + 1) ∣ orderOf (E.cyclotomicArtin N (-ZMod.unitOfCoprime p hp))) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log X * (1 + Real.log X) / (2 : ℝ) ^ n :=
  sum_log_div_le_of_natCast_eq_one_or_neg_one_two_pow hX fun p hp hp₂ ↦ by
    obtain ⟨hpX, hcop, horder⟩ := hs p hp hp₂
    exact ⟨hpX,
      natCast_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_cyclotomicArtin h hcop E hE horder⟩

end TauCeti.IsCyclotomicExtension.Rat
