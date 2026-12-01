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
classes at a lower layer. The resulting logarithmic harmonic bound supplies the
cost of discarding these short orbits in a theta-chain loss estimate. The restriction
argument is the dyadic cyclotomic one (Washington, *Introduction to Cyclotomic Fields*,
Chapter 3).
-/

public section

open IntermediateField NumberField _root_.IsCyclotomicExtension.Rat

namespace TauCeti.IsCyclotomicExtension.Rat

variable {N : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [_root_.IsCyclotomicExtension {N} ℚ L]

/-- The logarithmic harmonic weight of a finite set of primes whose signed Frobenius orbit length
is not divisible by `2 ^ (k + 1)` (in particular, short orbits of length less than `2 ^ (k + 1)`)
is at most `log X (1 + log X) / 2^n`, if the host contains the real cyclotomic subfield of level
`2^(n+k+2)`. The sum applies to arbitrary subsets of the eligible primes up to `X`, so it does not
need a splitting or density assumption. -/
theorem sum_log_div_le_of_not_two_pow_dvd_orderOf_restrictNormal {n k : ℕ}
    (h : 2 ^ (n + k + 2) ∣ N) (E : IntermediateField ℚ L) [Normal ℚ E]
    (hE : realCyclotomicSubfield h ≤ E) {s : Finset ℕ} {X : ℝ} (hX : 1 ≤ X)
    (hs : ∀ p ∈ s, (p : ℝ) ≤ X ∧ ∃ hp : p.Coprime N, ¬ 2 ^ (k + 1) ∣
      orderOf (((galEquivZMod N L).symm (-ZMod.unitOfCoprime p hp)).restrictNormal E)) :
    ∑ p ∈ s, Real.log p / (p : ℝ) ≤ Real.log X * (1 + Real.log X) / (2 : ℝ) ^ n := by
  have hsum := sum_log_div_le_mul_harmonic_of_natCast_eq_one_or_neg_one
      (q := 2 ^ (n + 2)) fun p hp ↦ by
    obtain ⟨hpX, hcop, horder⟩ := hs p hp
    exact ⟨hpX,
      natCast_eq_one_or_neg_one_of_not_two_pow_dvd_orderOf_restrictNormal h hcop E hE horder⟩
  calc
    _ ≤ _ := hsum
    _ ≤ Real.log X * ((4 / (↑(2 ^ (n + 2) : ℕ) : ℝ)) * (1 + Real.log X)) := by
      gcongr
      · exact Real.log_nonneg hX
      · exact harmonic_floor_le_one_add_log X hX
    _ = _ := by push_cast; rw [pow_add]; ring

end TauCeti.IsCyclotomicExtension.Rat
