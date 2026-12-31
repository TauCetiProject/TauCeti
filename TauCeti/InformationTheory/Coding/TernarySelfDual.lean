/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.MacWilliams.Basic
public import TauCeti.InformationTheory.Coding.Weight.Divisibility

/-!
# Self-dual ternary codes of length twelve

The weights of a Euclidean self-dual ternary code are divisible by three. In length twelve this
leaves the weights `0`, `3`, `6`, `9` and `12`, and the MacWilliams identity determines the weight
distribution from the number of words of weight three. That number is `0` for the extended ternary
Golay code and `24` for the direct sum of three tetracodes.

The reference is Huffman and Pless, *Fundamentals of Error-Correcting Codes* (2003), Chapter 9.
-/

public section

namespace Submodule

variable {ι : Type*} [Fintype ι] {C : Submodule (ZMod 3) (ι → ZMod 3)}

/-- The weight distribution `A` of a Euclidean self-dual ternary code of length twelve is determined
by its number `A 3` of words of weight three: `A 0 = 1`, `A 6 = 264 - 3 * A 3`,
`A 9 = 440 + 3 * A 3`, `A 12 = 24 - A 3`, and `A w = 0` for `w ∉ {0, 3, 6, 9, 12}`. The values are
in `ℤ`, where the subtractions are not truncated. -/
theorem IsSelfDual.weightDistribution_ternary_of_card_eq_twelve (hC : C.IsSelfDual)
    (hcard : Fintype.card ι = 12) (w : ℕ) :
    ((C : Set (ι → ZMod 3)).weightDistribution w : ℤ) =
      if w = 0 then 1 else
      if w = 3 then ((C : Set (ι → ZMod 3)).weightDistribution 3 : ℤ) else
      if w = 6 then 264 - 3 * (C : Set (ι → ZMod 3)).weightDistribution 3 else
      if w = 9 then 440 + 3 * (C : Set (ι → ZMod 3)).weightDistribution 3 else
      if w = 12 then 24 - (C : Set (ι → ZMod 3)).weightDistribution 3 else 0 := by
  have hzero (w : ℕ) (hw : ¬ 3 ∣ w) :=
    hC.isSelfOrthogonal.weightDistribution_eq_zero_of_not_three_dvd hw
  by_cases hw : ¬ 3 ∣ w
  · rw [hzero w hw]
    split_ifs <;> omega
  obtain hw12 | hw12 := lt_or_ge 12 w
  · rw [Set.weightDistribution_eq_zero_of_card_lt (hcard ▸ hw12)]
    split_ifs <;> omega
  have h0 := Set.weightDistribution_zero C.zero_mem
  set A := (C : Set (ι → ZMod 3)).weightDistribution with hA
  -- The MacWilliams identity, evaluated at integers.
  have hmac (x y : ℤ) :
      729 * (x ^ 12 + A 3 * x ^ 9 * y ^ 3 + A 6 * x ^ 6 * y ^ 6 + A 9 * x ^ 3 * y ^ 9 +
          A 12 * y ^ 12) =
        (x + 2 * y) ^ 12 + A 3 * (x + 2 * y) ^ 9 * (x - y) ^ 3 +
          A 6 * (x + 2 * y) ^ 6 * (x - y) ^ 6 + A 9 * (x + 2 * y) ^ 3 * (x - y) ^ 9 +
          A 12 * (x - y) ^ 12 := by
    have hq : ((3 : ℕ) : ℤ) - 1 = 2 := by norm_num
    simpa [hC.natCard_eq, Set.weightEnumerator_def, hcard, Finset.sum_range_succ, ← hA, hzero, h0,
      hq] using TauCeti.aeval_macWilliams_identity (natCard_mul_weightEnumerator_of_isSelfDual C hC)
        x y
  -- Three points give three linear equations for `A 6`, `A 9` and `A 12`.
  have h₁ := hmac 1 0
  have h₂ := hmac 0 1
  have h₃ := hmac 1 (-1)
  have h6 : (A 6 : ℤ) = 264 - 3 * A 3 := by linarith only [h₁, h₂, h₃]
  have h9 : (A 9 : ℤ) = 440 + 3 * A 3 := by linarith only [h₁, h₂, h₃]
  have h12 : (A 12 : ℤ) = 24 - A 3 := by linarith only [h₁, h6, h9]
  obtain ⟨k, rfl⟩ := not_not.mp hw
  have hk : k ≤ 4 := by omega
  interval_cases k <;> simp [h0, h6, h9, h12]

end Submodule
