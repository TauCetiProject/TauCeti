/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.NumberField.Cyclotomic.RealSubfield
import TauCeti.NumberTheory.Chebyshev.ProgressionTail

/-!
# The cubic prime sum for odd conjugate type

The odd conjugate term of the type-prime cost in GluedTargetAndDivisionInequality §8.23(a)
contains a sum of `log p / p³` over primes where signed Frobenius has odd order. In a host
containing the real dyadic layer, these primes lie in two sign classes. The progression-tail
estimate then absorbs the size factor `k` as soon as `k ≤ (2 ^ n) ^ (5 / 2)`.
-/

public section

open _root_.IsCyclotomicExtension.Rat

namespace TauCeti.IsCyclotomicExtension.Rat

/-- The cubic sum over primes whose signed Frobenius on `E` has odd order absorbs the type-prime
size factor `k`. The finite set may include any subset of such primes and has no upper cutoff.
The sign condition uses the real subfield at level `2 ^ (n + 2)` contained in `E`. -/
theorem mul_sum_log_div_cube_le_of_odd_orderOf_restrictNormal
    {N n : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
    [_root_.IsCyclotomicExtension {N} ℚ L] (h : 2 ^ (n + 2) ∣ N)
    (E : IntermediateField ℚ L) [Normal ℚ E] (hE : realCyclotomicSubfield h ≤ E)
    (s : Finset ℕ) (hp : ∀ p ∈ s, p.Coprime N)
    (hodd : ∀ p (hps : p ∈ s), Odd (orderOf
      (((galEquivZMod N L).symm (-ZMod.unitOfCoprime p (hp p hps))).restrictNormal E)))
    {k : ℝ} (hk : k ≤ (2 ^ n : ℝ) ^ (5 / 2 : ℝ)) :
    k * (∑ p ∈ s, Real.log p / (p : ℝ) ^ 3) ≤ 2 := by
  refine TauCeti.mul_sum_log_div_cube_le_of_natCast_eq_one_or_eq_neg_one (t := 2 ^ n) ?_ ?_
  · intro p hps
    rw [show 4 * 2 ^ n = 2 ^ (n + 2) by rw [pow_add, Nat.mul_comm 4]; rfl]
    exact natCast_eq_one_or_neg_one_of_odd_orderOf_restrictNormal h (hp p hps) E hE (hodd p hps)
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using hk

end TauCeti.IsCyclotomicExtension.Rat
