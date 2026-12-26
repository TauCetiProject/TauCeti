/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.MarkovChain.Separation
public import TauCeti.Probability.RiffleShuffle.Basic
import TauCeti.Combinatorics.Enumerative.Eulerian
import TauCeti.Data.Nat.Factorial.BigOperators
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.RiffleShuffle.BayerDiaconis

/-!
# Separation and total variation of riffle shuffles

For `q ≥ 1`, the `q`-shuffle of `n` cards gives every permutation at least the mass
`∏_{i < n} (1 - i / q) / n!`, and the reversal `Fin.revPerm` exactly this mass. The product is the
probability that a uniformly random word of length `n` on `q` letters has distinct letters, so it
vanishes for `q < n`. Since `k` successive `q`-shuffles are one `q ^ k`-shuffle, the separation
distance of the shuffling walk from the uniform law after `k` steps is exactly
`1 - ∏_{i < n} (1 - i / q ^ k)`. Half of Mathlib's total variation distance is at most the
separation distance, and hence at most `n (n - 1) / (2 q ^ k)`.

## Main results

* `TauCeti.Probability.prod_one_sub_div_le_factorial_mul_riffleShuffle_real_singleton`: the lower
  bound for the mass of a permutation under a `q`-shuffle.
* `TauCeti.Probability.factorial_mul_riffleShuffle_real_singleton_revPerm`: equality at the
  reversal.
* `TauCeti.Probability.tvDist_riffleShuffle_uniformOn_div_two_le`: the `q`-shuffle is within
  `n (n - 1) / (2 q)` of the uniform law.
* `TauCeti.Probability.mconvolutionPower_riffleShuffle_bounds`: the same three statements after
  `k` shuffles.
* `TauCeti.Probability.sepDist_multiplicativeWalk_riffleShuffle`: the separation distance after `k`
  shuffles.

## References

* D. Bayer and P. Diaconis, *Trailing the dovetail shuffle to its lair*, Annals of Applied
  Probability 2 (1992), 294–313.
* J. Fulman, *The combinatorics of biased riffle shuffles*, arXiv:math/9712240v1;
  Combinatorica 18 (1998), 173–184, Theorem 1, for the total variation bound.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.Probability

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
  [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- For `q ≥ 1`, the `q`-shuffle of `n` cards gives every permutation at least the mass
`∏_{i < n} (1 - i / q) / n!`, with equality at the reversal
(`factorial_mul_riffleShuffle_real_singleton_revPerm`). -/
theorem prod_one_sub_div_le_factorial_mul_riffleShuffle_real_singleton {q : ℕ} (hq : q ≠ 0)
    (w : Equiv.Perm (Fin n)) :
    ∏ i ∈ range n, (1 - (i : ℝ) / q) ≤ n.factorial * (riffleShuffle q n).real {w} := by
  -- The mass decreases with the number of descents of `w⁻¹`, which is at most `n - 1`.
  have hchoose : q.choose n ≤ (q + n - 1 - w⁻¹.descentCount).choose n := by
    have hd := Equiv.Perm.descentCount_le w⁻¹
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · exact Nat.choose_le_choose n (by omega)
  rw [← Nat.cast_descFactorial_div_pow (Nat.cast_ne_zero.2 hq),
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_assoc,
    riffleShuffle_real_singleton, Equiv.Perm.card_descentSet]
  gcongr n.factorial * (?_ / _)
  exact_mod_cast hchoose

/-- For `q ≥ 1`, the `q`-shuffle of `n` cards gives the reversal of the deck exactly the mass
`∏_{i < n} (1 - i / q) / n!`, the least mass of any permutation. -/
theorem factorial_mul_riffleShuffle_real_singleton_revPerm {q : ℕ} (hq : q ≠ 0) :
    n.factorial * (riffleShuffle q n).real {Fin.revPerm} = ∏ i ∈ range n, (1 - (i : ℝ) / q) := by
  -- The reversal is its own inverse and has `n - 1` descents.
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_right Fin.revPerm_mul_self
  have hd : (Fin.revPerm : Equiv.Perm (Fin n)).descentCount = n - 1 := by
    simpa using Equiv.Perm.descentCount_revPerm_mul (1 : Equiv.Perm (Fin n))
  have hchoose : (q + n - 1 - (n - 1)).choose n = q.choose n := by
    cases n <;> simp
  rw [riffleShuffle_real_singleton, hinv, Equiv.Perm.card_descentSet, hd, hchoose,
    ← Nat.cast_descFactorial_div_pow (Nat.cast_ne_zero.2 hq),
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_assoc]

/-- For `q ≥ 1`, half of Mathlib's total variation distance from the `q`-shuffle of `n` cards to
the uniform law is at most `n (n - 1) / (2 q)`. -/
theorem tvDist_riffleShuffle_uniformOn_div_two_le {q : ℕ} (hq : q ≠ 0) :
    tvDist (riffleShuffle q n) (uniformOn Set.univ) / 2 ≤ n * (n - 1) / (2 * q) := by
  have : NeZero q := ⟨hq⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  -- A random word of length `n` on `q` letters repeats a letter with probability at most
  -- `n (n - 1) / (2 q)`.
  have hcoll : 1 - ∏ i ∈ range n, (1 - (i : ℝ) / q) ≤ n * (n - 1) / (2 * q) := by
    rw [← Nat.cast_descFactorial_div_pow hq'.ne']
    cases n with
    | zero => simp
    | succ m =>
      have h := Nat.cast_pow_succ_sub_descFactorial_succ_le (A := ℝ) q m
      rw [Nat.cast_choose_two] at h
      rw [one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by push_cast; ring
  refine (tvDist_div_two_le_of_forall_one_sub_mul_le fun w ↦ ?_).trans hcoll
  rw [sub_sub_cancel, uniformOn_univ_real_singleton, Fintype.card_perm, Fintype.card_fin,
    ← div_eq_mul_inv, div_le_iff₀' (by positivity)]
  exact prod_one_sub_div_le_factorial_mul_riffleShuffle_real_singleton hq w

/-- **Separation and total variation after `k` riffle shuffles.** For `q ≥ 1`, after `k`
successive `q`-shuffles of `n` cards every permutation has probability at least
`∏_{i < n} (1 - i / q ^ k) / n!`, the reversal has exactly this probability, and half of Mathlib's
total variation distance to the uniform law is at most `n (n - 1) / (2 q ^ k)`. -/
theorem mconvolutionPower_riffleShuffle_bounds {q : ℕ} (hq : q ≠ 0) (k : ℕ) :
    (∀ w, ∏ i ∈ range n, (1 - (i : ℝ) / (q : ℝ) ^ k) ≤
        n.factorial * ((riffleShuffle q n).mconvolutionPower k).real {w}) ∧
      n.factorial * ((riffleShuffle q n).mconvolutionPower k).real {Fin.revPerm} =
        ∏ i ∈ range n, (1 - (i : ℝ) / (q : ℝ) ^ k) ∧
      tvDist ((riffleShuffle q n).mconvolutionPower k) (uniformOn Set.univ) / 2 ≤
        n * (n - 1) / (2 * (q : ℝ) ^ k) := by
  have hqk : q ^ k ≠ 0 := pow_ne_zero k hq
  rw [mconvolutionPower_riffleShuffle, ← Nat.cast_pow]
  exact ⟨prod_one_sub_div_le_factorial_mul_riffleShuffle_real_singleton hqk,
    factorial_mul_riffleShuffle_real_singleton_revPerm hqk,
    tvDist_riffleShuffle_uniformOn_div_two_le hqk⟩

/-- For `q ≥ 1`, the separation distance from the uniform law of the walk that performs a
`q`-shuffle of `n` cards at each step is `1 - ∏_{i < n} (1 - i / q ^ k)` after `k` steps, from every
starting order. -/
theorem sepDist_multiplicativeWalk_riffleShuffle {q : ℕ} (hq : q ≠ 0) (x : Equiv.Perm (Fin n))
    (k : ℕ) :
    (Measure.multiplicativeWalk (riffleShuffle q n)).sepDist (uniformOn Set.univ) x k =
      1 - ∏ i ∈ range n, (1 - (i : ℝ) / (q : ℝ) ^ k) := by
  obtain ⟨hle, heq, -⟩ := mconvolutionPower_riffleShuffle_bounds (n := n) hq k
  -- The relative deficit at `y` is governed by the mass that `k` shuffles give to `x⁻¹ * y`.
  have hdef (y : Equiv.Perm (Fin n)) :
      1 - ((Measure.multiplicativeWalk (riffleShuffle q n) ^ k) x).real {y} /
          (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).real {y} =
        1 - n.factorial * ((riffleShuffle q n).mconvolutionPower k).real {x⁻¹ * y} := by
    rw [measureReal_def, Measure.multiplicativeWalk_pow_apply_singleton, ← measureReal_def,
      uniformOn_univ_real_singleton, Fintype.card_perm, Fintype.card_fin, div_inv_eq_mul, mul_comm]
  refine le_antisymm (Kernel.sepDist_le_iff.2 fun y ↦ ?_) ?_
  · rw [hdef]
    exact sub_le_sub_left (hle _) 1
  · refine Eq.trans_le ?_ (Kernel.one_sub_div_le_sepDist (x * Fin.revPerm))
    rw [hdef, inv_mul_cancel_left, heq]

end TauCeti.Probability
