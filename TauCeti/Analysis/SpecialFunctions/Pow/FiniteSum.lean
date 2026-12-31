/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Power sums of bounded nonnegative values

For `1 ≤ q`, a finite family with `0 ≤ a j ≤ B` satisfies
`∑ j ∈ T, a j ^ q ≤ B ^ (q - 1) * ∑ j ∈ T, a j`. Taking `B` to be the arithmetic mean of
larger coordinates gives the power-sum estimate for tails after retaining the largest entries.

For `q = 2` the file also proves **square-root lifting**, a separate estimate that bounds the `ℓ²`
norm linearly in the sum and the spread `M - m` of the values: if `s > 0`, the values lie in
`[m, M]` and are nonnegative, and `m ≤ 0` unless there are at least `s` of them, then
`√(∑ j ∈ T, a j ^ 2) ≤ (∑ j ∈ T, a j) / √s + √s (M - m) / 4`
(`Finset.sqrt_sum_sq_le_sum_div_sqrt_add`). For a nonincreasing nonnegative sequence
`a₀ ≥ ⋯ ≥ aₙ ≥ 0` this reads `√(∑ aᵢ²) ≤ (∑ aᵢ) / √(n + 1) + √(n + 1) (a₀ - aₙ) / 4`
(`Antitone.sqrt_sum_sq_le`). It bounds the `ℓ²` norm of a block of a sorted vector by the `ℓ¹`
norm of the block and the spread of its entries, which is how the restricted isometry property
yields the null space property in compressed sensing.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, Lemma 6.14 (p. 144).

`Finset.sqrt_sum_sq_le_sum_div_sqrt_add` is adapted from `sqrt_sum_sq_le_sum_div_sqrt_add` in
`CKSD/Nonparametric/SparseRecovery/Nullspace.lean` of the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), with weaker hypotheses: the number of values may differ
from `s` when `m ≤ 0`.
-/

public section

namespace Finset

/-- For `1 ≤ q`, the sum of `q`-th powers of nonnegative values bounded by `B` is at most
`B ^ (q - 1)` times their sum. -/
theorem sum_rpow_le_rpow_mul_sum {ι : Type*} (T : Finset ι) (a : ι → ℝ)
    {q B : ℝ} (hq : 1 ≤ q) (ha : ∀ j ∈ T, 0 ≤ a j ∧ a j ≤ B) :
    ∑ j ∈ T, a j ^ q ≤ B ^ (q - 1) * ∑ j ∈ T, a j := by
  calc ∑ j ∈ T, a j ^ q = ∑ j ∈ T, a j ^ (q - 1) * a j :=
        sum_congr rfl fun j hj ↦
          Real.rpow_eq_rpow_sub_one_mul (ha j hj).1 (ne_of_gt (zero_lt_one.trans_le hq))
    _ ≤ ∑ j ∈ T, B ^ (q - 1) * a j :=
        sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (ha j hj).1 (ha j hj).2 (by linarith)) (ha j hj).1
    _ = _ := (mul_sum T _ _).symm

/-- **Square-root lifting** (Foucart–Rauhut, Lemma 6.14). For `s > 0`, if the values `a j`,
`j ∈ T`, are nonnegative and lie in `[m, M]`, and `m ≤ 0` unless `T` has at least `s` elements,
then `√(∑ j ∈ T, a j ^ 2) ≤ (∑ j ∈ T, a j) / √s + √s (M - m) / 4`. -/
theorem sqrt_sum_sq_le_sum_div_sqrt_add {ι : Type*} (T : Finset ι) (a : ι → ℝ) {s : ℕ}
    (hs : 0 < s) {m M : ℝ} (hmM : m ≤ M) (h0 : ∀ j ∈ T, 0 ≤ a j)
    (ha : ∀ j ∈ T, m ≤ a j ∧ a j ≤ M) (hfull : #T < s → m ≤ 0) :
    √(∑ j ∈ T, a j ^ 2) ≤ (∑ j ∈ T, a j) / √(s : ℝ) + √(s : ℝ) / 4 * (M - m) := by
  set q := √(s : ℝ)
  have hq : 0 < q := Real.sqrt_pos.2 (Nat.cast_pos.2 hs)
  have hq2 : q ^ 2 = s := Real.sq_sqrt (Nat.cast_nonneg _)
  rcases T.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp only [sum_empty, Real.sqrt_zero, zero_div, zero_add]
    exact mul_nonneg (div_nonneg hq.le zero_le_four) (sub_nonneg.2 hmM)
  -- Work with `m' = max m 0`, which is still a lower bound of the values on `T`.
  set m' := max m 0
  have hM : m' ≤ M := max_le hmM ((h0 j₀ hj₀).trans (ha j₀ hj₀).2)
  set S := ∑ j ∈ T, a j with hS_def
  -- `∑_T (M - a j) (a j - m') ≥ 0` and `#T M m' ≥ s M m'` give `∑_T a j ² ≤ (M + m') S - s M m'`.
  have h1 : ∑ j ∈ T, a j ^ 2 ≤ (M + m') * S - #T * (M * m') := by
    have h := sum_nonneg fun j hj ↦ mul_nonneg (sub_nonneg.2 (ha j hj).2)
      (sub_nonneg.2 (max_le (ha j hj).1 (h0 j hj)))
    have e : ∑ j ∈ T, (M - a j) * (a j - m') =
        (M + m') * S - ∑ j ∈ T, a j ^ 2 - #T * (M * m') := by
      calc
        _ = ∑ j ∈ T, ((M + m') * a j - a j ^ 2 - M * m') :=
          sum_congr rfl fun j _ ↦ by ring
        _ = _ := by
          simp only [hS_def, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
          ring
    linarith
  have h2 : (s : ℝ) * (M * m') ≤ #T * (M * m') := by
    rcases lt_or_ge #T s with h | h
    · rw [show m' = 0 from max_eq_right (hfull h)]; simp
    · have : 0 ≤ M * m' := mul_nonneg (le_max_right _ _ |>.trans hM) (le_max_right _ _)
      gcongr
  -- The right side minus `(M + m') S - s M m'` is a square plus `s m' (M - m') / 2 ≥ 0`.
  have hsq : ∑ j ∈ T, a j ^ 2 ≤ (S / q + q / 4 * (M - m')) ^ 2 := by
    have e : (S / q + q / 4 * (M - m')) ^ 2 - ((M + m') * S - s * (M * m')) =
        (S / q - q * m' - q * (M - m') / 4) ^ 2 + s * m' * (M - m') / 2 := by
      rw [← hq2]; field_simp; ring
    nlinarith [sq_nonneg (S / q - q * m' - q * (M - m') / 4),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) (le_max_right m 0))
        (sub_nonneg.2 hM)]
  have hS : 0 ≤ S := sum_nonneg h0
  refine (Real.sqrt_le_left (by positivity) |>.mpr hsq).trans ?_
  gcongr
  exact le_max_left _ _

end Finset

/-- **Square-root lifting for nonincreasing sequences** (Foucart–Rauhut, Lemma 6.14). If
`a₀ ≥ a₁ ≥ ⋯ ≥ aₙ ≥ 0`, then `√(∑ aᵢ²) ≤ (∑ aᵢ) / √(n + 1) + √(n + 1) (a₀ - aₙ) / 4`. -/
theorem Antitone.sqrt_sum_sq_le {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : Antitone a)
    (hlast : 0 ≤ a (Fin.last n)) :
    √(∑ i, a i ^ 2) ≤
      (∑ i, a i) / √((n : ℝ) + 1) + √((n : ℝ) + 1) / 4 * (a 0 - a (Fin.last n)) := by
  have h := Finset.univ.sqrt_sum_sq_le_sum_div_sqrt_add a (Nat.add_one_pos n)
    (ha (Fin.zero_le _)) (fun i _ ↦ hlast.trans (ha (Fin.le_last i)))
    (fun i _ ↦ ⟨ha (Fin.le_last i), ha (Fin.zero_le i)⟩) (by simp)
  rwa [Nat.cast_add_one] at h
