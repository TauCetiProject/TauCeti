/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The sequence `(1 - t/n)ⁿ`

For real `t`, the sequence `(1 - t/n)ⁿ` increases in `n ≥ t` (`TauCeti.monotoneOn_one_sub_div_pow`)
and tends to `e⁻ᵗ`, so `1 - (1 - t/n)ⁿ` tends to `1 - e⁻ᵗ`
(`TauCeti.tendsto_one_sub_one_sub_div_pow`). Mathlib's `Real.one_sub_div_pow_le_exp_neg` bounds
`(1 - t/n)ⁿ` by `e⁻ᵗ` for `t ≤ n`. The monotonicity step `(1 - t/n)ⁿ ≤ (1 - t/(n + 1))ⁿ⁺¹` follows
from Bernoulli's inequality in the form `pow_add_mul_le_add_pow`.
-/

public section

open Filter Topology

namespace TauCeti

/-- For `t ≤ n`, `(1 - t/n)ⁿ ≤ (1 - t/(n + 1))ⁿ⁺¹`. -/
theorem one_sub_div_pow_le_succ {n : ℕ} {t : ℝ} (ht : t ≤ n) :
    (1 - t / n) ^ n ≤ (1 - t / (n + 1 : ℕ)) ^ (n + 1) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simpa using ht
  set x := 1 - t / n
  set y := 1 - t / (n + 1 : ℕ)
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht)
  have hy : 0 ≤ y := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (ht.trans (Nat.cast_le.mpr n.le_succ)))
  have h : x + ↑(n + 1) * (y - x) = 1 := by
    simp only [x, y, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hB := pow_add_mul_le_add_pow (b := y - x) hx (by linarith) (n + 1)
  calc
    x ^ n = x ^ n * (x + ↑(n + 1) * (y - x)) := by rw [h, mul_one]
    _ = x ^ (n + 1) + ↑(n + 1) * x ^ n * (y - x) := by ring
    _ ≤ y ^ (n + 1) := by simpa only [Nat.add_sub_cancel, add_sub_cancel] using hB

/-- The sequence `(1 - t/n)ⁿ` increases in `n ≥ t`. -/
theorem monotoneOn_one_sub_div_pow (t : ℝ) :
    MonotoneOn (fun n : ℕ ↦ (1 - t / n) ^ n) {n | t ≤ n} := by
  have h : {n : ℕ | t ≤ n} = Set.Ici ⌈t⌉₊ := by
    ext n
    simp [Nat.ceil_le]
  rw [h]
  exact monotoneOn_nat_Ici_of_le_succ fun _ hn ↦ one_sub_div_pow_le_succ (Nat.ceil_le.mp hn)

/-- The sequence `1 - (1 - t/n)ⁿ` tends to `1 - e⁻ᵗ`. For `t = 1` its terms are the probabilities
of drawing a fixed one of `n` indices at least once in `n` uniform draws. -/
theorem tendsto_one_sub_one_sub_div_pow (t : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - t / n) ^ n) atTop (𝓝 (1 - Real.exp (-t))) := by
  refine tendsto_const_nhds.sub ?_
  exact (Real.tendsto_one_add_div_pow_exp (-t)).congr fun _ ↦ by rw [neg_div, ← sub_eq_add_neg]

end TauCeti
