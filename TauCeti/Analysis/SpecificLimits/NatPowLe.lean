/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Comparing real numbers and natural numbers up to a subexponential factor

If `mᴺ ≤ 2 ^ (f N) * nᴺ` for every `N`, where the exponents grow sublinearly, `f N / N → 0`,
then `m ≤ n`: a subexponential factor cannot make up for a larger base. This is how the
asymptotic preorder of a Strassen preorder is seen to order the natural numbers as `ℕ` does.

## Main results

* `Real.le_of_forall_pow_le_two_pow_mul` and its natural number specialization
  `Nat.le_of_forall_pow_le_two_pow_mul` compare the bases of the powers.
-/

public section

open Filter Topology

/-- If `xᴺ ≤ 2 ^ (f N) * yᴺ` for every `N`, with `f` sublinear, then `x ≤ y`. -/
theorem Real.le_of_forall_pow_le_two_pow_mul {x y : ℝ} {f : ℕ → ℕ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0)) (h : ∀ N, x ^ N ≤ 2 ^ f N * y ^ N) :
    x ≤ y := by
  rcases le_total y 0 with hy | hy
  · have h₁ := h 1
    rw [pow_one, pow_one] at h₁
    have h₂ : (1 : ℝ) ≤ 2 ^ f 1 := one_le_pow₀ one_le_two
    exact h₁.trans (by simpa using mul_le_mul_of_nonpos_right h₂ hy)
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((f n : ℝ) / n) * y)
      atTop (𝓝 y) := by
    simpa using ((Real.continuousAt_const_rpow (a := 2)).tendsto.comp hf).mul_const y
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num), div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast]
  exact h n

namespace Nat

/-- If `mᴺ ≤ 2 ^ (f N) * nᴺ` for every `N`, with `f` sublinear, then `m ≤ n`. -/
theorem le_of_forall_pow_le_two_pow_mul {m n : ℕ} {f : ℕ → ℕ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0)) (h : ∀ N, m ^ N ≤ 2 ^ f N * n ^ N) :
    m ≤ n := by
  apply Nat.cast_le (α := ℝ) |>.mp
  exact Real.le_of_forall_pow_le_two_pow_mul hf fun N => by exact_mod_cast h N

end Nat
