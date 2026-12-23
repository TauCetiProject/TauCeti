/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Comparing real numbers and natural numbers up to a subexponential factor

If `mᴺ ≤ 2 ^ (f N) * nᴺ` for every `N`, where the exponents grow sublinearly, `f N / N → 0`,
then `m ≤ n`: a subexponential factor cannot make up for a larger base. This is how the
asymptotic preorder of a Strassen preorder is seen to order the natural numbers as `ℕ` does.
In particular a polynomial factor is subexponential: if `xᴺ ≤ C Nᵏ yᴺ` for all large `N` and
`0 ≤ y`, then `x ≤ y`. This is how a rank bound with a polynomial overhead, obtained for every
tensor power, is turned into a bound on an exponent.

## Main results

* `Real.le_of_forall_pow_le_two_pow_mul` and its natural number specialization
  `Nat.le_of_forall_pow_le_two_pow_mul` compare the bases of the powers.
* `Real.le_of_eventually_pow_le_mul_pow_mul_pow` compares the bases of the powers up to a
  polynomial factor.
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

/-- If `xᴺ ≤ C Nᵏ yᴺ` for all large `N`, with `0 ≤ y`, then `x ≤ y`: a polynomial factor cannot
make up for a larger base. -/
theorem Real.le_of_eventually_pow_le_mul_pow_mul_pow {x y C : ℝ} {k : ℕ} (hy : 0 ≤ y)
    (h : ∀ᶠ N : ℕ in atTop, x ^ N ≤ C * (N : ℝ) ^ k * y ^ N) : x ≤ y := by
  by_contra! hxy
  have hx : 0 < x := hy.trans_lt hxy
  -- `C Nᵏ (y / x)ᴺ` tends to `0`, so it is eventually below `1`.
  have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one k (div_nonneg hy hx.le)
    ((div_lt_one hx).2 hxy)).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨N, hN, hlt⟩ := (h.and (hlim.eventually (gt_mem_nhds one_pos))).exists
  have hxN : 0 < x ^ N := pow_pos hx N
  have heq : C * ((N : ℝ) ^ k * (y / x) ^ N) * x ^ N = C * (N : ℝ) ^ k * y ^ N := by
    rw [div_pow]
    field_simp
  linarith [mul_lt_of_lt_one_left hxN hlt]

namespace Nat

/-- If `mᴺ ≤ 2 ^ (f N) * nᴺ` for every `N`, with `f` sublinear, then `m ≤ n`. -/
theorem le_of_forall_pow_le_two_pow_mul {m n : ℕ} {f : ℕ → ℕ}
    (hf : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 0)) (h : ∀ N, m ^ N ≤ 2 ^ f N * n ^ N) :
    m ≤ n := by
  apply Nat.cast_le (α := ℝ) |>.mp
  exact Real.le_of_forall_pow_le_two_pow_mul hf fun N => by exact_mod_cast h N

end Nat
