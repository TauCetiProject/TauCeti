/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Scaling

/-!
# Peetre's inequality for the Japanese bracket

The Japanese bracket `⟨x⟩ = (1 + ‖x‖ ^ 2) ^ (1 / 2)` is submultiplicative up to the factor `√2`:
since `‖x + y‖ ^ 2 ≤ 2 ‖x‖ ^ 2 + 2 ‖y‖ ^ 2`,

`1 + ‖x + y‖ ^ 2 ≤ 2 (1 + ‖x‖ ^ 2) (1 + ‖y‖ ^ 2)`.

Raising this to the power `s / 2` gives, for `s ≥ 0`, `⟨x + y⟩ ^ s ≤ 2 ^ (s / 2) ⟨x⟩ ^ s ⟨y⟩ ^ s`.
For `s < 0` the same bound for `-s`, applied to the decomposition `x = (x + y) + (-y)`, gives
`⟨x + y⟩ ^ s ≤ 2 ^ (-s / 2) ⟨x⟩ ^ s ⟨y⟩ ^ (-s)`. Both cases are **Peetre's inequality**

`⟨x + y⟩ ^ s ≤ 2 ^ (|s| / 2) ⟨x⟩ ^ s ⟨y⟩ ^ |s|`, for every real `s`.

It says that translating a frequency by `y` changes the weight `⟨ξ⟩ ^ s` of the Bessel-potential
space `H^s` by at most the factor `2 ^ (|s| / 2) ⟨y⟩ ^ |s|`. This is the estimate behind the
boundedness of multiplication by Schwartz functions on `H^s` for every real `s`, and behind the
commutator estimates of the pseudodifferential calculus.

The brackets are written out as `(1 + ‖x‖ ^ 2) ^ (s / 2)`, the weight of Mathlib's
`TemperedDistribution.besselPotential`.

## Main declarations

* `TauCeti.one_add_norm_add_sq_le`: `1 + ‖x + y‖ ^ 2 ≤ 2 (1 + ‖x‖ ^ 2) (1 + ‖y‖ ^ 2)`.
* `TauCeti.one_add_norm_add_sq_rpow_le_mul`: Peetre's inequality
  `⟨x + y⟩ ^ s ≤ 2 ^ (|s| / 2) ⟨x⟩ ^ s ⟨y⟩ ^ |s|`.
* `TauCeti.one_add_norm_sq_rpow_le_mul_sub`: the equivalent form
  `⟨x⟩ ^ s ≤ 2 ^ (|s| / 2) ⟨x - y⟩ ^ |s| ⟨y⟩ ^ s`.
* `TauCeti.one_add_norm_sq_rpow_le_of_mem_segment`: along a segment, `⟨ξ⟩ ≤ √2 (1 + ‖w‖) ⟨ξ - η⟩`
  for `w` between `ξ` and `η`.
* `TauCeti.one_add_norm_sq_rpow_mul_rpow_le_mul_sub_left`,
  `TauCeti.one_add_norm_sq_rpow_mul_rpow_le_mul_sub_right`: the two-weight forms
  `⟨x⟩ ^ r ⟨y⟩ ^ (-s) ≤ 2 ^ (|s| / 2) ⟨x - y⟩ ^ |s| ⟨x⟩ ^ (r - s)` and
  `⟨x⟩ ^ r ⟨y⟩ ^ (-s) ≤ 2 ^ (|r| / 2) ⟨x - y⟩ ^ |r| ⟨y⟩ ^ (r - s)`, which bound the Fourier
  kernel of an operator from `H^s` to `H^r` by a function of `x - y` times a weight of order
  `r - s` in either variable.
* `TauCeti.one_add_norm_sq_rpow_le_of_norm_sub_le_one`: for `‖x - y‖ ≤ 1`,
  `⟨x⟩ ^ s ≤ 2 ^ |s| ⟨y⟩ ^ s`.
* `TauCeti.one_add_norm_sq_le_four_mul_of_norm_sub_le`,
  `TauCeti.one_add_norm_sq_rpow_le_of_le_four_mul`: for `‖x - y‖ ≤ ⟨y⟩ / 2`, the squared brackets
  of `x` and `y` are within a factor `4` of each other, so `⟨x⟩ ^ s` and `⟨y⟩ ^ s` are within a
  factor `2 ^ |s|`; these are the balls of the Planck-scale localization of symbols.
* `TauCeti.one_add_norm_sq_rpow_le_of_norm_le_mul`: if `‖x‖ ≤ c ‖y‖` and `‖y‖ ≤ c ‖x‖` with
  `c ≥ 1`, then `⟨x⟩ ^ s ≤ c ^ |s| ⟨y⟩ ^ s`; in particular
  (`TauCeti.one_add_norm_sq_rpow_le_of_norm_eq_mul`) rescaling by `c ≥ 1` changes the weight
  `⟨x⟩ ^ s` by at most the factor `c ^ |s|`.
* `TauCeti.one_add_norm_smul_sq_rpow_le`: the same for the scalar multiple `c • x`,
  `⟨c • x⟩ ^ s ≤ c ^ |s| ⟨x⟩ ^ s`.
* `TauCeti.one_add_norm_smul_sq_rpow_le_max_mul`,
  `TauCeti.min_mul_one_add_norm_sq_rpow_le_one_add_norm_smul_sq_rpow`: the sharp form for every
  `c ≠ 0`, `min 1 (|c| ^ s) ⟨x⟩ ^ s ≤ ⟨c • x⟩ ^ s ≤ max 1 (|c| ^ s) ⟨x⟩ ^ s`.
* `TauCeti.one_add_norm_sq_rpow_le_mul_of_norm_le_mul`: if only `‖x‖ ≤ c ‖y‖`, then
  `⟨x⟩ ^ s ≤ (1 + c ^ 2) ^ (s / 2) ⟨y⟩ ^ s` for `s ≥ 0`; this compares `⟨A y⟩` with `⟨y⟩` for a
  continuous linear map `A`.
* `TauCeti.exists_one_add_norm_smul_sq_rpow_le`: rescaling by any `c ≠ 0` changes
  `(1 + ‖x‖ ^ 2) ^ r` by at most a constant factor.
* `TauCeti.one_add_norm_add_smul_sq_rpow_le`: Peetre's inequality for the shift `ξ + c • θ`
  with `c ≥ 1`, `⟨ξ + c • θ⟩ ^ s ≤ 2 ^ (|s| / 2) c ^ |s| ⟨ξ⟩ ^ s ⟨θ⟩ ^ |s|`.
* `TauCeti.one_add_norm_add_sq_rpow_le`: the subadditive form
  `⟨x + y⟩ ^ s ≤ 2 ^ s (⟨x⟩ ^ s + ⟨y⟩ ^ s)` for `s ≥ 0`, which splits the weight of a convolution
  between its two factors.
* `TauCeti.one_add_norm_sq_rpow_le_one_add_norm_pow`: `⟨x⟩ ^ N ≤ (1 + ‖x‖) ^ N` for natural `N`.
* `TauCeti.one_add_norm_sq_rpow_le_mul_one_add_norm_pow`: `⟨x⟩ ^ a ≤ ⟨x⟩ ^ b (1 + ‖x‖) ^ N` for
  `a ≤ b + N`.
* `TauCeti.one_add_norm_sq_rpow_add`: `⟨x⟩ ^ (s + t) = ⟨x⟩ ^ s ⟨x⟩ ^ t`.
* `TauCeti.one_add_norm_sq_rpow_le_one`: `⟨x⟩ ^ s ≤ 1` for `s ≤ 0`.
* `TauCeti.one_add_norm_sq_rpow_neg_mul_rpow`: `⟨x⟩ ^ (-s) ⟨x⟩ ^ s = 1`.
* `TauCeti.one_add_norm_sq_rpow_one_div_two_pow`: `⟨x⟩ ^ i = (1 + ‖x‖ ^ 2) ^ (i / 2)` for
  natural `i`.
* `TauCeti.one_add_norm_sq_rpow_le_of_mul_norm_le_norm_sub`: if `c ‖x‖ ≤ ‖x - y‖`, then
  `⟨y⟩ ^ s ≤ (c⁻¹ + 1) ^ |s| (1 + ‖x - y‖) ^ |s|`; this separates frequencies outside a cone
  from those inside it.
* `TauCeti.one_add_norm_sq_rpow_le_one_add_norm_pow_of_le`: `⟨x⟩ ^ s ≤ (1 + ‖x‖) ^ N` for real
  `s ≤ N`.
* `TauCeti.one_add_norm_sq_rpow_le_one_add_norm_rpow`: the bracket is at most the
  inhomogeneous norm, `⟨x⟩ ^ r ≤ (1 + ‖x‖) ^ r` for `r ≥ 0`.
* `TauCeti.one_add_norm_rpow_le_max_mul_one_add_norm_sq_rpow`,
  `TauCeti.min_mul_one_add_norm_sq_rpow_le_one_add_norm_rpow`: for every real `s` the
  inhomogeneous weight and the bracket are comparable with the sharp constants,
  `min 1 (2 ^ (s / 2)) ⟨x⟩ ^ s ≤ (1 + ‖x‖) ^ s ≤ max 1 (2 ^ (s / 2)) ⟨x⟩ ^ s`.
* `TauCeti.one_add_norm_sq_rpow_le_two_pow_mul_one_add_norm_pow`: the comparison
  `⟨x⟩ ^ N ≤ 2 ^ N (1 + ‖x‖ ^ N)` of a natural power of the bracket with a power of the norm.
* `TauCeti.one_add_norm_sq_rpow_le_max_mul_rpow`: where `a R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ≤ b R ^ 2` with
  `a, R > 0`, every power `⟨ξ⟩ ^ u` is at most a constant times `R ^ u`.
* `TauCeti.one_add_norm_smul_sq_rpow_le_max_mul_rpow`: on an annulus `0 < c ≤ ‖ζ‖ ≤ d`, the
  bracket power `(1 + ‖t ζ‖ ^ 2) ^ (u / 2)` is `O(t ^ u)` for `t ≥ 1`.
* `TauCeti.exists_pos_forall_mul_one_add_norm_sq_rpow_le_of_lt`: for `d' < d` and `M ≥ 0`
  there is `r₀ > 0` with `M ρ ⟨ξ⟩ ^ d' ≤ (1 + ρ ⟨ξ⟩ ^ d) / 2` for `0 ≤ ρ < r₀`, so a weight of
  lower order is relatively small for small parameters.

## References

* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley, 1999,
  §9.3 (Peetre's inequality, used for multiplication by Schwartz functions on `H_s`).
-/

public section

namespace TauCeti

variable {E : Type*} [SeminormedAddGroup E]

/-- The square of the Japanese bracket is submultiplicative up to the factor `2`:
`1 + ‖x + y‖ ^ 2 ≤ 2 (1 + ‖x‖ ^ 2) (1 + ‖y‖ ^ 2)`. -/
theorem one_add_norm_add_sq_le (x y : E) :
    1 + ‖x + y‖ ^ 2 ≤ 2 * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
  have h : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans add_sq_le
  nlinarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]

/-- Peetre's inequality for nonnegative exponents. -/
private theorem one_add_norm_add_sq_rpow_le_mul_of_nonneg {s : ℝ} (hs : 0 ≤ s) (x y : E) :
    (1 + ‖x + y‖ ^ 2) ^ (s / 2) ≤
      2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (s / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
  rw [← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  exact Real.rpow_le_rpow (by positivity) (one_add_norm_add_sq_le x y) (by linarith)

/-- **Peetre's inequality.** For every real `s`, the Japanese bracket `⟨x⟩ = (1 + ‖x‖ ^ 2) ^ (1/2)`
satisfies `⟨x + y⟩ ^ s ≤ 2 ^ (|s| / 2) ⟨x⟩ ^ s ⟨y⟩ ^ |s|`. -/
theorem one_add_norm_add_sq_rpow_le_mul (s : ℝ) (x y : E) :
    (1 + ‖x + y‖ ^ 2) ^ (s / 2) ≤
      2 ^ (|s| / 2) * (1 + ‖x‖ ^ 2) ^ (s / 2) * (1 + ‖y‖ ^ 2) ^ (|s| / 2) := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact one_add_norm_add_sq_rpow_le_mul_of_nonneg hs x y
  · rw [abs_of_neg hs]
    -- Apply the nonnegative case to `x = (x + y) + (-y)` with exponent `-s`, then invert.
    have h := one_add_norm_add_sq_rpow_le_mul_of_nonneg (neg_nonneg.2 hs.le) (x + y) (-y)
    rw [add_neg_cancel_right, norm_neg] at h
    set a := 1 + ‖x + y‖ ^ 2
    set b := 1 + ‖x‖ ^ 2
    set c := 1 + ‖y‖ ^ 2
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hs2 : s / 2 = -(-s / 2) := by ring
    rw [hs2, Real.rpow_neg ha.le, Real.rpow_neg hb.le]
    have hA : 0 < a ^ (-s / 2) := Real.rpow_pos_of_pos ha _
    have hB : 0 < b ^ (-s / 2) := Real.rpow_pos_of_pos hb _
    rw [inv_le_iff_one_le_mul₀ hA]
    calc (1 : ℝ) = b ^ (-s / 2) * (b ^ (-s / 2))⁻¹ := (mul_inv_cancel₀ hB.ne').symm
      _ ≤ 2 ^ (-s / 2) * a ^ (-s / 2) * c ^ (-s / 2) * (b ^ (-s / 2))⁻¹ := by gcongr
      _ = 2 ^ (-s / 2) * (b ^ (-s / 2))⁻¹ * c ^ (-s / 2) * a ^ (-s / 2) := by ring

omit [SeminormedAddGroup E] in
/-- **Peetre's inequality**, in the form `⟨x⟩ ^ s ≤ 2 ^ (|s| / 2) ⟨x - y⟩ ^ |s| ⟨y⟩ ^ s` for every
real `s`. -/
theorem one_add_norm_sq_rpow_le_mul_sub [SeminormedAddCommGroup E] (s : ℝ) (x y : E) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤
      2 ^ (|s| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
  have h := one_add_norm_add_sq_rpow_le_mul s y (x - y)
  rw [add_sub_cancel] at h
  linarith

omit [SeminormedAddGroup E] in
/-- **Peetre's inequality along a segment**: for `w` on the segment from `ξ` to `η`,
`⟨ξ⟩ ≤ √2 (1 + ‖w‖) ⟨ξ - η⟩`. -/
theorem one_add_norm_sq_rpow_le_of_mem_segment [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ η w : E} (hw : w ∈ segment ℝ ξ η) :
    (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤ √2 * (1 + ‖w‖) * (1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hP := one_add_norm_add_sq_rpow_le_mul 1 w (ξ - w)
  rw [add_sub_cancel, abs_one, ← Real.sqrt_eq_rpow 2] at hP
  have hw' : (1 + ‖w‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + ‖w‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith [norm_nonneg w]
  have hseg : ‖ξ - w‖ ≤ ‖ξ - η‖ := by
    simpa only [norm_sub_rev w ξ, norm_sub_rev η ξ] using norm_sub_le_of_mem_segment hw
  refine hP.trans ?_
  gcongr

omit [SeminormedAddGroup E] in
/-- **Peetre's inequality** for a pair of weights, with the decay in `x`:
`⟨x⟩ ^ r ⟨y⟩ ^ (-s) ≤ 2 ^ (|s| / 2) ⟨x - y⟩ ^ |s| ⟨x⟩ ^ (r - s)` for all real `r` and `s`. -/
theorem one_add_norm_sq_rpow_mul_rpow_le_mul_sub_left [SeminormedAddCommGroup E] (r s : ℝ)
    (x y : E) :
    (1 + ‖x‖ ^ 2) ^ (r / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2) ≤
      2 ^ (|s| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) * (1 + ‖x‖ ^ 2) ^ ((r - s) / 2) := by
  have hP := one_add_norm_sq_rpow_le_mul_sub (-s) y x
  rw [abs_neg, norm_sub_rev] at hP
  have hx : 0 < 1 + ‖x‖ ^ 2 := by positivity
  calc (1 + ‖x‖ ^ 2) ^ (r / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2)
      ≤ (1 + ‖x‖ ^ 2) ^ (r / 2) *
          (2 ^ (|s| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2)) := by
        gcongr
    _ = 2 ^ (|s| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) *
          ((1 + ‖x‖ ^ 2) ^ (r / 2) * (1 + ‖x‖ ^ 2) ^ (-s / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hx]; ring_nf

omit [SeminormedAddGroup E] in
/-- **Peetre's inequality** for a pair of weights, with the decay in `y`:
`⟨x⟩ ^ r ⟨y⟩ ^ (-s) ≤ 2 ^ (|r| / 2) ⟨x - y⟩ ^ |r| ⟨y⟩ ^ (r - s)` for all real `r` and `s`. -/
theorem one_add_norm_sq_rpow_mul_rpow_le_mul_sub_right [SeminormedAddCommGroup E] (r s : ℝ)
    (x y : E) :
    (1 + ‖x‖ ^ 2) ^ (r / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2) ≤
      2 ^ (|r| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|r| / 2) * (1 + ‖y‖ ^ 2) ^ ((r - s) / 2) := by
  have hP := one_add_norm_sq_rpow_le_mul_sub r x y
  have hy : 0 < 1 + ‖y‖ ^ 2 := by positivity
  calc (1 + ‖x‖ ^ 2) ^ (r / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2)
      ≤ (2 ^ (|r| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|r| / 2) * (1 + ‖y‖ ^ 2) ^ (r / 2)) *
          (1 + ‖y‖ ^ 2) ^ (-s / 2) := by
        gcongr
    _ = 2 ^ (|r| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|r| / 2) *
          ((1 + ‖y‖ ^ 2) ^ (r / 2) * (1 + ‖y‖ ^ 2) ^ (-s / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hy]; ring_nf

omit [SeminormedAddGroup E] in
/-- Within distance one of `y`, the weight `⟨x⟩ ^ s` is at most `2 ^ |s| ⟨y⟩ ^ s`, for every real
`s`. -/
theorem one_add_norm_sq_rpow_le_of_norm_sub_le_one [SeminormedAddCommGroup E] {x y : E}
    (h : ‖x - y‖ ≤ 1) (s : ℝ) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ 2 ^ |s| * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
  have hb : (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) ≤ 2 ^ (|s| / 2) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg (x - y)]) (by positivity)
  calc (1 + ‖x‖ ^ 2) ^ (s / 2)
      ≤ 2 ^ (|s| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) :=
        one_add_norm_sq_rpow_le_mul_sub s x y
    _ ≤ 2 ^ (|s| / 2) * 2 ^ (|s| / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) := by gcongr
    _ = 2 ^ |s| * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
        rw [← Real.rpow_add two_pos]
        ring_nf

omit [SeminormedAddGroup E] in
/-- Within distance `⟨y⟩ / 2` of `y`, the squares of the Japanese brackets of `x` and `y` are
comparable: each is at most four times the other. -/
theorem one_add_norm_sq_le_four_mul_of_norm_sub_le [SeminormedAddCommGroup E] {x y : E}
    (h : ‖x - y‖ ≤ √(1 + ‖y‖ ^ 2) / 2) :
    1 + ‖x‖ ^ 2 ≤ 4 * (1 + ‖y‖ ^ 2) ∧ 1 + ‖y‖ ^ 2 ≤ 4 * (1 + ‖x‖ ^ 2) := by
  have hr : ‖x - y‖ ^ 2 ≤ (1 + ‖y‖ ^ 2) / 4 := by
    calc ‖x - y‖ ^ 2 ≤ (√(1 + ‖y‖ ^ 2) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (1 + ‖y‖ ^ 2) / 4 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]
          norm_num
  have h₁ := norm_le_norm_add_norm_sub' x y
  have h₂ := norm_le_norm_add_norm_sub x y
  constructor
  · nlinarith [mul_self_le_mul_self (norm_nonneg x) h₁, sq_nonneg (‖y‖ - ‖x - y‖)]
  · nlinarith [mul_self_le_mul_self (norm_nonneg y) h₂, sq_nonneg (‖x‖ - ‖x - y‖)]

omit [SeminormedAddGroup E] in
/-- Japanese brackets whose squares are each at most four times the other are comparable in every
real power: `⟨x⟩ ^ s ≤ 2 ^ |s| ⟨y⟩ ^ s`. By `TauCeti.one_add_norm_sq_le_four_mul_of_norm_sub_le`
this applies, in both directions, to `x` within distance `⟨y⟩ / 2` of `y`. -/
theorem one_add_norm_sq_rpow_le_of_le_four_mul [SeminormedAddCommGroup E] {x y : E}
    (hxy : 1 + ‖x‖ ^ 2 ≤ 4 * (1 + ‖y‖ ^ 2)) (hyx : 1 + ‖y‖ ^ 2 ≤ 4 * (1 + ‖x‖ ^ 2)) (s : ℝ) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ 2 ^ |s| * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
  have hpow (t : ℝ) : (4 : ℝ) ^ (t / 2) = 2 ^ t := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    ring_nf
  rcases le_or_gt 0 s with hs | hs
  · calc (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (4 * (1 + ‖y‖ ^ 2)) ^ (s / 2) :=
          Real.rpow_le_rpow (by positivity) hxy (by positivity)
      _ = 2 ^ |s| * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), hpow, abs_of_nonneg hs]
  · calc (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (4⁻¹ * (1 + ‖y‖ ^ 2)) ^ (s / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = 2 ^ |s| * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by norm_num),
            ← Real.rpow_neg (by norm_num), ← neg_div, hpow, abs_of_neg hs]

omit [SeminormedAddGroup E] in
/-- Comparable norms give comparable Japanese bracket weights: if `‖x‖ ≤ c ‖y‖` and `‖y‖ ≤ c ‖x‖`
with `c ≥ 1`, then `(1 + ‖x‖ ^ 2) ^ (s / 2) ≤ c ^ |s| (1 + ‖y‖ ^ 2) ^ (s / 2)` for every real `s`.
For `s ≥ 0` this uses `‖x‖ ≤ c ‖y‖`, and for `s < 0` it uses `‖y‖ ≤ c ‖x‖`. This applies to
`y = A x` for a continuous linear equivalence `A` with `c ≥ max 1 (max ‖A‖ ‖A⁻¹‖)`. -/
theorem one_add_norm_sq_rpow_le_of_norm_le_mul [SeminormedAddGroup E] {F : Type*}
    [SeminormedAddGroup F] {c : ℝ} (hc : 1 ≤ c) (s : ℝ) {x : E} {y : F} (hxy : ‖x‖ ≤ c * ‖y‖)
    (hyx : ‖y‖ ≤ c * ‖x‖) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ c ^ |s| * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
  -- In both cases one bracket is at most `c ^ 2` times the other.
  have hc1 : 1 * 1 ≤ c * c := mul_self_le_mul_self zero_le_one hc
  have hsq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ c * b → 1 + a ^ 2 ≤ c ^ 2 * (1 + b ^ 2) :=
    fun {a b} ha hab ↦ by nlinarith [sq_nonneg b, mul_self_le_mul_self ha hab]
  have hpow : (c ^ 2) ^ (s / 2) = c ^ s := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs, ← hpow, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (hsq (norm_nonneg x) hxy) (by positivity)
  · rw [abs_of_neg hs, Real.rpow_neg (by linarith), ← hpow,
      ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), mul_comm]
    exact hsq (norm_nonneg y) hyx

omit [SeminormedAddGroup E] in
/-- Rescaling by a factor `c ≥ 1` changes the Japanese bracket weight by at most `c ^ |s|`: if
`‖x‖ = c ‖y‖`, then `(1 + ‖x‖ ^ 2) ^ (s / 2) ≤ c ^ |s| (1 + ‖y‖ ^ 2) ^ (s / 2)` for every real `s`.
-/
theorem one_add_norm_sq_rpow_le_of_norm_eq_mul [SeminormedAddGroup E] {F : Type*}
    [SeminormedAddGroup F] {c : ℝ} (hc : 1 ≤ c) (s : ℝ) {x : E} {y : F} (h : ‖x‖ = c * ‖y‖) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ c ^ |s| * (1 + ‖y‖ ^ 2) ^ (s / 2) :=
  one_add_norm_sq_rpow_le_of_norm_le_mul hc s h.le <| by
    rw [h]
    nlinarith [norm_nonneg y, mul_self_le_mul_self zero_le_one hc]

/-- A one-sided norm comparison bounds the nonnegative bracket powers on one side: if
`‖x‖ ≤ c ‖y‖`, then `(1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + c ^ 2) ^ (s / 2) (1 + ‖y‖ ^ 2) ^ (s / 2)` for
`s ≥ 0`. This applies to `x = A y` for a continuous linear map `A` with `c = ‖A‖`. -/
theorem one_add_norm_sq_rpow_le_mul_of_norm_le_mul {F : Type*} [SeminormedAddGroup F] {c s : ℝ}
    (hs : 0 ≤ s) {x : E} {y : F} (h : ‖x‖ ≤ c * ‖y‖) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + c ^ 2) ^ (s / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  nlinarith [mul_self_le_mul_self (norm_nonneg x) h, sq_nonneg c, sq_nonneg ‖y‖]

omit [SeminormedAddGroup E] in
/-- Scaling by `c ≥ 1` changes the Japanese bracket weight by at most `c ^ |s|`:
`(1 + ‖c • x‖ ^ 2) ^ (s / 2) ≤ c ^ |s| (1 + ‖x‖ ^ 2) ^ (s / 2)` for every real `s`. -/
theorem one_add_norm_smul_sq_rpow_le [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 1 ≤ c) (s : ℝ) (x : E) :
    (1 + ‖c • x‖ ^ 2) ^ (s / 2) ≤ c ^ |s| * (1 + ‖x‖ ^ 2) ^ (s / 2) :=
  one_add_norm_sq_rpow_le_of_norm_eq_mul hc s
    (by rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hc)])

omit [SeminormedAddGroup E] in
/-- **Sharp scaling of the Japanese bracket weight, upper bound.** Rescaling the argument by
`c ≠ 0` multiplies the weight by at most `max 1 (|c| ^ s)`:
`(1 + ‖c • x‖ ^ 2) ^ (s / 2) ≤ max 1 (|c| ^ s) (1 + ‖x‖ ^ 2) ^ (s / 2)` for every real `s`. The
factor is attained at `x = 0` when it is `1`, and approached as `‖x‖ → ∞` when it is `|c| ^ s`. -/
theorem one_add_norm_smul_sq_rpow_le_max_mul [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : c ≠ 0) (s : ℝ) (x : E) :
    (1 + ‖c • x‖ ^ 2) ^ (s / 2) ≤ max 1 (|c| ^ s) * (1 + ‖x‖ ^ 2) ^ (s / 2) := by
  have hb : 0 < |c| := abs_pos.2 hc
  have hpow : (|c| ^ 2) ^ (s / 2) = |c| ^ s := by
    rw [← Real.rpow_natCast |c| 2, ← Real.rpow_mul hb.le]
    congr 1
    push_cast
    ring
  rw [norm_smul, Real.norm_eq_abs, mul_pow]
  -- The bracket `1 + |c|² a` lies between `min 1 |c|²` and `max 1 |c|²` times `1 + a`.
  refine (Real.rpow_le_max_mul_rpow (a := min 1 (|c| ^ 2)) (b := max 1 (|c| ^ 2))
    (y := 1 + ‖x‖ ^ 2) (lt_min one_pos (by positivity)) (by positivity) ?_ ?_ (s / 2)).trans_eq ?_
  · nlinarith [min_le_left 1 (|c| ^ 2), min_le_right 1 (|c| ^ 2), sq_nonneg ‖x‖]
  · nlinarith [le_max_left 1 (|c| ^ 2), le_max_right 1 (|c| ^ 2), sq_nonneg ‖x‖]
  · rcases le_total 1 (|c| ^ 2) with h | h
    · rw [min_eq_left h, max_eq_right h, Real.one_rpow, hpow]
    · rw [min_eq_right h, max_eq_left h, Real.one_rpow, hpow, max_comm]

omit [SeminormedAddGroup E] in
/-- **Sharp scaling of the Japanese bracket weight, lower bound.** Rescaling the argument by
`c ≠ 0` multiplies the weight by at least `min 1 (|c| ^ s)`:
`min 1 (|c| ^ s) (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + ‖c • x‖ ^ 2) ^ (s / 2)` for every real `s`. -/
theorem min_mul_one_add_norm_sq_rpow_le_one_add_norm_smul_sq_rpow [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℝ} (hc : c ≠ 0) (s : ℝ) (x : E) :
    min 1 (|c| ^ s) * (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + ‖c • x‖ ^ 2) ^ (s / 2) := by
  have h := one_add_norm_smul_sq_rpow_le_max_mul (inv_ne_zero hc) s (c • x)
  rw [inv_smul_smul₀ hc, abs_inv, Real.inv_rpow (abs_nonneg c)] at h
  have hb : 0 < |c| ^ s := Real.rpow_pos_of_pos (abs_pos.2 hc) s
  calc min 1 (|c| ^ s) * (1 + ‖x‖ ^ 2) ^ (s / 2)
      ≤ min 1 (|c| ^ s) * (max 1 (|c| ^ s)⁻¹ * (1 + ‖c • x‖ ^ 2) ^ (s / 2)) := by
        gcongr
    _ = (1 + ‖c • x‖ ^ 2) ^ (s / 2) := by rw [← mul_assoc, min_one_mul_max_one_inv hb, one_mul]

omit [SeminormedAddGroup E] in
/-- Rescaling the argument by `c ≠ 0` changes `(1 + ‖x‖ ^ 2) ^ r` by at most a constant factor. -/
theorem exists_one_add_norm_smul_sq_rpow_le [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : c ≠ 0) (r : ℝ) :
    ∃ C, ∀ x : E, (1 + ‖c • x‖ ^ 2) ^ r ≤ C * (1 + ‖x‖ ^ 2) ^ r :=
  ⟨max 1 (|c| ^ (2 * r)), fun x ↦ by
    simpa only [mul_div_cancel_left₀ r two_ne_zero] using
      one_add_norm_smul_sq_rpow_le_max_mul hc (2 * r) x⟩

omit [SeminormedAddGroup E] in
/-- Peetre's inequality for the shift `ξ + c • θ` by a multiple of `θ` with `c ≥ 1`:
`(1 + ‖ξ + c • θ‖ ^ 2) ^ (m / 2) ≤ 2 ^ (|m| / 2) c ^ |m| (1 + ‖ξ‖ ^ 2) ^ (m / 2)
(1 + ‖θ‖ ^ 2) ^ (|m| / 2)` for every real `m`. -/
theorem one_add_norm_add_smul_sq_rpow_le [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ}
    (hc : 1 ≤ c) (m : ℝ) (ξ θ : E) :
    (1 + ‖ξ + c • θ‖ ^ 2) ^ (m / 2) ≤
      2 ^ (|m| / 2) * c ^ |m| * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖θ‖ ^ 2) ^ (|m| / 2) := by
  refine (one_add_norm_add_sq_rpow_le_mul m ξ (c • θ)).trans ?_
  have := one_add_norm_smul_sq_rpow_le hc |m| θ
  rw [abs_abs] at this
  calc 2 ^ (|m| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (1 + ‖c • θ‖ ^ 2) ^ (|m| / 2)
      ≤ 2 ^ (|m| / 2) * (1 + ‖ξ‖ ^ 2) ^ (m / 2) * (c ^ |m| * (1 + ‖θ‖ ^ 2) ^ (|m| / 2)) := by
        gcongr
    _ = _ := by ring

/-- **Peetre's inequality, subadditive form.** The Japanese bracket weight
`(1 + ‖x‖ ^ 2) ^ (s / 2)` is subadditive up to a constant: for `s ≥ 0`,
`(1 + ‖x + y‖ ^ 2) ^ (s / 2) ≤ 2 ^ s ((1 + ‖x‖ ^ 2) ^ (s / 2) + (1 + ‖y‖ ^ 2) ^ (s / 2))`. -/
theorem one_add_norm_add_sq_rpow_le {s : ℝ} (hs : 0 ≤ s) (x y : E) :
    (1 + ‖x + y‖ ^ 2) ^ (s / 2) ≤
      2 ^ s * ((1 + ‖x‖ ^ 2) ^ (s / 2) + (1 + ‖y‖ ^ 2) ^ (s / 2)) := by
  -- `1 + ‖x + y‖ ^ 2` is at most four times the larger of `1 + ‖x‖ ^ 2` and `1 + ‖y‖ ^ 2`.
  set a := 1 + ‖x‖ ^ 2
  set b := 1 + ‖y‖ ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hs2 : 0 ≤ s / 2 := by positivity
  have hle : 1 + ‖x + y‖ ^ 2 ≤ 4 * max a b := by
    have hxy : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
    nlinarith [le_max_left a b, le_max_right a b, sq_nonneg (‖x‖ - ‖y‖)]
  have h4 : (4 : ℝ) ^ (s / 2) = 2 ^ s := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    ring_nf
  calc (1 + ‖x + y‖ ^ 2) ^ (s / 2) ≤ (4 * max a b) ^ (s / 2) :=
        Real.rpow_le_rpow (by positivity) hle hs2
    _ = 2 ^ s * max (a ^ (s / 2)) (b ^ (s / 2)) := by
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha), h4,
        (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hs2).map_max ha hb]
    _ ≤ 2 ^ s * (a ^ (s / 2) + b ^ (s / 2)) := by
      gcongr
      exact max_le_add_of_nonneg (by positivity) (by positivity)

/-- A natural power of the Japanese bracket is at most the same power of `1 + ‖x‖`:
`(1 + ‖x‖ ^ 2) ^ (N / 2) ≤ (1 + ‖x‖) ^ N`. -/
theorem one_add_norm_sq_rpow_le_one_add_norm_pow (x : E) (N : ℕ) :
    (1 + ‖x‖ ^ 2) ^ ((N : ℝ) / 2) ≤ (1 + ‖x‖) ^ N :=
  calc (1 + ‖x‖ ^ 2) ^ ((N : ℝ) / 2) ≤ ((1 + ‖x‖) ^ 2) ^ ((N : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity)
          (by rw [add_sq, one_pow, mul_one]; linarith [norm_nonneg x]) (by positivity)
    _ = (1 + ‖x‖) ^ N := by
        rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast]
        ring_nf

/-- A real power of the Japanese bracket is at most every larger natural power of `1 + ‖x‖`: if
`s ≤ N`, then `(1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + ‖x‖) ^ N`. -/
theorem one_add_norm_sq_rpow_le_one_add_norm_pow_of_le (x : E) {s : ℝ} {N : ℕ} (hs : s ≤ N) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + ‖x‖) ^ N :=
  (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by linarith)).trans
    (one_add_norm_sq_rpow_le_one_add_norm_pow x N)

/-- Raising the order of the Japanese bracket by at most a natural number `N` costs at most the
factor `(1 + ‖x‖) ^ N`: `(1 + ‖x‖ ^ 2) ^ (a / 2) ≤ (1 + ‖x‖ ^ 2) ^ (b / 2) (1 + ‖x‖) ^ N` for
`a ≤ b + N`. -/
theorem one_add_norm_sq_rpow_le_mul_one_add_norm_pow (x : E) {a b : ℝ} {N : ℕ}
    (h : a ≤ b + N) : (1 + ‖x‖ ^ 2) ^ (a / 2) ≤ (1 + ‖x‖ ^ 2) ^ (b / 2) * (1 + ‖x‖) ^ N :=
  calc (1 + ‖x‖ ^ 2) ^ (a / 2) ≤ (1 + ‖x‖ ^ 2) ^ ((b + N) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by linarith)
    _ = (1 + ‖x‖ ^ 2) ^ (b / 2) * (1 + ‖x‖ ^ 2) ^ ((N : ℝ) / 2) := by
        rw [add_div, Real.rpow_add (by positivity)]
    _ ≤ (1 + ‖x‖ ^ 2) ^ (b / 2) * (1 + ‖x‖) ^ N := by
        gcongr
        exact one_add_norm_sq_rpow_le_one_add_norm_pow x N

/-- The Japanese bracket is at most the inhomogeneous norm: for `r ≥ 0`,
`(1 + ‖x‖ ^ 2) ^ (r / 2) ≤ (1 + ‖x‖) ^ r`. -/
theorem one_add_norm_sq_rpow_le_one_add_norm_rpow (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (1 + ‖x‖ ^ 2) ^ (r / 2) ≤ (1 + ‖x‖) ^ r :=
  calc (1 + ‖x‖ ^ 2) ^ (r / 2) ≤ ((1 + ‖x‖) ^ 2) ^ (r / 2) :=
        Real.rpow_le_rpow (by positivity)
          (by rw [add_sq, one_pow, mul_one]; linarith [norm_nonneg x]) (by positivity)
    _ = (1 + ‖x‖) ^ r := by
        rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by positivity)]
        ring_nf

/-- The square of the inhomogeneous weight is at most twice the squared bracket,
`(1 + ‖x‖) ^ 2 ≤ 2 (1 + ‖x‖ ^ 2)`, and its real powers are powers of the square. -/
private theorem one_add_norm_rpow_eq_and_bounds (x : E) (s : ℝ) :
    (1 + ‖x‖) ^ s = ((1 + ‖x‖) ^ 2) ^ (s / 2) ∧ (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by
  refine ⟨?_, by nlinarith [sq_nonneg (‖x‖ - 1)]⟩
  rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- **The inhomogeneous weight is at most a multiple of the Japanese bracket.** For every real
`s`, `(1 + ‖x‖) ^ s ≤ max 1 (2 ^ (s / 2)) (1 + ‖x‖ ^ 2) ^ (s / 2)`, that is
`(1 + ‖x‖) ^ (2 s) ≤ max 1 (2 ^ s) (1 + ‖x‖ ^ 2) ^ s` after replacing `s` by `2 s`. Equality
holds at `‖x‖ = 1` for `s ≥ 0` and at `x = 0` for `s ≤ 0`, so the constant is sharp. -/
theorem one_add_norm_rpow_le_max_mul_one_add_norm_sq_rpow (x : E) (s : ℝ) :
    (1 + ‖x‖) ^ s ≤ max 1 (2 ^ (s / 2)) * (1 + ‖x‖ ^ 2) ^ (s / 2) := by
  rw [(one_add_norm_rpow_eq_and_bounds x s).1,
    show (1 + ‖x‖) ^ 2 = 1 + ‖x‖ ^ 2 + 2 * ‖x‖ by ring]
  exact Real.add_rpow_le_max_two_rpow_mul (s / 2) (by positivity)
    (by nlinarith [sq_nonneg (‖x‖ - 1)])

/-- **The inhomogeneous weight is at least a multiple of the Japanese bracket.** For every real
`s`, `min 1 (2 ^ (s / 2)) (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + ‖x‖) ^ s`. Equality holds at `x = 0` for
`s ≥ 0` and at `‖x‖ = 1` for `s ≤ 0`, so the constant is sharp. -/
theorem min_mul_one_add_norm_sq_rpow_le_one_add_norm_rpow (x : E) (s : ℝ) :
    min 1 (2 ^ (s / 2)) * (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ (1 + ‖x‖) ^ s := by
  rcases le_total 0 s with hs | hs
  · exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans
      (one_add_norm_sq_rpow_le_one_add_norm_rpow x hs)
  obtain ⟨hsq, hhi⟩ := one_add_norm_rpow_eq_and_bounds x s
  rw [hsq]
  calc min 1 (2 ^ (s / 2)) * (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (s / 2) := by
        gcongr
        exact min_le_right _ _
    _ = (2 * (1 + ‖x‖ ^ 2)) ^ (s / 2) := (Real.mul_rpow (by norm_num) (by positivity)).symm
    _ ≤ ((1 + ‖x‖) ^ 2) ^ (s / 2) := Real.rpow_le_rpow_of_nonpos (by positivity) hhi (by linarith)

/-- The powers of the Japanese bracket multiply: `⟨x⟩ ^ (s + t) = ⟨x⟩ ^ s ⟨x⟩ ^ t`. -/
theorem one_add_norm_sq_rpow_add (x : E) (s t : ℝ) :
    (1 + ‖x‖ ^ 2) ^ ((s + t) / 2) = (1 + ‖x‖ ^ 2) ^ (s / 2) * (1 + ‖x‖ ^ 2) ^ (t / 2) := by
  rw [← Real.rpow_add (by positivity)]
  ring_nf

/-- A nonpositive power of the Japanese bracket is at most `1`: `⟨x⟩ ^ s ≤ 1` for `s ≤ 0`. -/
theorem one_add_norm_sq_rpow_le_one (x : E) {s : ℝ} (hs : s ≤ 0) : (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by simp) (by linarith)

/-- Opposite powers of the Japanese bracket cancel: `⟨x⟩ ^ (-s) ⟨x⟩ ^ s = 1`. -/
theorem one_add_norm_sq_rpow_neg_mul_rpow (x : E) (s : ℝ) :
    (1 + ‖x‖ ^ 2) ^ (-s / 2) * (1 + ‖x‖ ^ 2) ^ (s / 2) = 1 := by
  rw [← one_add_norm_sq_rpow_add, neg_add_cancel, zero_div, Real.rpow_zero]

/-- A natural power of the Japanese bracket `⟨x⟩ = (1 + ‖x‖ ^ 2) ^ (1 / 2)` is the matching
real power: `⟨x⟩ ^ i = (1 + ‖x‖ ^ 2) ^ (i / 2)`. -/
theorem one_add_norm_sq_rpow_one_div_two_pow (x : E) (i : ℕ) :
    ((1 + ‖x‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ i = (1 + ‖x‖ ^ 2) ^ ((i : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- **The bracket away from a cone.** If `y` lies outside the open ball of radius `c ‖x‖` about
`x`, `c > 0`, then `‖y‖` is controlled by `‖x - y‖`, and so is the bracket at `y`:
`⟨y⟩ ^ s ≤ (c⁻¹ + 1) ^ |s| (1 + ‖x - y‖) ^ |s|` for every real `s`. -/
theorem one_add_norm_sq_rpow_le_of_mul_norm_le_norm_sub {c : ℝ} (hc : 0 < c) {x y : E}
    (h : c * ‖x‖ ≤ ‖x - y‖) (s : ℝ) :
    (1 + ‖y‖ ^ 2) ^ (s / 2) ≤ (c⁻¹ + 1) ^ |s| * (1 + ‖x - y‖) ^ |s| := by
  have hx : ‖x‖ ≤ c⁻¹ * ‖x - y‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h
  have hy : 1 + ‖y‖ ≤ (c⁻¹ + 1) * (1 + ‖x - y‖) := by
    have := norm_le_norm_add_norm_sub' y x
    rw [norm_sub_rev] at this
    have hc1 : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
    nlinarith [norm_nonneg (x - y)]
  calc (1 + ‖y‖ ^ 2) ^ (s / 2) ≤ (1 + ‖y‖ ^ 2) ^ (|s| / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖y‖])
          (by linarith [le_abs_self s])
    _ ≤ (1 + ‖y‖) ^ |s| := one_add_norm_sq_rpow_le_one_add_norm_rpow y (abs_nonneg s)
    _ ≤ ((c⁻¹ + 1) * (1 + ‖x - y‖)) ^ |s| := by gcongr
    _ = (c⁻¹ + 1) ^ |s| * (1 + ‖x - y‖) ^ |s| := Real.mul_rpow (by positivity) (by positivity)

/-- A natural power of the Japanese bracket is comparable to the same power of the norm:
`(1 + ‖x‖ ^ 2) ^ (N / 2) ≤ 2 ^ N (1 + ‖x‖ ^ N)`. -/
theorem one_add_norm_sq_rpow_le_two_pow_mul_one_add_norm_pow (x : E) (N : ℕ) :
    (1 + ‖x‖ ^ 2) ^ ((N : ℝ) / 2) ≤ 2 ^ N * (1 + ‖x‖ ^ N) :=
  calc (1 + ‖x‖ ^ 2) ^ ((N : ℝ) / 2) ≤ (1 + ‖x‖) ^ N :=
        one_add_norm_sq_rpow_le_one_add_norm_pow x N
    _ ≤ 2 ^ (N - 1) * (1 ^ N + ‖x‖ ^ N) := add_pow_le zero_le_one (norm_nonneg x) N
    _ ≤ 2 ^ N * (1 + ‖x‖ ^ N) := by
        rw [one_pow]
        gcongr
        exacts [one_le_two, N.sub_le 1]

/-- For `a > 0` and `R > 0`, where `a R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ≤ b R ^ 2`, every power
`(1 + ‖ξ‖ ^ 2) ^ (u / 2)` of the Japanese bracket is at most
`max (a ^ (u / 2)) (b ^ (u / 2)) R ^ u`. -/
theorem one_add_norm_sq_rpow_le_max_mul_rpow {a b R : ℝ} (ha : 0 < a) (hR : 0 < R) {ξ : E}
    (hξ : a * R ^ 2 ≤ 1 + ‖ξ‖ ^ 2 ∧ 1 + ‖ξ‖ ^ 2 ≤ b * R ^ 2) (u : ℝ) :
    (1 + ‖ξ‖ ^ 2) ^ (u / 2) ≤ max (a ^ (u / 2)) (b ^ (u / 2)) * R ^ u :=
  (Real.rpow_le_max_mul_rpow ha (by positivity) hξ.1 hξ.2 (u / 2)).trans_eq <| by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 2
    push_cast
    ring

omit [SeminormedAddGroup E] in
/-- On the annulus `0 < c ≤ ‖ζ‖ ≤ d`, every power of the Japanese bracket of `t ζ` with `t ≥ 1` is
at most a multiple of `t ^ u`: `(1 + ‖t ζ‖ ^ 2) ^ (u / 2) ≤ max ((c ^ 2) ^ (u / 2))
((1 + d ^ 2) ^ (u / 2)) t ^ u`. -/
theorem one_add_norm_smul_sq_rpow_le_max_mul_rpow [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c d t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) {ζ : E} (hζ : c ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ d) (u : ℝ) :
    (1 + ‖t • ζ‖ ^ 2) ^ (u / 2) ≤ max ((c ^ 2) ^ (u / 2)) ((1 + d ^ 2) ^ (u / 2)) * t ^ u := by
  have ht0 : 0 < t := one_pos.trans_le ht
  have htζ : ‖t • ζ‖ = t * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
  have hlo := mul_self_le_mul_self (by positivity) (mul_le_mul_of_nonneg_left hζ.1 ht0.le)
  have hhi := mul_self_le_mul_self (by positivity) (mul_le_mul_of_nonneg_left hζ.2 ht0.le)
  exact one_add_norm_sq_rpow_le_max_mul_rpow (by positivity) ht0
    ⟨by rw [htζ]; nlinarith, by rw [htζ]; nlinarith [one_le_pow₀ (n := 2) ht]⟩ u

/-- **A weight of lower order is relatively small for small parameters.** For orders `d' < d`
and every `M ≥ 0` there is `r₀ > 0` with `M ρ ⟨ξ⟩ ^ d' ≤ (1 + ρ ⟨ξ⟩ ^ d) / 2` for all `ξ` and
`0 ≤ ρ < r₀`: the relative size `ρ ⟨ξ⟩ ^ d' / (1 + ρ ⟨ξ⟩ ^ d)` of a perturbation of order `d'` of a
symbol of order `d` is uniformly small as `ρ → 0`. At large frequencies the ratio is at most
`⟨ξ⟩ ^ (d' - d)`; on the remaining bounded set of frequencies it is at most a constant times
`ρ`. -/
theorem exists_pos_forall_mul_one_add_norm_sq_rpow_le_of_lt {d d' : ℝ} (hd : d' < d) {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ξ : E, ∀ ρ : ℝ, 0 ≤ ρ → ρ < r₀ →
      M * (ρ * (1 + ‖ξ‖ ^ 2) ^ (d' / 2)) ≤ (1 + ρ * (1 + ‖ξ‖ ^ 2) ^ (d / 2)) / 2 := by
  set ε := d - d'
  have hε : 0 < ε := sub_pos.2 hd
  -- Beyond `1 + ‖ξ‖² ≥ Λ` the ratio `⟨ξ⟩ ^ (d' - d) ≤ Λ ^ (-ε / 2)` is at most `1 / (2 (M + 1))`.
  set Λ : ℝ := (2 * (M + 1)) ^ (2 / ε)
  have hΛ : 1 ≤ Λ := Real.one_le_rpow (by linarith) (by positivity)
  have hΛε : Λ ^ (-ε / 2) = (2 * (M + 1))⁻¹ := by
    rw [← Real.rpow_mul (by linarith), show 2 / ε * (-ε / 2) = -1 by field_simp,
      Real.rpow_neg_one]
  have hfac : M * (2 * (M + 1))⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  set r₀ : ℝ := (2 * (M + 1) * Λ ^ (|d'| / 2))⁻¹
  refine ⟨r₀, by positivity, fun ξ ρ hρ hρr ↦ ?_⟩
  set a : ℝ := 1 + ‖ξ‖ ^ 2
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha0 : 0 < a := by linarith
  have hsplit : a ^ (d' / 2) = a ^ (d / 2) * a ^ (-ε / 2) := by
    rw [← Real.rpow_add ha0]
    congr 1
    simp only [ε]
    ring
  rcases le_or_gt Λ a with haΛ | haΛ
  · -- Large frequencies: `ρ a ^ (d' / 2) = ρ a ^ (d / 2) a ^ (-ε / 2)` and `a ^ (-ε / 2)` is small.
    have hsmall : a ^ (-ε / 2) ≤ (2 * (M + 1))⁻¹ := by
      rw [← hΛε]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) haΛ (by linarith)
    calc M * (ρ * a ^ (d' / 2)) = M * a ^ (-ε / 2) * (ρ * a ^ (d / 2)) := by rw [hsplit]; ring
      _ ≤ M * (2 * (M + 1))⁻¹ * (1 + ρ * a ^ (d / 2)) := by gcongr; linarith
      _ ≤ 1 / 2 * (1 + ρ * a ^ (d / 2)) := by gcongr
      _ = (1 + ρ * a ^ (d / 2)) / 2 := by ring
  · -- Bounded frequencies: `a ^ (d' / 2) ≤ Λ ^ (|d'| / 2)`, and `ρ` is small.
    have hbd : a ^ (d' / 2) ≤ Λ ^ (|d'| / 2) :=
      calc a ^ (d' / 2) ≤ a ^ (|d'| / 2) :=
            Real.rpow_le_rpow_of_exponent_le ha (by linarith [le_abs_self d'])
        _ ≤ Λ ^ (|d'| / 2) := Real.rpow_le_rpow (by linarith) haΛ.le (by positivity)
    have hρ' : ρ * Λ ^ (|d'| / 2) ≤ (2 * (M + 1))⁻¹ := by
      calc ρ * Λ ^ (|d'| / 2) ≤ r₀ * Λ ^ (|d'| / 2) := by gcongr
        _ = (2 * (M + 1))⁻¹ := by
          simp only [r₀]
          field_simp
    calc M * (ρ * a ^ (d' / 2)) ≤ M * (ρ * Λ ^ (|d'| / 2)) := by gcongr
      _ ≤ M * (2 * (M + 1))⁻¹ := by gcongr
      _ ≤ 1 / 2 := hfac
      _ ≤ (1 + ρ * a ^ (d / 2)) / 2 := by gcongr; linarith [show 0 ≤ ρ * a ^ (d / 2) by positivity]

end TauCeti
