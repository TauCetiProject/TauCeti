/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.PowSign
import TauCeti.Basic.Real.Sign
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder continuity of real powers

For `0 ≤ p ≤ 1` the power `t ↦ t ^ p` is `p`-Hölder on `[0, ∞)` with constant one:
`|a ^ p - b ^ p| ≤ |a - b| ^ p` for `a, b ≥ 0`. This is the subadditivity
`(a + b) ^ p ≤ a ^ p + b ^ p` of Mathlib's `Real.rpow_add_le_add_rpow`, applied to `b` and
`a - b`. It is the estimate showing that cone-point functions such as `‖z‖ ^ p` are `p`-Hölder.

In particular, for `α ≤ 1` the cusp `x ↦ ‖x‖ ^ α` on a seminormed group is `α`-Hölder with constant
`1` (`TauCeti.holderWith_norm_rpow`), and so is its truncation `x ↦ min (‖x‖ ^ α) 1`
(`TauCeti.holderWith_min_norm_rpow_one`); along a vector `v` the truncation is `α`-Hölder with
constant `‖v‖₊` (`TauCeti.holderWith_min_norm_rpow_smul`).

The signed powers `|x|^β sgn(x)^j` are `β`-Hölder on all of `ℝ` with constant `2`, for `β ≤ 1`
(`TauCeti.holderWith_abs_rpow_mul_sign_pow`): on one side of the origin this is the Hölder bound
of the cusp `|x| ^ β` (`TauCeti.holderWith_norm_rpow`), and across it both values are at most
`|x - y|^β` in absolute value (`TauCeti.abs_abs_rpow_mul_sign_pow_le`, in
`TauCeti.Analysis.SpecialFunctions.Pow.PowSign`). For `j = 1` this is the odd power
`sign(x) |x| ^ β`. When `0 < β ≤ 1` it is the derivative of `|x| ^ (β + 1) / (β + 1)`, which is
therefore `C^{1,β}`; at `β = 0` that primitive is `|x|`, which is not differentiable at `0`.

Conversely, on a nontrivial real normed space no exponent `β > s` works for `‖x‖ ^ s`, `s ≠ 0`,
near the origin: a function equal to `k + c ‖x‖ ^ s` with `c ≠ 0` on a neighbourhood of the
origin is `β`-Hölder there for no `β > s` and no constant
(`TauCeti.not_holderOnWith_of_eqOn_add_mul_norm_rpow`).

The logarithm and the reciprocal are not Hölder on `(0, ∞)`, but their increments are bounded by a
power of the increment of the variable times a negative power of the smaller point
(`Real.abs_log_sub_log_le_rpow`, `Real.abs_inv_sub_inv_le_rpow`):
`|log a - log b| ≤ β⁻¹ |a - b|^β min(a, b)^(-β)` and
`|a⁻¹ - b⁻¹| ≤ |a - b|^β min(a, b)^(-(1 + β))`. For the radii `a = ‖x - z‖`, `b = ‖y - z‖` these
are the increments of the fundamental solutions of the Laplace equation in the plane and in space.

A quotient `N / a ^ n` whose numerator vanishes to second order, `|N| ≤ L a²`, satisfies a bound of
the same kind, with the exponent `2 - n - β` at both points (`Real.abs_div_pow_sub_div_pow_le`).
This is the form of the double-layer kernel of the Laplace equation on a `C²` boundary.
-/

public section

open scoped NNReal Topology

namespace Real

/-- On `[0, ∞)` the power `t ↦ t ^ p` is `p`-Hölder with constant one, for `0 ≤ p ≤ 1`. -/
theorem abs_rpow_sub_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) : |a ^ p - b ^ p| ≤ |a - b| ^ p := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have h := rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb hp hp1
  rw [sub_add_cancel] at h
  rw [abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hb hab hp)),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith

/-- For `0 < β ≤ 1` the increments of the logarithm on `(0, ∞)` satisfy
`|log a - log b| ≤ |a - b| ^ β / β * min a b ^ (-β)`. -/
theorem abs_log_sub_log_le_rpow {a b β : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (hβ1 : β ≤ 1) : |log a - log b| ≤ |a - b| ^ β / β * min a b ^ (-β) := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a, min_comm]
    exact this hb ha (le_of_not_ge hab)
  have hab' := sub_nonneg.2 hab
  rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.2 (log_le_log hb hab)), abs_of_nonneg hab',
    ← log_div ha.ne' hb.ne']
  calc log (a / b) = log ((a - b) / b + 1) := by rw [sub_div, div_self hb.ne', sub_add_cancel]
    _ ≤ ((a - b) / b) ^ β / β := log_add_one_le_rpow_div (by positivity) hβ hβ1
    _ = (a - b) ^ β / β * b ^ (-β) := by
        rw [div_rpow hab' hb.le, rpow_neg hb.le]
        ring

/-- For `0 ≤ β ≤ 1` the increments of the reciprocal on `(0, ∞)` satisfy
`|a⁻¹ - b⁻¹| ≤ |a - b| ^ β * min a b ^ (-(1 + β))`. -/
theorem abs_inv_sub_inv_le_rpow {a b β : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 ≤ β)
    (hβ1 : β ≤ 1) : |a⁻¹ - b⁻¹| ≤ |a - b| ^ β * min a b ^ (-(1 + β)) := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a, min_comm]
    exact this hb ha (le_of_not_ge hab)
  have hab' := sub_nonneg.2 hab
  -- `t = (a - b) / a ≤ 1` is at most `t ^ β ≤ ((a - b) / b) ^ β`.
  have ht : (a - b) / a ≤ ((a - b) / b) ^ β :=
    calc (a - b) / a ≤ ((a - b) / a) ^ β :=
          self_le_rpow_of_le_one (by positivity) ((div_le_one ha).2 (by linarith)) hβ1
      _ ≤ ((a - b) / b) ^ β := by gcongr
  rw [min_eq_right hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (inv_anti₀ hb hab)),
    abs_of_nonneg hab']
  calc b⁻¹ - a⁻¹ = (a - b) / a * b⁻¹ := by field_simp
    _ ≤ ((a - b) / b) ^ β * b⁻¹ := by gcongr
    _ = (a - b) ^ β * b ^ (-(1 + β)) := by
        rw [div_rpow hab' hb.le, neg_add, rpow_add hb, rpow_neg_one, rpow_neg hb.le]
        ring

/-- `c² / cⁿ` as a real power. -/
private theorem rpow_mul_sq_div_pow {c : ℝ} (hc : 0 < c) (n : ℕ) (t : ℝ) :
    c ^ t * (c ^ 2 / c ^ n) = c ^ (2 - n + t) := by
  rw [← Real.rpow_natCast c 2, ← Real.rpow_natCast c n, ← Real.rpow_sub hc, ← Real.rpow_add hc]
  push_cast
  ring_nf

/-- A quotient `N / c ^ n` with `|N| ≤ L c²`, at distance `c ≤ 3 ρ` from the pole. -/
private theorem abs_div_pow_le_of_le_three_mul (n : ℕ) {L c ρ N β : ℝ} (hL : 0 ≤ L) (hc : 0 ≤ c)
    (hcρ : c ≤ 3 * ρ) (hN : |N| ≤ L * c ^ 2) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    |N / c ^ n| ≤ 3 * L * ρ ^ β * c ^ (2 - n - β) := by
  have hρ : 0 ≤ ρ := by linarith
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl : N = 0 := by simpa using hN
    simp only [zero_div, abs_zero]
    positivity
  have h3 : c ^ β ≤ 3 * ρ ^ β :=
    calc c ^ β ≤ (3 * ρ) ^ β := by gcongr
      _ = 3 ^ β * ρ ^ β := Real.mul_rpow (by norm_num) hρ
      _ ≤ 3 * ρ ^ β := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by norm_num) hβ1
  calc |N / c ^ n| ≤ L * c ^ 2 / c ^ n := by
        rw [abs_div, abs_of_pos (pow_pos hc n)]
        gcongr
    _ = L * c ^ β * c ^ (2 - n - β) := by
        rw [sub_eq_add_neg _ β, ← rpow_mul_sq_div_pow hc, ← mul_assoc, mul_assoc L,
          ← Real.rpow_add hc]
        simp [mul_div_assoc]
    _ ≤ L * (3 * ρ ^ β) * c ^ (2 - n - β) := by gcongr
    _ = _ := by ring

/-- The increment of a quotient `N / a ^ n` far from the pole, where `2 ρ ≤ a`, is `O(ρ a / a ^ n)`
if `|N'| ≤ L b²` and `|N - N'| ≤ L ρ (a + ρ)`. -/
private theorem abs_div_pow_sub_div_pow_le_of_two_mul_le (n : ℕ) {L a b ρ N N' : ℝ}
    (hab : |a - b| ≤ ρ) (hfar : 2 * ρ ≤ a) (hN' : |N'| ≤ L * b ^ 2)
    (hd : |N - N'| ≤ L * ρ * (a + ρ)) :
    |N / a ^ n - N' / b ^ n| ≤ (3 / 2 + 3 / 2 * n * 3 ^ n) * L * (ρ * a / a ^ n) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hab
  obtain ⟨hab1, hab2⟩ := abs_le.1 hab
  rcases (by linarith : 0 ≤ a).eq_or_lt with rfl | ha
  · -- `a = 0` forces `ρ = b = N' = N = 0`.
    obtain rfl : ρ = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    obtain rfl : N' = 0 := by simpa using hN'
    obtain rfl : N = 0 := by simpa using hd
    simp
  have hb : 0 < b := by linarith
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hN') (by positivity)
  have h1 : |(N - N') / a ^ n| ≤ L * (3 / 2) * (ρ * a / a ^ n) := by
    rw [abs_div, abs_of_pos (pow_pos ha n), ← mul_div_assoc]
    gcongr
    calc |N - N'| ≤ L * ρ * (a + ρ) := hd
      _ ≤ L * ρ * (3 / 2 * a) := by gcongr; linarith
      _ = _ := by ring
  have h2 : |b ^ n - a ^ n| ≤ ρ * n * (3 / 2 * a) ^ (n - 1) := by
    refine (abs_pow_sub_pow_le b a n).trans ?_
    rw [abs_sub_comm, abs_of_pos hb, abs_of_pos ha]
    gcongr
    exact max_le (by linarith) (by linarith)
  have h3 : |N' * (b ^ n - a ^ n) / (a ^ n * b ^ n)| ≤
      L * (3 / 2 * n * 3 ^ n) * (ρ * a / a ^ n) := by
    have hbn : (a / 2) ^ n ≤ b ^ n := by gcongr; linarith
    calc |N' * (b ^ n - a ^ n) / (a ^ n * b ^ n)|
        = |N'| * |b ^ n - a ^ n| / (a ^ n * b ^ n) := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < a ^ n * b ^ n)]
      _ ≤ L * (3 / 2 * a) ^ 2 * (ρ * n * (3 / 2 * a) ^ (n - 1)) / (a ^ n * (a / 2) ^ n) := by
          gcongr
          exact hN'.trans (by gcongr; linarith)
      _ = _ := by
          rcases n with - | k
          · simp
          have h32 : (3 : ℝ) ^ k = (3 / 2) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
          simp only [Nat.add_sub_cancel, mul_pow, div_pow, pow_succ] at h32 ⊢
          field_simp
  calc |N / a ^ n - N' / b ^ n|
      = |(N - N') / a ^ n + N' * (b ^ n - a ^ n) / (a ^ n * b ^ n)| := by
        congr 1
        field_simp
        ring
    _ ≤ L * (3 / 2) * (ρ * a / a ^ n) + L * (3 / 2 * n * 3 ^ n) * (ρ * a / a ^ n) :=
        (abs_add_le _ _).trans (add_le_add h1 h3)
    _ = _ := by ring

/-- The increments of a quotient `N / a ^ n` whose numerator vanishes to second order: if
`|N| ≤ L a²`, `|N'| ≤ L b²` and `|N - N'| ≤ L ρ (a + ρ)`, where `|a - b| ≤ ρ`, then
`|N / a ^ n - N' / b ^ n|` is at most a constant times `L ρ^β (a^(2 - n - β) + b^(2 - n - β))`. -/
theorem abs_div_pow_sub_div_pow_le (n : ℕ) {L a b ρ N N' β : ℝ} (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : |a - b| ≤ ρ) (hN : |N| ≤ L * a ^ 2) (hN' : |N'| ≤ L * b ^ 2)
    (hd : |N - N'| ≤ L * ρ * (a + ρ)) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    |N / a ^ n - N' / b ^ n| ≤
      (3 + 2 * n * 3 ^ n) * L * ρ ^ β * (a ^ (2 - n - β) + b ^ (2 - n - β)) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hab
  obtain ⟨hab1, hab2⟩ := abs_le.1 hab
  rcases lt_or_ge a (2 * ρ) with hnear | hfar
  · -- Near the pole each of the two quotients is bounded separately.
    calc |N / a ^ n - N' / b ^ n| ≤ |N / a ^ n| + |N' / b ^ n| := abs_sub _ _
      _ ≤ 3 * L * ρ ^ β * a ^ (2 - n - β) + 3 * L * ρ ^ β * b ^ (2 - n - β) :=
          add_le_add (abs_div_pow_le_of_le_three_mul n hL ha (by linarith) hN hβ hβ1)
            (abs_div_pow_le_of_le_three_mul n hL hb (by linarith) hN' hβ hβ1)
      _ = 3 * L * ρ ^ β * (a ^ (2 - n - β) + b ^ (2 - n - β)) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
  rcases ha.eq_or_lt with rfl | ha
  · -- `a = 0` forces `b = 0` and `N = N' = 0`.
    obtain rfl : b = 0 := by linarith
    obtain rfl : N = 0 := by simpa using hN
    obtain rfl : N' = 0 := by simpa using hN'
    simp only [zero_div, sub_zero, abs_zero]
    positivity
  have h : ρ * a / a ^ n ≤ ρ ^ β * a ^ (2 - n - β) :=
    calc ρ * a / a ^ n = ρ ^ β * ρ ^ (1 - β) * a / a ^ n := by
          rw [← Real.rpow_add_of_nonneg hρ hβ (sub_nonneg.2 hβ1), add_sub_cancel, Real.rpow_one]
      _ ≤ ρ ^ β * a ^ (1 - β) * a / a ^ n := by gcongr; linarith
      _ = ρ ^ β * (a ^ (-β) * (a ^ 2 / a ^ n)) := by
          rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
          ring
      _ = _ := by rw [rpow_mul_sq_div_pow ha, ← sub_eq_add_neg]
  calc |N / a ^ n - N' / b ^ n| ≤ (3 / 2 + 3 / 2 * n * 3 ^ n) * L * (ρ * a / a ^ n) :=
        abs_div_pow_sub_div_pow_le_of_two_mul_le n hab hfar hN' hd
    _ ≤ (3 + 2 * n * 3 ^ n) * L * (ρ ^ β * (a ^ (2 - n - β) + b ^ (2 - n - β))) := by
        gcongr
        · norm_num
        · norm_num
        · exact h.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
    _ = _ := by ring

end Real

namespace TauCeti

/-- For `α ≤ 1`, the cusp `x ↦ ‖x‖ ^ α` is `α`-Hölder with constant `1`. -/
theorem holderWith_norm_rpow {E : Type*} [SeminormedAddGroup E] {α : ℝ≥0} (hα : α ≤ 1) :
    HolderWith 1 α (fun x : E ↦ ‖x‖ ^ (α : ℝ)) := by
  refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  refine (Real.abs_rpow_sub_rpow_le (norm_nonneg x) (norm_nonneg y) α.coe_nonneg hα).trans ?_
  gcongr
  simpa only [dist_zero_right] using abs_dist_sub_le x y 0

/-- For `α ≤ 1`, the truncated cusp `x ↦ min (‖x‖ ^ α) 1` is `α`-Hölder with constant `1`. -/
theorem holderWith_min_norm_rpow_one {E : Type*} [SeminormedAddGroup E] {α : ℝ≥0}
    (hα : α ≤ 1) : HolderWith 1 α (fun x : E ↦ min (‖x‖ ^ (α : ℝ)) 1) := by
  simpa [Function.comp_def] using
    (LipschitzWith.id.min_const 1).comp_holderWith (holderWith_norm_rpow (E := E) hα)

/-- Along a vector `v`, the cusp `x ↦ ‖x‖ ^ α`, `α ≤ 1`, truncated at height `1` is `α`-Hölder
with constant `‖v‖₊`. -/
theorem holderWith_min_norm_rpow_smul {E Y : Type*} [SeminormedAddGroup E]
    [SeminormedAddGroup Y] [SMul ℝ Y] [IsBoundedSMul ℝ Y] {α : ℝ≥0} (hα : α ≤ 1) (v : Y) :
    HolderWith ‖v‖₊ α fun x : E ↦ min (‖x‖ ^ (α : ℝ)) 1 • v := by
  simpa using holderOnWith_univ.1
    ((holderOnWith_univ.2 (holderWith_min_norm_rpow_one (E := E) hα)).smul_const v)

/-- For `β ≤ 1`, the signed power `|x|^β sgn(x)^j` is `β`-Hölder with constant `2`. -/
theorem holderWith_abs_rpow_mul_sign_pow {β : ℝ≥0} (hβ1 : β ≤ 1) (j : ℕ) :
    HolderWith 2 β (fun x : ℝ ↦ |x| ^ (β : ℝ) * Real.sign x ^ j) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  have hxy : 0 ≤ |x - y| ^ (β : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  by_cases hs : Real.sign x ^ j = Real.sign y ^ j
  · -- Equal signs: the Hölder bound of the cusp `|x| ^ β`.
    have hcusp := (holderWith_norm_rpow (E := ℝ) hβ1).dist_le x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, Real.norm_eq_abs,
      Real.norm_eq_abs] at hcusp
    rw [hs, ← sub_mul, abs_mul]
    calc |(|x| ^ (β : ℝ) - |y| ^ (β : ℝ))| * |Real.sign y ^ j|
        ≤ |(|x| ^ (β : ℝ) - |y| ^ (β : ℝ))| :=
          mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sign_pow_le_one y j)
      _ ≤ 2 * |x - y| ^ (β : ℝ) := by linarith
  · -- Different signs: `x` and `y` lie on opposite sides of `0`, so both are at most `|x - y|`.
    have hmul : x * y ≤ 0 := by
      by_contra h
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.1 h) with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hs (by rw [Real.sign_of_pos hx, Real.sign_of_pos hy])
      · exact hs (by rw [Real.sign_of_neg hx, Real.sign_of_neg hy])
    have hx : |x| ≤ |x - y| := sq_le_sq.mp (by nlinarith)
    have hy : |y| ≤ |x - y| := sq_le_sq.mp (by nlinarith)
    calc |(|x| ^ (β : ℝ) * Real.sign x ^ j - |y| ^ (β : ℝ) * Real.sign y ^ j)|
        ≤ |(|x| ^ (β : ℝ) * Real.sign x ^ j)| + |(|y| ^ (β : ℝ) * Real.sign y ^ j)| :=
          abs_sub _ _
      _ ≤ |x| ^ (β : ℝ) + |y| ^ (β : ℝ) :=
          add_le_add (abs_abs_rpow_mul_sign_pow_le j x) (abs_abs_rpow_mul_sign_pow_le j y)
      _ ≤ |x - y| ^ (β : ℝ) + |x - y| ^ (β : ℝ) :=
          add_le_add (Real.rpow_le_rpow (abs_nonneg _) hx β.coe_nonneg)
            (Real.rpow_le_rpow (abs_nonneg _) hy β.coe_nonneg)
      _ = 2 * |x - y| ^ (β : ℝ) := by ring

/-- For `s < β` with `s ≠ 0`, and `c ≠ 0`, a function equal to `k + c ‖x‖ ^ s` on a neighbourhood
`S` of the origin of a nontrivial real normed space is not `β`-Hölder on `S`, whatever the
constant: it differs from its value at the origin by `|c| t ^ s` at distance `t`. -/
theorem not_holderOnWith_of_eqOn_add_mul_norm_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {s : ℝ} (hs : s ≠ 0) {β : ℝ≥0} (hβ : s < β) {S : Set E}
    (hS : S ∈ 𝓝 0) (k c : ℝ) (hc : c ≠ 0) {g : E → ℝ}
    (hg : Set.EqOn g (fun x ↦ k + c * ‖x‖ ^ s) S) (C : ℝ≥0) : ¬ HolderOnWith C β g S := by
  intro h
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS
  have hc' : 0 < |c| := abs_pos.2 hc
  -- At distance `t ∈ (0, r / 2]` the Hölder bound reads `|c| t ^ s ≤ C t ^ β`.
  refine absurd (le_of_forall_mem_Ioc_rpow_le_mul_rpow (C := C / |c|) (half_pos hr)
    fun t ht ↦ ?_) (not_le.2 hβ)
  have hnorm : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.1.le]
  have hmem : t • e ∈ S := hball (by
    rw [mem_ball_zero_iff, hnorm]
    linarith [ht.2])
  have hdist := h.dist_le hmem (mem_of_mem_nhds hS)
  rw [hg hmem, hg (mem_of_mem_nhds hS), dist_zero_right, hnorm, Real.dist_eq] at hdist
  simp only [hnorm, norm_zero, Real.zero_rpow hs, mul_zero, add_zero, add_sub_cancel_left,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 s)] at hdist
  rw [div_mul_eq_mul_div, le_div_iff₀ hc']
  linarith

end TauCeti
