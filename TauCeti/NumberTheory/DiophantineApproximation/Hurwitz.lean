/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents
public import TauCeti.NumberTheory.Real.GoldenRatio

import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Data.Rat.BoundedDen

/-!
# Hurwitz's theorem: three consecutive convergents and sharpness at the golden ratio

Hurwitz's theorem (`Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational`) states
that every irrational number `ξ` has infinitely many rational approximations `r` with
`|ξ - r| < 1 / (√5 * r.den ^ 2)`. This file proves that the constant `√5` cannot be improved for the
golden ratio `φ`: for every `c > √5`, only finitely many rationals `r` satisfy
`|φ - r| < 1 / (c * r.den ^ 2)`.

The proof of the sharpness does not use continued fractions. For integers `p` and `q` that are
not both zero, the product `(q * φ - p) * (q * ψ - p) = p ^ 2 - p * q - q ^ 2` is a nonzero
integer, where `ψ` is the conjugate of `φ`, so `1 ≤ |q * φ - p| * |q * ψ - p|`. Since
`q * ψ - p = q * φ - p - q * √5`, the number `x = |q * φ - p|` satisfies
`1 ≤ x * (x + |q| * √5)` (`TauCeti.one_le_abs_mul_goldenRatio_sub_mul_add`). Now let `c > √5`.
If `p / q` with `q > 0` satisfies `|φ - p / q| < 1 / (c * q ^ 2)`, then `x * (c * q) < 1`, and the
two inequalities give `q ^ 2 * (c * (c - √5)) < 1`. Because `c * (c - √5) > 0`, this bounds the
denominator `q`, and a bounded set contains finitely many rationals of bounded denominator.

The approximations that Hurwitz's theorem produces can be taken among the convergents
`pₖ / qₖ`: of any three consecutive convergents, one satisfies `qₖ |qₖ ξ - pₖ| < 1 / √5`. If two
consecutive convergents fail this, the identity `|εₙ| qₙ₊₁ + |εₙ₊₁| qₙ = 1` for the errors
`εₖ = qₖ ξ - pₖ` gives `qₙ₊₁ ^ 2 - √5 qₙ qₙ₊₁ + qₙ ^ 2 ≤ 0`, hence `qₙ₊₁ < φ qₙ`; the inequality is
strict because `φ` is irrational. Two such ratios contradict `qₙ₊₂ ≥ qₙ₊₁ + qₙ`. This holds for
every real `ξ`: once the expansion has terminated, the error vanishes.

## Main results

* `TauCeti.finite_setOf_abs_goldenRatio_sub_lt_of_sqrt_five_lt`: sharpness of Hurwitz's theorem
  at `φ`: for `c > √5`, only finitely many rationals `r` satisfy
  `|φ - r| < 1 / (c * r.den ^ 2)`.
* `Real.convDen_succ_lt_goldenRatio_mul_convDen`: if two consecutive convergents fail Hurwitz's
  bound, then `qₙ₊₁ < φ qₙ`.
* `Real.exists_convDen_mul_abs_convErr_lt_inv_sqrt_five`: one of three consecutive convergents
  satisfies `qₖ |qₖ ξ - pₖ| < 1 / √5`.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, ch. XI, §§11.8
  and 11.9.
-/

public section

open scoped goldenRatio
open Real

namespace TauCeti

/-- For `c ≥ 0`, an integer `p` and a natural number `q` with `|q * φ - p| * (c * q) < 1` satisfy
`q ^ 2 * (c * (c - √5)) < 1`. For `c > √5` this bounds `q`. -/
private theorem sq_mul_lt_one_of_abs_mul_goldenRatio_sub_mul_lt {c : ℝ} (hc : 0 ≤ c) (p : ℤ)
    (q : ℕ) (h : |q * φ - p| * (c * q) < 1) : (q : ℝ) ^ 2 * (c * (c - √5)) < 1 := by
  rcases le_or_gt c √5 with hc5 | hc5
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (q : ℝ))
      (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hc5))]
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hc0 : 0 < c := (Real.sqrt_nonneg 5).trans_lt hc5
  have hnorm := one_le_abs_mul_goldenRatio_sub_mul_add (p := p) (q := q)
    (Or.inr (Nat.cast_ne_zero.mpr hq))
  rw [Int.cast_natCast, Nat.abs_cast] at hnorm
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = q * φ - p := ⟨_, rfl⟩
  rw [← hx] at h hnorm
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = |x| * (c * q) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hw1 : w < 1 := hw ▸ h
  have key : c ^ 2 * (q : ℝ) ^ 2 ≤ w * w + w * (c * (q : ℝ) ^ 2 * √5) :=
    calc c ^ 2 * (q : ℝ) ^ 2 = c ^ 2 * (q : ℝ) ^ 2 * 1 := (mul_one _).symm
      _ ≤ c ^ 2 * (q : ℝ) ^ 2 * (|x| * (|x| + q * √5)) := by gcongr
      _ = w * w + w * (c * (q : ℝ) ^ 2 * √5) := by rw [hw]; ring
  have h1 : w * w < 1 := (mul_le_of_le_one_right hw0 hw1.le).trans_lt hw1
  have h2 : w * (c * (q : ℝ) ^ 2 * √5) ≤ c * (q : ℝ) ^ 2 * √5 :=
    mul_le_of_le_one_left (by positivity) hw1.le
  calc (q : ℝ) ^ 2 * (c * (c - √5)) = c ^ 2 * (q : ℝ) ^ 2 - c * (q : ℝ) ^ 2 * √5 := by ring
    _ < 1 := by linarith

/-- **Sharpness of Hurwitz's theorem at the golden ratio.** For every `c > √5`, only finitely many
rational numbers `r` satisfy `|φ - r| < 1 / (c * r.den ^ 2)`. -/
theorem finite_setOf_abs_goldenRatio_sub_lt_of_sqrt_five_lt {c : ℝ} (hc : √5 < c) :
    {r : ℚ | |φ - r| < 1 / (c * (r.den : ℝ) ^ 2)}.Finite := by
  have h5 : (1 : ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hc1 : 1 ≤ c := (h5.trans hc).le
  have hc0 : 0 < c := one_pos.trans_le hc1
  have hcc : 0 < c * (c - √5) := mul_pos hc0 (sub_pos.mpr hc)
  refine ((Metric.isBounded_ball (x := φ) (r := (1 : ℝ))).finite_setOf_rat_den_le
    ⌊1 / (c * (c - √5))⌋₊).subset fun r hr ↦ ?_
  simp only [Set.mem_ofPred_eq] at hr ⊢
  have hd0 : (0 : ℝ) < r.den := mod_cast r.den_pos
  have hd : (1 : ℝ) ≤ r.den := mod_cast r.den_pos
  -- clearing the denominator bounds `q * φ - p`
  have hx : |(r.den : ℝ) * φ - r.num| * (c * r.den) < 1 := by
    calc |(r.den : ℝ) * φ - r.num| * (c * r.den) = c * (r.den * |r.den * φ - r.num|) := by ring
      _ = |φ - r| * (c * (r.den : ℝ) ^ 2) := by
        rw [mul_abs_mul_sub_eq_sq_mul_abs_sub_div hd0, ← Rat.cast_def]
        ring
      _ < 1 := (lt_div_iff₀ (by positivity)).mp hr
  -- hence the denominator is bounded
  have hden : (r.den : ℝ) ^ 2 * (c * (c - √5)) < 1 :=
    sq_mul_lt_one_of_abs_mul_goldenRatio_sub_mul_lt hc0.le r.num r.den hx
  refine ⟨Nat.le_floor ?_, ?_⟩
  · rw [le_div_iff₀ hcc]
    nlinarith
  -- and the approximation inequality puts `r` in the unit ball around `φ`
  · rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
    exact hr.trans_le ((div_le_one (by positivity)).mpr
      (one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hd)))

end TauCeti

namespace Real

open GenContFract
open GenContFract (of)

variable {ξ : ℝ} {n : ℕ}

/-- For `0 ≤ x`, the inequality `y ^ 2 - √5 x y + x ^ 2 ≤ 0` gives `y ≤ φ x`: the roots of
`t ^ 2 - √5 t + 1` are `φ` and `φ - 1`. -/
private theorem le_goldenRatio_mul_of_sq_sub_sqrt_five_mul_add_sq_nonpos {x y : ℝ} (hx : 0 ≤ x)
    (h : y ^ 2 - √5 * x * y + x ^ 2 ≤ 0) : y ≤ φ * x := by
  have hs2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : (y - φ * x) * (y - (φ - 1) * x) = y ^ 2 - √5 * x * y + x ^ 2 := by
    rw [goldenRatio]
    linear_combination (x ^ 2 / 4) * hs2
  by_contra hc
  have h₁ : 0 < y - φ * x := sub_pos.2 (not_le.1 hc)
  have h₂ : 0 < y - (φ - 1) * x := by nlinarith
  nlinarith [mul_pos h₁ h₂]

/-- If two consecutive convergents `pₙ / qₙ` and `pₙ₊₁ / qₙ₊₁` both satisfy
`qₖ |qₖ ξ - pₖ| ≥ 1 / √5`, then `qₙ₊₁ < φ qₙ`. -/
theorem convDen_succ_lt_goldenRatio_mul_convDen
    (hn : 1 / √5 ≤ ξ.convDen n * |ξ.convErr n|)
    (hn₁ : 1 / √5 ≤ ξ.convDen (n + 1) * |ξ.convErr (n + 1)|) :
    (ξ.convDen (n + 1) : ℝ) < φ * ξ.convDen n := by
  -- After termination the error vanishes, against `hn`.
  have h : ¬(of ξ).TerminatedAt n := fun ht ↦ by
    rw [convErr_eq_zero_of_terminatedAt ht, abs_zero, mul_zero] at hn
    exact (by positivity : (0 : ℝ) < 1 / √5).not_ge hn
  have key := abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen h
  have hx : (0 : ℝ) < ξ.convDen n := cast_convDen_pos ξ n
  set x : ℝ := (ξ.convDen n : ℝ)
  set y : ℝ := (ξ.convDen (n + 1) : ℝ)
  set e := |ξ.convErr n|
  set f := |ξ.convErr (n + 1)|
  rw [div_le_iff₀ (by positivity)] at hn hn₁
  -- `y ^ 2 + x ^ 2 ≤ √5 x y (e y + f x) = √5 x y`
  have hq : y ^ 2 - √5 * x * y + x ^ 2 ≤ 0 := by
    have heq : √5 * x * y = y ^ 2 * (x * e * √5) + x ^ 2 * (y * f * √5) := by
      linear_combination (-(√5 * x * y)) * key
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg y),
      mul_le_mul_of_nonneg_left hn₁ (sq_nonneg x)]
  refine (le_goldenRatio_mul_of_sq_sub_sqrt_five_mul_add_sq_nonpos hx.le hq).lt_of_ne fun heq ↦
    goldenRatio_irrational ⟨(ξ.convDen (n + 1) : ℚ) / ξ.convDen n, ?_⟩
  push_cast
  rw [div_eq_iff hx.ne']
  exact heq

/-- **Hurwitz's theorem for three consecutive convergents.** For every real `ξ`, among the
convergents `pₖ / qₖ` with `k = n`, `n + 1`, `n + 2`, one satisfies `qₖ |qₖ ξ - pₖ| < 1 / √5`.

See Hardy and Wright, ch. XI, §11.9. -/
theorem exists_convDen_mul_abs_convErr_lt_inv_sqrt_five (ξ : ℝ) (n : ℕ) :
    ∃ k, n ≤ k ∧ k ≤ n + 2 ∧ (ξ.convDen k : ℝ) * |ξ.convErr k| < 1 / √5 := by
  by_cases h₁ : (of ξ).TerminatedAt (n + 1)
  · refine ⟨n + 1, by omega, by omega, ?_⟩
    rw [convErr_eq_zero_of_terminatedAt h₁, abs_zero, mul_zero]
    positivity
  -- If all three fail, then `qₙ₊₁ < φ qₙ`, `qₙ₊₂ < φ qₙ₊₁` and `qₙ₊₂ ≥ qₙ₊₁ + qₙ`.
  by_contra hne
  push Not at hne
  have hA := convDen_succ_lt_goldenRatio_mul_convDen (hne n le_rfl (by omega))
    (hne (n + 1) (by omega) (by omega))
  have hB := convDen_succ_lt_goldenRatio_mul_convDen (hne (n + 1) (by omega) (by omega))
    (hne (n + 2) (by omega) (by omega))
  have hrec : (ξ.convDen (n + 1) : ℝ) + ξ.convDen n ≤ ξ.convDen (n + 2) := by
    rw [convDen_add_two_eq_partQuot_mul_add h₁]
    have : (1 : ℝ) ≤ ξ.partQuot (n + 1) := mod_cast one_le_partQuot h₁
    push_cast
    nlinarith [cast_convDen_pos ξ (n + 1)]
  -- `qₙ < (φ - 1) qₙ₊₁`, so `φ qₙ < φ (φ - 1) qₙ₊₁ = qₙ₊₁`.
  have h₃ : (ξ.convDen n : ℝ) < (φ - 1) * ξ.convDen (n + 1) := by linarith
  have hφ : φ * (φ - 1) = 1 := by linear_combination goldenRatio_sq
  nlinarith [mul_lt_mul_of_pos_left h₃ goldenRatio_pos]

end Real
