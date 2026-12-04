/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents

/-!
# Convergents are best approximations

Let `pₖ / qₖ = ξ.convergent k` be the convergents of a real number `ξ`, in lowest terms.
This file proves Lagrange's best approximation property: no `q` with `0 < |q| < qₙ₊₁` brings `q ξ`
closer to an integer than `qₙ ξ` comes to `pₙ`,

`|qₙ ξ - pₙ| ≤ |q ξ - p|` for all integers `p` and `q` with `0 < |q| < qₙ₊₁`.

The proof writes `(p, q)` as an integer combination `a (pₙ, qₙ) + b (pₙ₊₁, qₙ₊₁)`, which the
determinant identity `pₙ qₙ₊₁ - pₙ₊₁ qₙ = ±1` allows
(`Real.exists_eq_mul_convDen_add_mul_convDen`). Take `q > 0`, replacing `(p, q)` by
`(-p, -q)` if necessary. Then `0 < q < qₙ₊₁` forces `a ≠ 0` and `a b ≤ 0`, and the errors
`qₙ ξ - pₙ` and `qₙ₊₁ ξ - pₙ₊₁` have opposite signs, so the two terms of
`q ξ - p = a (qₙ ξ - pₙ) + b (qₙ₊₁ ξ - pₙ₊₁)` do not cancel. Once the continued fraction has
terminated, `qₙ ξ - pₙ = 0` and there is nothing to prove; rational `ξ` need no separate statement.

This is the argument of Hardy and Wright, §10.15, Theorem 182, who expand `(p, q)` in two
consecutive convergents in the same way. Khinchin, Theorem 17, states the result as: every
convergent is a best approximation of the second kind.

## Main results

* `Real.abs_den_convergent_mul_sub_num_convergent_le`: the best approximation property.
* `Real.abs_den_convergent_mul_sub_num_convergent_le_norm`: the same, with the distance of
  `q ξ` to the nearest integer measured in `UnitAddCircle`.
* `Real.exists_convDen_add_two_eq_and_neg_one_pow_mul_sub_eq`: the data of this expansion before
  termination, with the signed error `(-1) ^ (n + 1) (q ξ - p) = -a |εₙ| + b |εₙ₊₁|`.
* `Real.abs_convErr_succ_le_neg_one_pow_mul_sub`: a one-sided version, for `0 < q < qₙ₊₂` and
  a signed error of the sign of `qₙ₊₁ ξ - pₙ₊₁`, by the same expansion.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Ch. X, §10.15
  (Approximation by convergents), Theorem 182.
* A. Ya. Khinchin, *Continued Fractions*, Ch. II, §6 (Convergents as best approximations),
  Theorem 17.
-/

public section

open GenContFract
open GenContFract (of)

namespace Real

/-- The best approximation property for a positive denominator `q < qₙ₊₁`. -/
private theorem abs_den_convergent_mul_sub_num_convergent_le_of_pos (ξ : ℝ) (n : ℕ) {q : ℤ}
    (hq : 0 < q) (hq' : q < (ξ.convergent (n + 1)).den) (p : ℤ) :
    |(ξ.convergent n).den * ξ - (ξ.convergent n).num| ≤ |q * ξ - p| := by
  by_cases hn : (of ξ).TerminatedAt n
  · rw [← convNum_def, ← convDen_def, ← convErr_def, convErr_eq_zero_of_terminatedAt hn, abs_zero]
    exact abs_nonneg _
  -- The coordinates of `(p, q)` in the basis `(pₙ, qₙ)`, `(pₙ₊₁, qₙ₊₁)`.
  obtain ⟨a, b, hqab, hpab⟩ := exists_eq_mul_convDen_add_mul_convDen hn q p
  rw [convDen_def, convDen_def] at hqab
  rw [convNum_def, convNum_def] at hpab
  -- The signs of the errors `εₖ = qₖ ξ - pₖ` alternate; `εₙ₊₁` vanishes after termination.
  set s : ℝ := (-1) ^ n
  have hx := neg_one_pow_mul_convErr_pos hn
  rw [convErr_def, convNum_def, convDen_def] at hx
  have hy : s * ((ξ.convergent (n + 1)).den * ξ - (ξ.convergent (n + 1)).num) ≤ 0 := by
    have := neg_one_pow_mul_convErr_nonneg ξ (n + 1)
    rw [convErr_def, convNum_def, convDen_def, pow_succ] at this
    linarith
  have hqR : (q : ℝ) = a * (ξ.convergent n).den + b * (ξ.convergent (n + 1)).den := by
    exact_mod_cast hqab
  have hpR : (p : ℝ) = a * (ξ.convergent n).num + b * (ξ.convergent (n + 1)).num := by
    exact_mod_cast hpab
  have herr : s * (q * ξ - p) =
      a * (s * ((ξ.convergent n).den * ξ - (ξ.convergent n).num)) +
        b * (s * ((ξ.convergent (n + 1)).den * ξ - (ξ.convergent (n + 1)).num)) := by
    rw [hpR, hqR]; ring
  have hQ : (0 : ℤ) < (ξ.convergent n).den := mod_cast (ξ.convergent n).pos
  have hs : |s| = 1 := by simp [s]
  have habs : ∀ x : ℝ, |x| = |s * x| := fun x ↦ by rw [abs_mul, hs, one_mul]
  rw [habs, habs (_ - _), abs_of_pos hx]
  rcases le_or_gt b 0 with hb | hb
  · -- `b ≤ 0` forces `a ≥ 1`, and both terms are at least `0`, the first at least `εₙ`.
    have ha : 1 ≤ a := by nlinarith [hQ, hq']
    have ha' : (1 : ℝ) ≤ a := mod_cast ha
    have hb' : (b : ℝ) ≤ 0 := mod_cast hb
    refine le_abs.2 (Or.inl ?_)
    rw [herr]
    nlinarith
  · -- `b ≥ 1` forces `a ≤ -1`, and both terms are at most `0`, the first at most `-εₙ`.
    have ha : a ≤ -1 := by nlinarith [hQ, hq']
    have ha' : (a : ℝ) ≤ -1 := mod_cast ha
    have hb' : (0 : ℝ) < b := mod_cast hb
    refine le_abs.2 (Or.inr ?_)
    rw [herr]
    nlinarith

/-- **Lagrange's best approximation property.** For a real `ξ` with convergents `pₖ / qₖ`, no
integers `p` and `q` with `0 < |q| < qₙ₊₁` satisfy `|q ξ - p| < |qₙ ξ - pₙ|`.

See Hardy and Wright, *An Introduction to the Theory of Numbers*, §10.15, Theorem 182, and
Khinchin, *Continued Fractions*, Ch. II, §6, Theorem 17. -/
theorem abs_den_convergent_mul_sub_num_convergent_le (ξ : ℝ) (n : ℕ) {q : ℤ}
    (hq : q ≠ 0) (hq' : q.natAbs < (ξ.convergent (n + 1)).den) (p : ℤ) :
    |(ξ.convergent n).den * ξ - (ξ.convergent n).num| ≤ |q * ξ - p| := by
  rcases hq.lt_or_gt with h | h
  · have := abs_den_convergent_mul_sub_num_convergent_le_of_pos ξ n (q := -q) (by omega)
      (by omega) (-p)
    have hneg : ((-q : ℤ) : ℝ) * ξ - ((-p : ℤ) : ℝ) = -(q * ξ - p) := by push_cast; ring
    rwa [hneg, abs_neg] at this
  · exact abs_den_convergent_mul_sub_num_convergent_le_of_pos ξ n h (by omega) p

/-- **Lagrange's best approximation property**, measured in `UnitAddCircle`: for `0 < q < qₙ₊₁`,
the point `q ξ` is at least as far from an integer as `qₙ ξ` is from `pₙ`. -/
theorem abs_den_convergent_mul_sub_num_convergent_le_norm (ξ : ℝ) (n : ℕ) {q : ℕ}
    (hq : q ≠ 0) (hq' : q < (ξ.convergent (n + 1)).den) :
    |(ξ.convergent n).den * ξ - (ξ.convergent n).num| ≤ ‖((q * ξ : ℝ) : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  exact_mod_cast abs_den_convergent_mul_sub_num_convergent_le ξ n (q := q) (mod_cast hq)
    (by simpa using hq') (round ((q : ℝ) * ξ))

/-- The data of the expansion in two consecutive convergents, before termination: the next
partial denominator `c`, with `qₙ₊₂ = c qₙ₊₁ + qₙ` and `|εₙ| = c |εₙ₊₁| + |εₙ₊₂|` for the errors
`εₖ = qₖ ξ - pₖ`, and the coordinates `(a, b)` of `(q, p)` in the basis `(qₙ, pₙ)`,
`(qₙ₊₁, pₙ₊₁)`, in which the signed error is `(-1) ^ (n + 1) (q ξ - p) = -a |εₙ| + b |εₙ₊₁|`. -/
theorem exists_convDen_add_two_eq_and_neg_one_pow_mul_sub_eq {ξ : ℝ} {n : ℕ}
    (h : ¬(of ξ).TerminatedAt (n + 1)) (q p : ℤ) :
    ∃ c : ℕ, ξ.convDen (n + 2) = c * ξ.convDen (n + 1) + ξ.convDen n ∧
      |ξ.convErr n| = c * |ξ.convErr (n + 1)| + |ξ.convErr (n + 2)| ∧
      ∃ a b : ℤ, q = a * ξ.convDen n + b * ξ.convDen (n + 1) ∧
        (-1) ^ (n + 1) * (q * ξ - p) = -a * |ξ.convErr n| + b * |ξ.convErr (n + 1)| := by
  obtain ⟨c, hc⟩ := exists_nat_partDens_get?_eq h
  obtain ⟨a, b, hq, hp⟩ :=
    exists_eq_mul_convDen_add_mul_convDen (mt (terminated_stable n.le_succ) h) q p
  refine ⟨c, convDen_add_two hc, abs_convErr_eq_mul_abs_convErr_succ_add hc, a, b, hq, ?_⟩
  rw [mul_sub_eq_mul_convErr_add_mul_convErr hq hp, abs_convErr, abs_convErr]
  ring

/-- **One-sided best approximation.** For `0 < q < qₙ₊₂`, a signed error
`(-1) ^ (n + 1) (q ξ - p)` of the sign of `qₙ₊₁ ξ - pₙ₊₁`, or zero, is at least
`|qₙ₊₁ ξ - pₙ₊₁|`. -/
theorem abs_convErr_succ_le_neg_one_pow_mul_sub {ξ : ℝ} {n q : ℕ} (hq : 0 < q)
    (hq' : q < ξ.convDen (n + 2)) {p : ℤ} (hs : 0 ≤ (-1) ^ (n + 1) * (q * ξ - p)) :
    |ξ.convErr (n + 1)| ≤ (-1) ^ (n + 1) * (q * ξ - p) := by
  by_cases h : (of ξ).TerminatedAt (n + 1)
  · rwa [convErr_eq_zero_of_terminatedAt h, abs_zero]
  -- The coordinates of `(q, p)` in the basis `(qₙ, pₙ)`, `(qₙ₊₁, pₙ₊₁)`, and the next partial
  -- denominator `c`, with `qₙ₊₂ = c qₙ₊₁ + qₙ` and `|εₙ| = c |εₙ₊₁| + |εₙ₊₂|`.
  obtain ⟨c, hq2, hE, a, b, hqab, herr⟩ :=
    exists_convDen_add_two_eq_and_neg_one_pow_mul_sub_eq h q p
  rw [Int.cast_natCast] at herr
  have hF := abs_convErr_pos h
  have hE0 := abs_nonneg (ξ.convErr n)
  have hG := abs_nonneg (ξ.convErr (n + 2))
  have hq0 : (0 : ℤ) < ξ.convDen n := mod_cast convDen_pos ξ n
  have hq1 : (0 : ℤ) < ξ.convDen (n + 1) := mod_cast convDen_pos ξ (n + 1)
  rw [herr] at hs ⊢
  rcases le_or_gt a 0 with ha | ha
  · -- Since `0 < q`, `b ≥ 1`, and both terms are at least `0`, the second at least `|εₙ₊₁|`.
    have hb : 1 ≤ b := by
      by_contra hb
      have : (q : ℤ) ≤ 0 := by rw [hqab]; nlinarith
      omega
    have ha' : (a : ℝ) ≤ 0 := mod_cast ha
    have hb' : (1 : ℝ) ≤ b := mod_cast hb
    nlinarith
  · -- For `a ≥ 1` the sign forces `b ≥ c`, and then `q ≥ qₙ₊₂`.
    exfalso
    have ha' : (1 : ℝ) ≤ a := mod_cast ha
    have hbc : (c : ℝ) ≤ b := le_of_mul_le_mul_right (by nlinarith) hF
    have hbc' : (c : ℤ) ≤ b := mod_cast hbc
    have : (ξ.convDen (n + 2) : ℤ) ≤ q := by
      rw [hqab, hq2]
      push_cast
      nlinarith
    omega

end Real
