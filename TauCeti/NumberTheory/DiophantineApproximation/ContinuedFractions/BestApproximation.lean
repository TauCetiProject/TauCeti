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
As long as the expansion has not terminated at `n + 1`, both errors are nonzero and the inequality
is strict for every `(q, p) ≠ (qₙ, pₙ)` with `0 < q < qₙ₊₁`.

The property gives Lagrange's characterization: a positive `q` such that every `q'` with
`0 < q' < q` has `q' ξ` strictly farther from an integer than `q ξ` is a convergent denominator,
and every convergent denominator has this property.

This is the argument of Hardy and Wright, §10.15, Theorem 182, who expand `(p, q)` in two
consecutive convergents in the same way. Khinchin, Theorem 17, states the result as: every
convergent is a best approximation of the second kind.

## Main results

* `Real.abs_den_convergent_mul_sub_num_convergent_le`: the best approximation property.
* `Real.abs_den_convergent_mul_sub_num_convergent_le_norm`: the same, with the distance of
  `q ξ` to the nearest integer measured in `UnitAddCircle`.
* `Real.abs_convErr_lt_abs_mul_sub`, `Real.abs_convErr_lt_norm`: the strict form, before
  termination at `n + 1`.
* `Real.norm_convDen_mul_lt_norm`: for `0 < q < qₙ`, `q ξ` is strictly farther from an integer
  than `qₙ ξ`.
* `Real.isBestApprox_iff`: Lagrange's characterization: the best approximations of the second
  kind are exactly the convergent denominators `qₙ`.
* `Real.exists_convDen_add_two_eq_and_neg_one_pow_mul_sub_eq`: the data of this expansion before
  termination, with the signed error `(-1) ^ (n + 1) (q ξ - p) = -a |εₙ| + b |εₙ₊₁|`.
* `Real.abs_convErr_succ_le_neg_one_pow_mul_sub`: a one-sided version, for `0 < q < qₙ₊₂` and
  a signed error of the sign of `qₙ₊₁ ξ - pₙ₊₁`, by the same expansion.
* `Real.one_div_partQuot_add_two_lt_mul_abs_mul_sub_round`: for `qₙ ≤ q < qₙ₊₁`, the scaled
  distance `q |q ξ - round (q ξ)|` exceeds `1 / (aₙ₊₁ + 2)`.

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
  rw [← convNum_def, ← convDen_def, ← convErr_def]
  rw [← convDen_def] at hq'
  by_cases hn : (of ξ).TerminatedAt n
  · rw [convErr_eq_zero_of_terminatedAt hn, abs_zero]
    exact abs_nonneg _
  -- The coordinates of `(q, p)` in the basis `(qₙ, pₙ)`, `(qₙ₊₁, pₙ₊₁)`.
  obtain ⟨a, b, hqab, hpab⟩ := exists_eq_mul_convDen_add_mul_convDen hn q p
  -- The signs of the errors `εₖ = qₖ ξ - pₖ` alternate; `εₙ₊₁` vanishes after termination.
  set s : ℝ := (-1) ^ n
  have hx := neg_one_pow_mul_convErr_pos hn
  have hy : s * ξ.convErr (n + 1) ≤ 0 := by
    have := neg_one_pow_mul_convErr_nonneg ξ (n + 1)
    rw [pow_succ] at this
    linarith
  have herr : s * (q * ξ - p) = a * (s * ξ.convErr n) + b * (s * ξ.convErr (n + 1)) := by
    rw [mul_sub_eq_mul_convErr_add_mul_convErr hqab hpab]; ring
  have hQ : (0 : ℤ) < ξ.convDen n := mod_cast convDen_pos ξ n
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

/-- **Lagrange's best approximation property, strict form.** Before termination at `n + 1`, every
pair `(q, p)` other than `(qₙ, pₙ)` with `0 < q < qₙ₊₁` has `|qₙ ξ - pₙ| < |q ξ - p|`.

The hypothesis cannot be dropped: for `ξ = 2 / 5 = [0; 2, 2]` the expansion terminates at `2`,
and `n = 1`, `(q, p) = (3, 1)` give `|q₁ ξ - p₁| = |q ξ - p| = 1 / 5`.

See Hardy and Wright, §10.15, Theorem 182. -/
theorem abs_convErr_lt_abs_mul_sub {ξ : ℝ} {n q : ℕ} (h : ¬(of ξ).TerminatedAt (n + 1))
    (hq : 0 < q) (hq' : q < ξ.convDen (n + 1)) {p : ℤ}
    (hne : (q, p) ≠ (ξ.convDen n, ξ.convNum n)) :
    |ξ.convErr n| < |q * ξ - p| := by
  have hn : ¬(of ξ).TerminatedAt n := mt (terminated_stable n.le_succ) h
  -- The coordinates of `(q, p)` in the basis `(qₙ, pₙ)`, `(qₙ₊₁, pₙ₊₁)`, in which the signed
  -- error is `(-1) ^ n (q ξ - p) = a |εₙ| - b |εₙ₊₁|`.
  obtain ⟨a, b, hqab, hpab⟩ := exists_eq_mul_convDen_add_mul_convDen hn q p
  have herr : (-1) ^ n * (q * ξ - p) = a * |ξ.convErr n| - b * |ξ.convErr (n + 1)| := by
    have := mul_sub_eq_mul_convErr_add_mul_convErr hqab hpab
    push_cast at this
    rw [this, abs_convErr, abs_convErr, pow_succ]
    ring
  have hE := abs_convErr_pos hn
  have hF := abs_convErr_pos h
  have hQ : (0 : ℤ) < ξ.convDen n := mod_cast convDen_pos ξ n
  have hq₀ : (0 : ℤ) < q := mod_cast hq
  have hq₁ : (q : ℤ) < ξ.convDen (n + 1) := mod_cast hq'
  rw [← one_mul |(q : ℝ) * ξ - p|, ← abs_neg_one_pow n, ← abs_mul, herr]
  rcases le_or_gt b 0 with hb | hb
  · -- `b ≤ 0` forces `a ≥ 1`, and `(a, b) ≠ (1, 0)` since `(q, p) ≠ (qₙ, pₙ)`.
    have ha : 1 ≤ a := by nlinarith [hQ, hq₀]
    have hab : 2 ≤ a ∨ b ≤ -1 := by
      by_contra! hab
      obtain rfl : a = 1 := by omega
      obtain rfl : b = 0 := by omega
      refine hne (Prod.ext ?_ ?_)
      · simpa using hqab
      · simpa using hpab
    refine lt_abs.2 (Or.inl ?_)
    rcases hab with ha2 | hb1
    · have : (2 : ℝ) ≤ a := mod_cast ha2
      have : (b : ℝ) ≤ 0 := mod_cast hb
      nlinarith
    · have : (1 : ℝ) ≤ a := mod_cast ha
      have : (b : ℝ) ≤ -1 := mod_cast hb1
      nlinarith
  · -- `b ≥ 1` forces `a ≤ -1`, and both terms have the same sign.
    have ha : a ≤ -1 := by nlinarith [hQ, hq₁]
    have : (a : ℝ) ≤ -1 := mod_cast ha
    have : (1 : ℝ) ≤ b := mod_cast hb
    refine lt_abs.2 (Or.inr ?_)
    nlinarith

/-- **Lagrange's best approximation property, strict form**, measured in `UnitAddCircle`: before
termination at `n + 1`, every `q ≠ qₙ` with `0 < q < qₙ₊₁` brings `q ξ` strictly farther from an
integer than `qₙ ξ` is from `pₙ`. -/
theorem abs_convErr_lt_norm {ξ : ℝ} {n q : ℕ} (h : ¬(of ξ).TerminatedAt (n + 1)) (hq : 0 < q)
    (hq' : q < ξ.convDen (n + 1)) (hne : q ≠ ξ.convDen n) :
    |ξ.convErr n| < ‖((q * ξ : ℝ) : UnitAddCircle)‖ := by
  rw [UnitAddCircle.norm_eq]
  exact abs_convErr_lt_abs_mul_sub h hq hq' (by simp [hne])

/-- The distance of `qₙ ξ` to the nearest integer is at most the error `|qₙ ξ - pₙ|`. -/
theorem norm_convDen_mul_le_abs_convErr (ξ : ℝ) (n : ℕ) :
    ‖((ξ.convDen n * ξ : ℝ) : UnitAddCircle)‖ ≤ |ξ.convErr n| := by
  rw [UnitAddCircle.norm_eq, convErr_def]
  exact round_le _ _

/-- **Convergent denominators are best approximations.** For `0 < q < qₙ`, the point `q ξ` is
strictly farther from an integer than `qₙ ξ` is. -/
theorem norm_convDen_mul_lt_norm (ξ : ℝ) (n : ℕ) {q : ℕ} (hq : 0 < q) (hq' : q < ξ.convDen n) :
    ‖((ξ.convDen n * ξ : ℝ) : UnitAddCircle)‖ < ‖((q * ξ : ℝ) : UnitAddCircle)‖ := by
  induction n with
  | zero => rw [convDen_zero] at hq'; omega
  | succ n ih =>
    rcases (monotone_convDen ξ n.le_succ).lt_or_eq with h | h
    · calc _ ≤ |ξ.convErr (n + 1)| := norm_convDen_mul_le_abs_convErr ξ (n + 1)
        _ < |ξ.convErr n| := abs_convErr_succ_lt (not_terminatedAt_of_convDen_lt h)
        _ ≤ _ := by
          rw [convErr_def, convNum_def, convDen_def]
          exact abs_den_convergent_mul_sub_num_convergent_le_norm ξ n hq.ne'
            (by rwa [← convDen_def])
    · rw [← h] at hq' ⊢
      exact ih hq'

/-- **Lagrange's characterization of best approximations.** A positive `q` is a best approximation
of the second kind of `ξ`, in that every `q'` with `0 < q' < q` brings `q' ξ` strictly farther from
an integer than `q ξ`, exactly when `q = qₙ` for some `n ≥ 0`. Since `q₀ = 1`, the case `q = 1`
is included.

See Hardy and Wright, §10.15, and Khinchin, Ch. II, §6. -/
theorem isBestApprox_iff {ξ : ℝ} {q : ℕ} (hq : 0 < q) :
    (∀ q' : ℕ, 0 < q' → q' < q →
        ‖((q * ξ : ℝ) : UnitAddCircle)‖ < ‖((q' * ξ : ℝ) : UnitAddCircle)‖) ↔
      ∃ n, ξ.convDen n = q := by
  refine ⟨fun hbest ↦ ?_, ?_⟩
  swap
  · rintro ⟨n, rfl⟩ q' hq' hlt
    exact norm_convDen_mul_lt_norm ξ n hq' hlt
  by_contra hne
  push Not at hne
  -- Every convergent denominator is below `q`: a `q` with `qₙ < q < qₙ₊₁` would beat `qₙ`.
  have hlt : ∀ n, ξ.convDen n < q := by
    intro n
    induction n with
    | zero =>
      have := hne 0
      rw [convDen_zero] at this ⊢
      omega
    | succ n ih =>
      refine lt_of_le_of_ne (not_lt.1 fun h ↦ ?_) (hne _)
      have hn := abs_den_convergent_mul_sub_num_convergent_le_norm ξ n hq.ne'
        (by rwa [← convDen_def])
      rw [← convDen_def, ← convNum_def, ← convErr_def] at hn
      exact (hbest _ (convDen_pos ξ n) ih).not_ge ((norm_convDen_mul_le_abs_convErr ξ n).trans hn)
  by_cases ht : ∃ N, (of ξ).TerminatedAt N
  · -- After termination, `q_N ξ` is an integer, which no `q` beats.
    obtain ⟨N, hN⟩ := ht
    have h0 := norm_convDen_mul_le_abs_convErr ξ N
    rw [convErr_eq_zero_of_terminatedAt hN, abs_zero] at h0
    exact (norm_nonneg _).not_gt ((hbest _ (convDen_pos ξ N) (hlt N)).trans_le h0)
  · -- Otherwise the denominators grow without bound.
    push Not at ht
    have hmono : StrictMono fun n ↦ ξ.convDen (n + 1) :=
      strictMono_nat_of_lt_succ fun n ↦ convDen_succ_lt_convDen_add_two (ht _)
    exact (hmono.id_le q).not_gt (hlt (q + 1))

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

/-- **Best approximation with an explicit constant.** If `qₙ ≤ q < qₙ₊₁`, then
`q |q ξ - round (q ξ)| > 1 / (aₙ₊₁ + 2)`, where `aₙ₊₁ = ξ.partQuot n`. It combines the best
approximation property with the lower bound `|qₙ ξ - pₙ| > 1 / (qₙ + qₙ₊₁)` and the recurrence
bound `qₙ₊₁ ≤ (aₙ₊₁ + 1) qₙ`. Once the expansion has terminated at `n`, `qₙ₊₁ = qₙ` and there is
no such `q`. -/
theorem one_div_partQuot_add_two_lt_mul_abs_mul_sub_round {ξ : ℝ} {n q : ℕ}
    (hqn : ξ.convDen n ≤ q) (hq : q < ξ.convDen (n + 1)) :
    1 / (ξ.partQuot n + 2 : ℝ) < q * |q * ξ - round (q * ξ)| := by
  have h := not_terminatedAt_of_convDen_lt (hqn.trans_lt hq)
  have hQ := cast_convDen_pos ξ n
  have hqn' : (ξ.convDen n : ℝ) ≤ q := mod_cast hqn
  -- `qₙ ξ` is at least as close to an integer as `q ξ`.
  have hbest : |ξ.convErr n| ≤ |q * ξ - round (q * ξ)| := by
    have := abs_den_convergent_mul_sub_num_convergent_le ξ n (q := q)
      (mod_cast ((convDen_pos ξ n).trans_le hqn).ne')
      (by simpa only [Int.natAbs_natCast, ← convDen_def] using hq)
      (round ((q : ℝ) * ξ))
    simpa only [convErr_def, convDen_def, convNum_def, Int.cast_natCast] using this
  -- `1 = |εₙ| qₙ₊₁ + |εₙ₊₁| qₙ < |εₙ| (qₙ + qₙ₊₁)`.
  have hlow : 1 < |ξ.convErr n| * (ξ.convDen n + ξ.convDen (n + 1)) := by
    have key := abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen h
    have := mul_lt_mul_of_pos_right (abs_convErr_succ_lt h) hQ
    linarith
  -- `qₙ₊₁ ≤ (aₙ₊₁ + 1) qₙ`.
  have hrec : (ξ.convDen (n + 1) : ℝ) ≤ (ξ.partQuot n + 1) * ξ.convDen n := by
    have := of_den_le_partDen_add_one_mul_den
      (partDens_get?_eq_some_partQuot_of_not_terminatedAt h)
    rwa [← den_convergent, ← den_convergent, ← convDen_def, ← convDen_def] at this
  rw [div_lt_iff₀ (by positivity)]
  calc 1 < |ξ.convErr n| * (ξ.convDen n + ξ.convDen (n + 1)) := hlow
    _ ≤ |ξ.convErr n| * ((ξ.partQuot n + 2) * ξ.convDen n) := by gcongr; linarith
    _ ≤ |q * ξ - round (q * ξ)| * ((ξ.partQuot n + 2) * q) := by gcongr
    _ = q * |q * ξ - round (q * ξ)| * (ξ.partQuot n + 2) := by ring

end Real
