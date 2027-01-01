/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.ENNReal.Inv

/-!
# Hölder exponent triples in `ℝ≥0∞`

Elementary facts about Hölder exponents: the missing exponent `r` of a triple with
`1/p + 1/r = 1/q` exists once `q ≤ p`; the Hölder condition `1/p + 1/q ≤ 1` bounds both
exponents below by `1` and the conjugate exponent of `p` above by `q`, and the strict condition
`1/p + 1/q < 1` gives `1 < q`; the conjugate exponent is antitone, finite for `p > 1` and
greater than `1` for finite `p`; and the exponent conjugate to `p > 2` is less than `2`, as for the
supercritical exponents of planar Sobolev and Cauchy-transform estimates, while the exponent
conjugate to `p ≥ 2` is at most `2`, the exponent conjugate to `p < 2` is greater than `2` and the
exponent conjugate to `p ≤ 2` is at least `2`. An exponent `p > 2` satisfies `1/p + 1/p < 1`, and
`1/p + 1/q < 1` with `q ≤ p` forces `p > 2`. In `ℝ≥0`, the only exponent conjugate to `2` is `2`.
For `k ≠ 0` and `i ≤ k`, the exponents `(i p⁻¹ / k)⁻¹` and `((k - i) p⁻¹ / k)⁻¹` of the intermediate
derivatives in a Leibniz expansion of order `k` form a Hölder triple with `p`, and more generally,
for `a ≤ i` and any `k`, the exponents `(a p⁻¹ / k)⁻¹` and `((i - a) p⁻¹ / k)⁻¹` form one with
`(i p⁻¹ / k)⁻¹`. For finite `p > 2`, the exponents `p` and `2p / (p - 2)` form a Hölder triple with
`2`, and for finite `q ≠ 0` and `θ ≥ 0` with `2 / q + θ = 1` so do `q` and `2 / θ`.

## Main declarations

* `ENNReal.HolderTriple.of_le`: for `q ≤ p`, the triple `(p, (q⁻¹ - p⁻¹)⁻¹, q)`.
* `ENNReal.HolderTriple.exists_le_of_inv_add_inv_le`: for `1/p + 1/q ≤ 1/r`, a triple
  `(p, q', r)` with `q' ≤ q`.
* `ENNReal.HolderTriple.div_two`: the triple `(p, p, p / 2)`.
* `ENNReal.HolderTriple.instFourFourTwo`: the triple `(4, 4, 2)`, as an instance.
* `ENNReal.HolderTriple.instSixSixThree`: the triple `(6, 6, 3)`, as an instance.
* `ENNReal.HolderTriple.instTwelveTwelveSix`: the triple `(12, 12, 6)`, with exponents coerced
  from `ℝ≥0`, as an instance.
* `ENNReal.HolderTriple.instFourTwoInvFourAddInvTwo`: the triple `(4, 2, s)` for
  `1/s = 1/4 + 1/2`, as an instance.
* `ENNReal.HolderTriple.instTwoAddFourDivNatCast`: the triple `(2 + 4 / d, 2 + 4 / d, 1 + 2 / d)`,
  as an instance.
* `ENNReal.HolderTriple.two_mul_div_sub_two`: for finite `p > 2`, the triple `(p, 2p / (p - 2), 2)`;
  `NNReal.coe_two_mul_div_sub_two` and `NNReal.inv_coe_two_mul_div_sub_two` give the real value
  of `2p / (p - 2)` and of its reciprocal `1 / 2 - 1 / p`.
* `ENNReal.HolderTriple.of_two_div_add_eq_one`: for finite `q ≠ 0`, `0 ≤ θ` and `2 / q + θ = 1`, the
  triple `(q, 2 / θ, 2)`.
* `ENNReal.HolderTriple.two_div_one_add_of_two_div_add_eq_one`: under the same hypotheses, the
  triple `(2 / (1 + θ), q, 1)`.
* `ENNReal.HolderTriple.ne_top_of_self`: in a triple `(p, p, r)` with `r < ∞`, also `p < ∞`.
* `ENNReal.HolderTriple.one_le_mul_two`: in a triple `(p, q, r)` with `1 ≤ p, q`, also `1 ≤ 2 r`.
  For a triple `(p, q, s / 2)` with `s` real this is `1 ≤ s`
  (`ENNReal.HolderTriple.one_le_of_ofReal_div_two`), and for `s > 0` the relation between the
  exponents reads `s / p + s / q = 2` in `ℝ`
  (`ENNReal.HolderTriple.mul_toReal_inv_add_mul_toReal_inv_eq_two`).
* `ENNReal.HolderTriple.natCast_mul_inv_div`: for `k ≠ 0` and `i ≤ k`, the triple
  `((i p⁻¹ / k)⁻¹, ((k - i) p⁻¹ / k)⁻¹, p)`.
* `ENNReal.HolderTriple.natCast_mul_inv_div_of_le`: for `a ≤ i`, the triple
  `((a p⁻¹ / k)⁻¹, ((i - a) p⁻¹ / k)⁻¹, (i p⁻¹ / k)⁻¹)`.
* `ENNReal.HolderTriple.natCast_div`: for `d ≠ 0`, the triple `(d / a, d / b, d / (a + b))`.
* `ENNReal.natCast_mul_inv_inv_div`, `ENNReal.inv_natCast_mul_inv_div_eq_coe`: the exponent
  `q = (i p⁻¹ / k)⁻¹` satisfies `k q⁻¹ = i p⁻¹` for `k ≠ 0`, and equals the finite exponent
  `k p / i` for finite `p` and `i ≠ 0`.
* `ENNReal.eq_inv_natCast_mul_inv_div`, `ENNReal.inv_natCast_mul_inv_div_self`: conversely, for
  `k ≠ 0` an exponent `q` with `k q⁻¹ = i p⁻¹` is `(i p⁻¹ / k)⁻¹`; in particular
  `(k p⁻¹ / k)⁻¹ = p`.
* `ENNReal.one_le_inv_natCast_mul_inv_div`: the exponent `(i p⁻¹ / k)⁻¹` is at least `1` for
  `i ≤ k` and `1 ≤ p`.
* `ENNReal.one_le_left_of_inv_add_inv_le_one`, `ENNReal.one_le_right_of_inv_add_inv_le_one`:
  `1/p + 1/q ≤ 1` forces `1 ≤ p` and `1 ≤ q`.
* `ENNReal.one_lt_right_of_inv_add_inv_lt_one`: `1/p + 1/q < 1` forces `1 < q`.
* `ENNReal.lt_of_inv_add_inv_eq_inv`: `1/q + 1/a = 1/p` with `p ≠ 0` and `a < ∞` forces `p < q`.
* `ENNReal.toReal_inv_add_inv_eq_inv`: the relation `1/q + 1/a = 1/p` with `p ≠ 0`, read in `ℝ`,
  with converse `ENNReal.inv_add_inv_eq_inv_of_toReal_inv_add_inv_eq_inv` for nonzero exponents.
  For `p ≠ 0` the relation forces `a ≠ 0` (`ENNReal.ne_zero_of_inv_add_inv_eq_inv`), and for
  `a ≠ ∞` it forces `p ≠ ∞` (`ENNReal.ne_top_of_inv_add_inv_eq_inv`). For `a = n` a natural number
  this is the relation between `p` and its Sobolev conjugate `q` in dimension `n`.
* `ENNReal.two_lt_left_of_inv_add_inv_lt_one_of_le`: `1/p + 1/q < 1` and `q ≤ p` force `2 < p`.
* `ENNReal.conjExponent_le_of_inv_add_inv_le_one`: `1/p + 1/q ≤ 1` forces `p' ≤ q` for the
  conjugate exponent `p'` of `p`.
* `ENNReal.inv_add_inv_div_two_le_one`: an exponent `p ≥ 3` satisfies `1/p + 1/(p/2) ≤ 1`.
* `ENNReal.inv_add_inv_lt_one_of_two_lt`: an exponent `p > 2` satisfies `1/p + 1/p < 1`.
* `ENNReal.one_lt_conjExponent`, `ENNReal.conjExponent_ne_top`, `ENNReal.inv_toReal_conjExponent`,
  `ENNReal.conjExponent_le_conjExponent`: the conjugate exponent `p'` of a finite `p` exceeds `1`;
  for `p > 1` it is finite, for `p ≥ 1` it satisfies `1/p' = 1 - 1/p`, and `p ≤ q` gives `q' ≤ p'`.
* `ENNReal.holderTriple_conjExponent`: a Hölder triple `1/p = 1/r + 1/q` with `p ≥ 1` dualizes
  to the triple `1/q' = 1/r + 1/p'` of conjugate exponents.
* `ENNReal.two_le_conjExponent`: the conjugate exponent of `p ≤ 2` is at least `2`.
* `ENNReal.exists_le_and_inv_add_inv_lt_one`: for `q > 1` in `ℝ≥0` there is `p ≥ q` in `ℝ≥0`
  with `1/p + 1/q < 1`.
* `ENNReal.exists_holderTriple_natCast`: for `1 < p` and `d : ℕ`, a Hölder triple `(N, p, s)` with
  `d + 1 < N` and a finite exponent `1 < s ≤ p`.
* `ENNReal.holderConjugate_inv_four_add_inv_two`, `ENNReal.fact_one_le_inv_four_add_inv_two`: the
  exponent `s` with `1/s = 1/4 + 1/2` is conjugate to `4` and at least `1`, as instances.
* `ENNReal.HolderConjugate.lt_two`: the conjugate of an exponent `p > 2` is less than `2`.
* `ENNReal.HolderConjugate.le_two`: the conjugate of an exponent `p ≥ 2` is at most `2`.
* `ENNReal.HolderConjugate.two_lt`: the conjugate of an exponent `p < 2` is greater than `2`.
* `ENNReal.HolderConjugate.two_le`: the conjugate of an exponent `p ≤ 2` is at least `2`.
* `ENNReal.HolderConjugate.inv_ofReal_one_sub_toReal_inv`: for `1 ≤ p`, the exponent
  `(1 - 1/p)⁻¹`, with `1 - 1/p` computed in `ℝ`, is conjugate to `p`.
* `ENNReal.HolderConjugate.le_inv_one_sub_inv`,
  `ENNReal.HolderConjugate.inv_toReal_sub_inv_toReal_inv_one_sub_inv`: for `1 ≤ p ≤ q`, the
  conjugate `q'` of `q` is at most the conjugate `p' = (1 - 1/p)⁻¹` of `p`, and
  `1/q' - 1/p' = 1/p - 1/q`.
* `NNReal.HolderConjugate.eq_two`: an exponent in `ℝ≥0` conjugate to `2` is `2`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- The exponent `q = (i p⁻¹ / k)⁻¹`, `k ≠ 0`, satisfies `k q⁻¹ = i p⁻¹`. -/
theorem natCast_mul_inv_inv_div {p : ℝ≥0∞} {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    (k : ℝ≥0∞) * (((i : ℝ≥0∞) * p⁻¹ / k)⁻¹)⁻¹ = i * p⁻¹ := by
  rw [inv_inv, ENNReal.mul_div_cancel (by exact_mod_cast hk) (by simp)]

/-- For `k ≠ 0`, an exponent `q` with `k q⁻¹ = i p⁻¹` is the exponent `(i p⁻¹ / k)⁻¹`. -/
theorem eq_inv_natCast_mul_inv_div {p q : ℝ≥0∞} {k : ℕ} (hk : k ≠ 0) {i : ℕ}
    (hq : (k : ℝ≥0∞) * q⁻¹ = i * p⁻¹) : q = ((i : ℝ≥0∞) * p⁻¹ / k)⁻¹ := by
  rw [← inv_inv q, (ENNReal.eq_div_iff (by exact_mod_cast hk) (ENNReal.natCast_ne_top k)).2 hq]

/-- For `k ≠ 0`, the exponent `(k p⁻¹ / k)⁻¹` is `p`. -/
theorem inv_natCast_mul_inv_div_self (p : ℝ≥0∞) {k : ℕ} (hk : k ≠ 0) :
    ((k : ℝ≥0∞) * p⁻¹ / k)⁻¹ = p :=
  (eq_inv_natCast_mul_inv_div hk rfl).symm

/-- For finite `p` and `j ≠ 0`, the exponent `(j p⁻¹ / i)⁻¹` is the finite exponent `i p / j`. This
includes `p = 0` and `i = 0`, where both sides are `0`. -/
theorem inv_natCast_mul_inv_div_eq_coe {p : ℝ≥0} {j : ℕ} (hj : j ≠ 0) {i : ℕ} :
    ((j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ / i)⁻¹ = ((i * p / j : ℝ≥0) : ℝ≥0∞) := by
  have hj' : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast hj
  rcases eq_or_ne p 0 with rfl | hp
  · simp [ENNReal.mul_top hj', ENNReal.top_div]
  rcases eq_or_ne i 0 with rfl | hi
  · have : (j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ≠ 0 := by simp [hj']
    simp [ENNReal.div_zero this]
  have hij : (j * p⁻¹ / i : ℝ≥0) ≠ 0 := by positivity
  have h : (j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ / i = ((j * p⁻¹ / i : ℝ≥0) : ℝ≥0∞) := by
    simp [ENNReal.coe_div, ENNReal.coe_inv, hp, hi]
  rw [h, ← ENNReal.coe_inv hij]
  congr 1
  field_simp

/-- The exponent `(i p⁻¹ / k)⁻¹` is at least `1` for `i ≤ k` and `1 ≤ p`. -/
theorem one_le_inv_natCast_mul_inv_div {p : ℝ≥0∞} (hp : 1 ≤ p) {k i : ℕ} (hik : i ≤ k) :
    1 ≤ ((i : ℝ≥0∞) * p⁻¹ / k)⁻¹ := by
  rw [ENNReal.one_le_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul, ← mul_one (k : ℝ≥0∞)]
  exact mul_le_mul' (by exact_mod_cast hik) (ENNReal.inv_le_one.2 hp)

end ENNReal

namespace NNReal

/-- For `p > 2`, the exponent `2p / (p - 2)` computed in `ℝ≥0` agrees with its real value. -/
theorem coe_two_mul_div_sub_two {p : ℝ≥0} (hp : 2 < p) :
    ((2 * p / (p - 2) : ℝ≥0) : ℝ) = 2 * p / (p - 2) := by
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hp.le]
  norm_num

/-- For `p > 2`, the reciprocal of the exponent `2p / (p - 2)` is `1 / 2 - 1 / p`. -/
theorem inv_coe_two_mul_div_sub_two {p : ℝ≥0} (hp : 2 < p) :
    ((2 * p / (p - 2) : ℝ≥0) : ℝ)⁻¹ = 2⁻¹ - (p : ℝ)⁻¹ := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  rw [coe_two_mul_div_sub_two hp]
  field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]

end NNReal

namespace ENNReal.HolderTriple

/-- For `q ≤ p`, the exponent `r = (q⁻¹ - p⁻¹)⁻¹` satisfies `1/p + 1/r = 1/q`. -/
theorem of_le {p q : ℝ≥0∞} (hqp : q ≤ p) : HolderTriple p (q⁻¹ - p⁻¹)⁻¹ q :=
  ⟨by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_inv.2 hqp)]⟩

/-- If `1/p + 1/q ≤ 1/r`, there is an exponent `q' ≤ q` with `1/p + 1/q' = 1/r`. -/
theorem exists_le_of_inv_add_inv_le {p q r : ℝ≥0∞} (hpqr : p⁻¹ + q⁻¹ ≤ r⁻¹) :
    ∃ q', HolderTriple p q' r ∧ q' ≤ q := by
  rcases eq_or_ne p 0 with rfl | hp
  · obtain rfl : r = 0 := ENNReal.inv_eq_top.1 (top_le_iff.1 (by simpa using hpqr))
    exact ⟨0, inferInstance, zero_le⟩
  refine ⟨(r⁻¹ - p⁻¹)⁻¹, of_le (ENNReal.inv_le_inv.1 (le_self_add.trans hpqr)),
    ENNReal.inv_le_inv.1 ?_⟩
  rw [inv_inv]
  exact ENNReal.le_sub_of_add_le_left (ENNReal.inv_ne_top.2 hp) hpqr

/-- The product of two `Lᵖ` functions lies in `L^{p/2}`: `1/p + 1/p = 1/(p/2)`. -/
theorem div_two (p : ℝ≥0∞) : HolderTriple p p (p / 2) :=
  ⟨by rw [ENNReal.inv_div (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_two]⟩

/-- The product of two `L⁴` functions lies in `L²`: `1/4 + 1/4 = 1/2`. -/
instance instFourFourTwo : HolderTriple 4 4 2 :=
  ⟨by rw [inv_four_add_inv_four]⟩

/-- The product of two `L⁶` functions lies in `L³`: `1/6 + 1/6 = 1/3`. -/
instance instSixSixThree : HolderTriple 6 6 3 :=
  ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩

/-- The product of two `L^{12}` functions lies in `L^6`: `1/12 + 1/12 = 1/6`. The exponents are
coerced from `ℝ≥0`, the form of the `MemLp` exponents of the `3 → 12 → 6` Sobolev bootstrap in
dimension four. -/
instance instTwelveTwelveSix :
    HolderTriple ((12 : ℝ≥0) : ℝ≥0∞) ((12 : ℝ≥0) : ℝ≥0∞) ((6 : ℝ≥0) : ℝ≥0∞) :=
  ⟨by exact_mod_cast (by norm_num : ((12 : ℝ≥0)⁻¹ + 12⁻¹ : ℝ≥0) = 6⁻¹)⟩

/-- The product of an `L⁴` function and an `L²` function lies in `L^s` for `1/s = 1/4 + 1/2`. -/
instance instFourTwoInvFourAddInvTwo : HolderTriple 4 2 (4⁻¹ + 2⁻¹)⁻¹ := .of 4 2

/-- The product of two `L^{2 + 4 / d}` functions lies in `L^{1 + 2 / d}`, since
`2 + 4 / d = 2 (1 + 2 / d)`. -/
instance instTwoAddFourDivNatCast (n : ℕ) :
    HolderTriple (2 + 4 / (n : ℝ≥0∞)) (2 + 4 / (n : ℝ≥0∞)) (1 + 2 / (n : ℝ≥0∞)) := by
  have h : 2 + 4 / (n : ℝ≥0∞) = 2 * (1 + 2 / n) := by
    rw [mul_add, mul_one, ← mul_div_assoc]
    norm_num
  refine ⟨?_⟩
  rw [h, ENNReal.mul_inv (.inl two_ne_zero) (.inl ofNat_ne_top), ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

/-- If `1/p + 1/p = 1/r` and `r` is finite, then `p` is finite. For a triple `(p, q, r)` with
`q ≠ p` this fails: `(∞, r, r)` is a Hölder triple. -/
theorem ne_top_of_self {p r : ℝ≥0∞} [HolderTriple p p r] (hr : r ≠ ∞) : p ≠ ∞ := by
  rintro rfl
  exact hr (HolderTriple.unique ∞ ∞ r ∞)

/-- For `k ≠ 0` and `i ≤ k`, the exponents `(i p⁻¹ / k)⁻¹` and `((k - i) p⁻¹ / k)⁻¹` form a Hölder
triple with `p`: their reciprocals add up to `p⁻¹`. -/
theorem natCast_mul_inv_div {p : ℝ≥0∞} {k : ℕ} (hk : k ≠ 0) {i : ℕ} (hi : i ≤ k) :
    HolderTriple ((i : ℝ≥0∞) * p⁻¹ / k)⁻¹ (((k - i : ℕ) : ℝ≥0∞) * p⁻¹ / k)⁻¹ p := by
  constructor
  rw [inv_inv, inv_inv, ENNReal.div_add_div_same, ← add_mul, ← Nat.cast_add,
    Nat.add_sub_cancel' hi, mul_comm, ENNReal.mul_div_cancel_right (by exact_mod_cast hk)
    (by simp)]

/-- For `a ≤ i` and any `k`, the exponents `(a p⁻¹ / k)⁻¹` and `((i - a) p⁻¹ / k)⁻¹` form a Hölder
triple with `(i p⁻¹ / k)⁻¹`: their reciprocals add up to `i p⁻¹ / k`. -/
theorem natCast_mul_inv_div_of_le {p : ℝ≥0∞} {k a i : ℕ} (hai : a ≤ i) :
    HolderTriple ((a : ℝ≥0∞) * p⁻¹ / k)⁻¹ (((i - a : ℕ) : ℝ≥0∞) * p⁻¹ / k)⁻¹
      ((i : ℝ≥0∞) * p⁻¹ / k)⁻¹ := by
  constructor
  rw [inv_inv, inv_inv, inv_inv, ENNReal.div_add_div_same, ← add_mul, ← Nat.cast_add,
    Nat.add_sub_cancel' hai]

/-- For natural numbers `a`, `b` and `d ≠ 0`, the exponents `d / a`, `d / b` and `d / (a + b)` form
a Hölder triple. For `a = 0` or `b = 0` the corresponding exponent is `∞`. -/
theorem natCast_div {d : ℕ} (hd : d ≠ 0) (a b : ℕ) :
    HolderTriple ((d : ℝ≥0∞) / a) (d / b) (d / (a + b : ℕ)) := by
  have h (c : ℕ) : ((c : ℝ≥0∞) / d)⁻¹ = d / c :=
    ENNReal.inv_div (.inl (by simp)) (.inl (by exact_mod_cast hd))
  simpa only [inv_one, mul_one, h, Nat.add_sub_cancel_left] using
    natCast_mul_inv_div_of_le (p := 1) (k := d) (Nat.le_add_right a b)

/-- For finite `p > 2`, the exponents `p` and `2p / (p - 2)` form a Hölder triple with `2`: their
reciprocals add up to `1 / 2`. -/
theorem two_mul_div_sub_two {p : ℝ≥0} (hp : 2 < p) :
    HolderTriple p (2 * p / (p - 2) : ℝ≥0) 2 := by
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  rw [← ENNReal.coe_ofNat, holderTriple_coe_iff two_ne_zero, ← NNReal.holderTriple_coe_iff,
    NNReal.coe_two_mul_div_sub_two hp, NNReal.coe_ofNat, Real.holderTriple_iff]
  refine ⟨?_, by linarith, div_pos (by linarith) (by linarith)⟩
  field_simp
  ring

/-- For finite `q ≠ 0` and `0 ≤ θ` with `2 / q + θ = 1`, the exponents `q` and `2 / θ` form a Hölder
triple with `2`: their reciprocals add up to `1 / q + θ / 2 = 1 / 2`. For `θ = 0` the second
exponent is `2 / 0 = ∞`. -/
theorem of_two_div_add_eq_one {q : ℝ≥0} {θ : ℝ} (hq : q ≠ 0) (hθ : 0 ≤ θ)
    (h : 2 / (q : ℝ) + θ = 1) : HolderTriple q (2 / ENNReal.ofReal θ) 2 := by
  have h' : (q : ℝ)⁻¹ + θ / 2 = 2⁻¹ := by linear_combination h / 2
  constructor
  rw [ENNReal.inv_div (.inr ofNat_ne_top) (.inr two_ne_zero),
    ← ENNReal.toReal_eq_toReal_iff' (by simp [hq]) (by simp)]
  simpa [ENNReal.toReal_add, hq, hθ] using h'

/-- For finite `q ≠ 0` and `0 ≤ θ` with `2 / q + θ = 1`, the exponents `2 / (1 + θ)` and `q` are
Hölder conjugate: their reciprocals add up to `(1 + θ) / 2 + 1 / q = 1`. -/
theorem two_div_one_add_of_two_div_add_eq_one {q : ℝ≥0} {θ : ℝ} (hq : q ≠ 0) (hθ : 0 ≤ θ)
    (h : 2 / (q : ℝ) + θ = 1) : HolderTriple (2 / ENNReal.ofReal (1 + θ)) q 1 := by
  have h' : (1 + θ) / 2 + (q : ℝ)⁻¹ = 1 := by linear_combination h / 2
  constructor
  rw [ENNReal.inv_div (.inr ofNat_ne_top) (.inr two_ne_zero), inv_one,
    ← ENNReal.toReal_eq_toReal_iff' (by simp [hq]) one_ne_top]
  simpa [ENNReal.toReal_add, hq, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + θ)] using h'

end ENNReal.HolderTriple

namespace ENNReal

variable {p q : ℝ≥0∞}

/-- The Hölder condition `1/p + 1/q ≤ 1` forces `1 ≤ p`. -/
theorem one_le_left_of_inv_add_inv_le_one (hpq : p⁻¹ + q⁻¹ ≤ 1) : 1 ≤ p :=
  ENNReal.inv_le_one.1 (le_self_add.trans hpq)

/-- The Hölder condition `1/p + 1/q ≤ 1` forces `1 ≤ q`. -/
theorem one_le_right_of_inv_add_inv_le_one (hpq : p⁻¹ + q⁻¹ ≤ 1) : 1 ≤ q :=
  ENNReal.inv_le_one.1 (le_add_self.trans hpq)

/-- The strict Hölder condition `1/p + 1/q < 1` forces `1 < q`. -/
theorem one_lt_right_of_inv_add_inv_lt_one (hpq : p⁻¹ + q⁻¹ < 1) : 1 < q :=
  ENNReal.inv_lt_one.1 (le_add_self.trans_lt hpq)

/-- An exponent `q` with `1/q + 1/a = 1/p`, where `p ≠ 0` and `a < ∞`, is greater than `p`. For
`a = n` a natural number, `q` is the Sobolev conjugate of `p` in dimension `n`; with `q` and `a`
exchanged, a finite Sobolev conjugate of `p` exists only for `p < n`. -/
theorem lt_of_inv_add_inv_eq_inv {a : ℝ≥0∞} (hp : p ≠ 0) (ha : a ≠ ∞)
    (hexp : q⁻¹ + a⁻¹ = p⁻¹) : p < q := by
  rw [← ENNReal.inv_lt_inv, ← hexp]
  exact ENNReal.lt_add_right (ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 hp) (hexp ▸ le_self_add))
    (ENNReal.inv_ne_zero.2 ha)

/-- The relation `1/q + 1/a = 1/p` with `p ≠ 0`, read in `ℝ`. No finiteness hypothesis is needed,
since `ENNReal.toReal ∞ = 0`. For `a = n` a natural number this is the relation between `p` and its
Sobolev conjugate `q` in dimension `n`. -/
theorem toReal_inv_add_inv_eq_inv {a : ℝ≥0∞} (hp : p ≠ 0) (hexp : q⁻¹ + a⁻¹ = p⁻¹) :
    q.toReal⁻¹ + a.toReal⁻¹ = p.toReal⁻¹ := by
  have hpinv : p⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hp
  have := congrArg ENNReal.toReal hexp
  rwa [ENNReal.toReal_add (ne_top_of_le_ne_top hpinv (hexp ▸ le_self_add))
    (ne_top_of_le_ne_top hpinv (hexp ▸ le_add_self)), ENNReal.toReal_inv, ENNReal.toReal_inv,
    ENNReal.toReal_inv] at this

/-- The relation `1/q + 1/a = 1/p` in `ℝ≥0∞` for nonzero exponents from its reading in `ℝ`, the
converse of `ENNReal.toReal_inv_add_inv_eq_inv`. Infinite exponents are allowed. -/
theorem inv_add_inv_eq_inv_of_toReal_inv_add_inv_eq_inv {a : ℝ≥0∞} (hq : q ≠ 0) (ha : a ≠ 0)
    (hp : p ≠ 0) (h : q.toReal⁻¹ + a.toReal⁻¹ = p.toReal⁻¹) : q⁻¹ + a⁻¹ = p⁻¹ := by
  have hq' : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hq
  have ha' : a⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 ha
  rwa [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hq', ha'⟩)
    (ENNReal.inv_ne_top.2 hp), ENNReal.toReal_add hq' ha', ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_inv]

/-- The relation `1/q + 1/a = 1/p` with `p ≠ 0` holds only for `a ≠ 0`. In particular a Sobolev
conjugate exists only in positive dimension. -/
theorem ne_zero_of_inv_add_inv_eq_inv {a : ℝ≥0∞} (hp : p ≠ 0) (hexp : q⁻¹ + a⁻¹ = p⁻¹) : a ≠ 0 :=
  ENNReal.inv_ne_top.1 <| ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 hp) (hexp ▸ le_add_self)

/-- The relation `1/q + 1/a = 1/p` with `a ≠ ∞` holds only for finite `p`. In particular an exponent
with a Sobolev conjugate is finite. -/
theorem ne_top_of_inv_add_inv_eq_inv {a : ℝ≥0∞} (ha : a ≠ ∞) (hexp : q⁻¹ + a⁻¹ = p⁻¹) :
    p ≠ ∞ := by
  rintro rfl
  rw [ENNReal.inv_top, add_eq_zero] at hexp
  exact ha (ENNReal.inv_eq_zero.1 hexp.2)

/-- Under the Hölder condition `1/p + 1/q ≤ 1`, the conjugate exponent of `p` is at most `q`. -/
theorem conjExponent_le_of_inv_add_inv_le_one (hpq : p⁻¹ + q⁻¹ ≤ 1) : p.conjExponent ≤ q := by
  have hp1 := one_le_left_of_inv_add_inv_le_one hpq
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have h1 : p⁻¹ + p.conjExponent⁻¹ = 1 := by
    rw [HolderTriple.inv_add_inv_eq_inv p p.conjExponent 1, inv_one]
  exact ENNReal.inv_le_inv.1 (ENNReal.le_of_add_le_add_left
    (ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hp1).ne') (h1 ▸ hpq))

/-- For `p ≥ 3`, the exponents `p` and `p / 2` satisfy the Hölder condition
`1/p + 1/(p/2) ≤ 1`. -/
theorem inv_add_inv_div_two_le_one (hp : 3 ≤ p) : p⁻¹ + (p / 2)⁻¹ ≤ 1 := by
  rw [ENNReal.inv_div (.inl ENNReal.ofNat_ne_top) (.inl two_ne_zero), ← one_div,
    ENNReal.div_add_div_same]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact le_of_eq_of_le (by norm_num) hp

/-- The exponent conjugate to a finite exponent is greater than `1`. -/
theorem one_lt_conjExponent (hp : p ≠ ⊤) : 1 < p.conjExponent :=
  ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top hp))

/-- For `p > 1`, the extended conjugate exponent agrees with the real formula `p / (p - 1)`. -/
theorem conjExponent_ofReal {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal (p / (p - 1)) := by
  have := ((Real.holderConjugate_iff_eq_conjExponent hp).2 rfl).ennrealOfReal
  exact HolderConjugate.conjExponent_eq

/-- The exponent conjugate to an exponent greater than `1` is finite. -/
theorem conjExponent_ne_top (hp : 1 < p) : p.conjExponent ≠ ⊤ := by
  rw [ENNReal.conjExponent, Ne, ENNReal.add_eq_top, not_or, ENNReal.inv_eq_top,
    tsub_eq_zero_iff_le]
  exact ⟨ENNReal.one_ne_top, not_le.2 hp⟩

/-- For an exponent `p ≥ 1`, the reciprocal of its conjugate exponent is `1 - 1/p`, including for
`p = ∞`, where both sides are `1`, and for `p = 1`, where both sides are `0`. -/
theorem inv_toReal_conjExponent (hp1 : 1 ≤ p) :
    p.conjExponent.toReal⁻¹ = 1 - p.toReal⁻¹ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · simp [ENNReal.conjExponent]
  rcases hp1.eq_or_lt with rfl | hp1
  · simp [ENNReal.conjExponent]
  have : p.HolderConjugate p.conjExponent := .conjExponent hp1.le
  have h := (HolderConjugate.toReal_of_ne_top hp (conjExponent_ne_top hp1)
    (p := p) (q := p.conjExponent)).inv_add_inv_eq_one
  linarith

/-- Taking the conjugate exponent reverses the order. -/
theorem conjExponent_le_conjExponent (hpq : p ≤ q) : q.conjExponent ≤ p.conjExponent := by
  rw [ENNReal.conjExponent, ENNReal.conjExponent]
  gcongr

/-- If `p ≥ 1`, and the exponents `q` and `r` satisfy `1/p = 1/r + 1/q` (hence `q ≥ 1`), then the
Hölder conjugate
exponents `p'` and `q'` satisfy `1/q' = 1/r + 1/p'` with the same `r`. Thus transpose duality
preserves the exponent of a diagonal map. The endpoint exponents `1` and `∞` are included. -/
theorem holderTriple_conjExponent {r : ℝ≥0∞} (hp : 1 ≤ p) [r.HolderTriple q p] :
    r.HolderTriple p.conjExponent q.conjExponent := by
  have hq : 1 ≤ q := hp.trans (HolderTriple.le q r p)
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ q) := ⟨hq⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp' : 1 ≤ p.conjExponent := HolderConjugate.one_le p.conjExponent p
  have hq' : 1 ≤ q.conjExponent := HolderConjugate.one_le q.conjExponent q
  have hexp : q⁻¹ + r⁻¹ = p⁻¹ := by
    rw [add_comm, ← HolderTriple.inv_eq r q p]
  have hr0 : r ≠ 0 := ne_zero_of_inv_add_inv_eq_inv hp0 hexp
  refine ⟨inv_add_inv_eq_inv_of_toReal_inv_add_inv_eq_inv hr0
    (zero_lt_one.trans_le hp').ne' (zero_lt_one.trans_le hq').ne' ?_⟩
  rw [inv_toReal_conjExponent hp, inv_toReal_conjExponent hq]
  linarith [toReal_inv_add_inv_eq_inv hp0 hexp]

/-- The exponent conjugate to `p ≤ 2` is at least `2`. -/
theorem two_le_conjExponent (hp : p ≤ 2) : 2 ≤ p.conjExponent := by
  have h := conjExponent_le_conjExponent hp
  rwa [HolderConjugate.conjExponent_eq (p := 2) (q := 2)] at h

/-- The strict Hölder condition `1/p + 1/q < 1` with `q ≤ p` forces `2 < p`. -/
theorem two_lt_left_of_inv_add_inv_lt_one_of_le (hpq : p⁻¹ + q⁻¹ < 1) (hqp : q ≤ p) : 2 < p := by
  by_contra! h
  refine hpq.not_ge ?_
  rw [← ENNReal.inv_two_add_inv_two]
  exact add_le_add (ENNReal.inv_le_inv.2 h) (ENNReal.inv_le_inv.2 (hqp.trans h))

/-- An exponent `p > 2` satisfies the strict Hölder condition `1/p + 1/p < 1` with itself. -/
theorem inv_add_inv_lt_one_of_two_lt (hp : 2 < p) : p⁻¹ + p⁻¹ < 1 := by
  rw [← ENNReal.inv_two_add_inv_two]
  exact ENNReal.add_lt_add (ENNReal.inv_lt_inv.2 hp) (ENNReal.inv_lt_inv.2 hp)

/-- For every exponent `q > 1` in `ℝ≥0` there is an exponent `p ≥ q` in `ℝ≥0` with
`1/p + 1/q < 1`. -/
theorem exists_le_and_inv_add_inv_lt_one {q : ℝ≥0} (hq : 1 < q) :
    ∃ p : ℝ≥0, q ≤ p ∧ (p : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1 := by
  have hqi : (q : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by exact_mod_cast hq)
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt (tsub_pos_of_lt hqi))
  have hpn : (n : ℝ≥0∞) ≤ (max q n : ℝ≥0) := by exact_mod_cast le_max_right q (n : ℝ≥0)
  refine ⟨max q n, le_max_left q (n : ℝ≥0), ?_⟩
  exact lt_tsub_iff_right.1 ((ENNReal.inv_le_inv.2 hpn).trans_lt hn)

/-- For `1 < p` and every `d : ℕ` there are `N ≠ 0` with `1/N < 1/(d + 1)` and a finite exponent
`1 < s ≤ p` with `1/s = 1/N + 1/p`, so that `(N, p, s)` is a Hölder triple; the last conjunct
records `1/s - 1/p = 1/N` in `ℝ`. This is the exponent lowering of a bootstrap that trades
integrability `p` for `s` through a factor in `L^N`, with `N` beyond a dimension `d + 1`. -/
theorem exists_holderTriple_natCast (hp : 1 < p) (d : ℕ) :
    ∃ N : ℕ, N ≠ 0 ∧ (N : ℝ)⁻¹ < ((d + 1 : ℕ) : ℝ)⁻¹ ∧ ∃ s : ℝ≥0∞, 1 < s ∧ s ≤ p ∧ s ≠ ⊤ ∧
      HolderTriple N p s ∧ s.toReal⁻¹ - p.toReal⁻¹ = (N : ℝ)⁻¹ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨N₀, hN₀⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt (ENNReal.inv_lt_one.2 hp)).ne'
  have hdN : d + 1 < max N₀ (d + 2) := (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hN0 : max N₀ (d + 2) ≠ 0 := (Nat.zero_lt_of_lt hdN).ne'
  have hNinv : ((max N₀ (d + 2) : ℕ) : ℝ≥0∞)⁻¹ < 1 - p⁻¹ :=
    (ENNReal.inv_le_inv.2 (by exact_mod_cast le_max_left _ _)).trans_lt hN₀
  have hNtop : ((max N₀ (d + 2) : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hN0)
  refine ⟨max N₀ (d + 2), hN0, inv_strictAnti₀ (by positivity) (by exact_mod_cast hdN),
    _, ENNReal.one_lt_inv.2 (lt_tsub_iff_right.1 hNinv), ENNReal.inv_le_iff_inv_le.2 le_add_self,
    ENNReal.inv_ne_top.2 ((ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).trans_le le_self_add).ne',
    ⟨by rw [inv_inv]⟩, ?_⟩
  rw [← ENNReal.toReal_inv, inv_inv, ENNReal.toReal_add hNtop (ENNReal.inv_ne_top.2 hp0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, add_sub_cancel_right]

/-- The exponent `s` with `1/s = 1/4 + 1/2` is conjugate to `4`. It is the exponent of a product of
an `L⁴` function and an `L²` function. -/
instance holderConjugate_inv_four_add_inv_two : HolderConjugate (4⁻¹ + 2⁻¹)⁻¹ 4 :=
  ⟨by rw [inv_inv, inv_one, add_right_comm, inv_four_add_inv_four, inv_two_add_inv_two]⟩

/-- The exponent `s` with `1/s = 1/4 + 1/2` is at least `1`, recorded as a `Fact` for use with `Lp`
spaces. -/
instance fact_one_le_inv_four_add_inv_two : Fact (1 ≤ (4⁻¹ + 2⁻¹ : ℝ≥0∞)⁻¹) :=
  ⟨HolderConjugate.one_le _ 4⟩

end ENNReal

namespace ENNReal.HolderTriple

variable {p q : ℝ≥0∞}

/-- If `1/p + 1/q = 1/r` with `1 ≤ p` and `1 ≤ q`, then `1 ≤ 2 r`. -/
theorem one_le_mul_two {r : ℝ≥0∞} [HolderTriple p q r] (hp : 1 ≤ p) (hq : 1 ≤ q) : 1 ≤ r * 2 := by
  have hr : r⁻¹ ≤ 2 := by
    rw [← HolderTriple.inv_add_inv_eq_inv p q r, ← one_add_one_eq_two]
    exact add_le_add (ENNReal.inv_le_one.2 hp) (ENNReal.inv_le_one.2 hq)
  calc (1 : ℝ≥0∞) = 2⁻¹ * 2 := (ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ r * 2 := by
      gcongr
      exact ENNReal.inv_le_iff_inv_le.1 hr

/-- If `1/p + 1/q = 2/s` for a real number `s`, with `1 ≤ p` and `1 ≤ q`, then `1 ≤ s`. -/
theorem one_le_of_ofReal_div_two {s : ℝ} [HolderTriple p q (ENNReal.ofReal (s / 2))] (hp : 1 ≤ p)
    (hq : 1 ≤ q) : 1 ≤ s := by
  have h := one_le_mul_two (r := ENNReal.ofReal (s / 2)) hp hq
  rwa [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul' zero_le_two, div_mul_cancel₀ _ two_ne_zero,
    ENNReal.one_le_ofReal] at h

/-- The relation `1/p + 1/q = 2/s` for a real number `s > 0`, read in `ℝ` as `s/p + s/q = 2`.
Infinite exponents are allowed, with `1/∞ = 0`. -/
theorem mul_toReal_inv_add_mul_toReal_inv_eq_two {s : ℝ}
    [HolderTriple p q (ENNReal.ofReal (s / 2))] (hs : 0 < s) :
    s * p.toReal⁻¹ + s * q.toReal⁻¹ = 2 := by
  rw [← mul_add, ENNReal.toReal_inv_add_inv_eq_inv (ENNReal.ofReal_pos.2 (half_pos hs)).ne'
    (HolderTriple.inv_add_inv_eq_inv p q _), ENNReal.toReal_ofReal (half_pos hs).le]
  field_simp

end ENNReal.HolderTriple

namespace ENNReal.HolderConjugate

/-- The exponent conjugate to `p > 2` is less than `2`. -/
theorem lt_two {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 2 < p) : q < 2 := by
  by_contra hq
  have h := ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.2 (ne_zero q p))
    (ENNReal.inv_lt_inv.2 hp) (ENNReal.inv_le_inv.2 (not_lt.1 hq))
  rw [inv_add_inv_eq_one p q, ENNReal.inv_two_add_inv_two] at h
  exact lt_irrefl _ h

/-- The exponent conjugate to `p ≥ 2` is at most `2`. -/
theorem le_two {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 2 ≤ p) : q ≤ 2 := by
  by_contra hq
  have h := ENNReal.add_lt_add_of_le_of_lt (ENNReal.inv_ne_top.2 (ne_zero p q))
    (ENNReal.inv_le_inv.2 hp) (ENNReal.inv_lt_inv.2 (not_le.1 hq))
  rw [inv_add_inv_eq_one p q, ENNReal.inv_two_add_inv_two] at h
  exact lt_irrefl _ h

/-- The exponent conjugate to `p < 2` is greater than `2`. -/
theorem two_lt {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : p < 2) : 2 < q := by
  by_contra hq
  have h := ENNReal.add_lt_add_of_lt_of_le (ENNReal.inv_ne_top.2 two_ne_zero)
    (ENNReal.inv_lt_inv.2 hp) (ENNReal.inv_le_inv.2 (not_lt.1 hq))
  rw [inv_add_inv_eq_one p q, ENNReal.inv_two_add_inv_two] at h
  exact lt_irrefl _ h

/-- The exponent conjugate to `p ≤ 2` is at least `2`. -/
theorem two_le {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≤ 2) : 2 ≤ q :=
  not_lt.1 fun hq => (two_lt (p := q) (q := p) hq).not_ge hp

/-- For `1 ≤ p`, the exponent `(1 - 1/p)⁻¹` is conjugate to `p`, where `1 - 1/p` is computed in `ℝ`
with `1/∞ = 0`. For `p = 1` it is `∞`, and for `p = ∞` it is `1`. -/
theorem inv_ofReal_one_sub_toReal_inv {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (ENNReal.ofReal (1 - p.toReal⁻¹))⁻¹.HolderConjugate p := by
  rw [ENNReal.ofReal_sub _ (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.ofReal_one,
    ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 (one_pos.trans_le hp).ne')]
  exact (ENNReal.HolderConjugate.inv_one_sub_inv' hp).symm

/-- For `p ≤ q`, the exponent `q'` conjugate to `q` is at most the exponent `(1 - 1/p)⁻¹`, which is
conjugate to `p` when `1 ≤ p`. -/
theorem le_inv_one_sub_inv {p q q' : ℝ≥0∞} [q'.HolderConjugate q] (hpq : p ≤ q) :
    q' ≤ (1 - p⁻¹)⁻¹ := by
  rw [← ENNReal.inv_le_inv, inv_inv, ← one_sub_inv q q']
  exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 hpq) 1

/-- For `1 ≤ p`, the exponent `q'` conjugate to `q` and the exponent `(1 - 1/p)⁻¹` conjugate to `p`
have the same reciprocal gap as `p` and `q`: `1/q' - (1 - 1/p) = 1/p - 1/q`. -/
theorem inv_toReal_sub_inv_toReal_inv_one_sub_inv {p q q' : ℝ≥0∞} [q'.HolderConjugate q]
    (hp : 1 ≤ p) : q'.toReal⁻¹ - ((1 - p⁻¹)⁻¹).toReal⁻¹ = (p⁻¹).toReal - (q⁻¹).toReal := by
  rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, inv_inv, ← one_sub_inv q q',
    ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 (one_le q q')) ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.2 hp) ENNReal.one_ne_top,
    _root_.sub_sub_sub_cancel_left]

end ENNReal.HolderConjugate

namespace NNReal.HolderConjugate

open scoped NNReal

/-- The only exponent in `ℝ≥0` conjugate to `2` is `2`. -/
theorem eq_two {p : ℝ≥0} (h : p.HolderConjugate 2) : p = 2 := by
  have : (2 : ℝ≥0∞).HolderConjugate p := by simpa using h.symm.coe_ennreal
  exact_mod_cast ENNReal.HolderConjugate.unique (p := 2) (q := p) 2

end NNReal.HolderConjugate
