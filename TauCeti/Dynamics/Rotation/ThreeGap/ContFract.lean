/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Rotation.ThreeGap.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.BestApproximation

/-!
# The three gap lengths through the continued fraction

Fix a real number `α`, with convergents `pⱼ / qⱼ = α.convergent j` in lowest terms and signed
errors `eⱼ = qⱼ α - pⱼ = α.convErr j`. The three-gap theorem
(`TauCeti.Rotation.gaps_toFinset_subset`) says that the gaps between the points
`Int.fract (n * α)`, `n < N`, are among the least positive point `etaPos α N`, the wrap-around
gap `etaNeg α N` and their sum. This file computes the two lengths from the continued fraction.

Let `qₖ₊₁ < N ≤ qₖ₊₂` and `m = (N - 1 - qₖ) / qₖ₊₁` (natural-number division), the largest `m`
with `qₖ + m qₖ₊₁ < N`. Then the two lengths are `|eₖ₊₁|` and `|eₖ| - m |eₖ₊₁|`, attained by the
points of index `qₖ₊₁` and `qₖ + m qₖ₊₁`. Which of the two is `etaPos α N` depends on the sign of
`eₖ₊₁`, which is that of `(-1) ^ (k + 1)` (`Real.convErr_pos_iff`): for odd `k` the error
`eₖ₊₁` is positive and `etaPos α N = |eₖ₊₁|`, for even `k` it is negative and
`etaNeg α N = |eₖ₊₁|`. So the gaps lie among `|eₖ₊₁|`, `|eₖ| - m |eₖ₊₁|` and the sum of the two.

For `1 ≤ N ≤ q₁` the points are `n {α}` in increasing order. There are `N - 1` gaps of length
`{α}` and one wrap-around gap of length `1 - (N - 1) {α}`. For `N ≥ 2` in this range the return
indices are `1` and `N - 1`. Both ranges allow rational `α`. After termination the denominators
are constant, so the strict lower bound in `qₖ₊₁ < N ≤ qₖ₊₂` excludes those indices.

For the later ranges we use the lattice argument of best approximation. Since
`pₖ qₖ₊₁ - pₖ₊₁ qₖ = ±1`, every pair of integers `(n, p)` is `a (qₖ, pₖ) + b (qₖ₊₁, pₖ₊₁)` for
integers `a` and `b`, and then `(-1) ^ (k + 1) (n α - p) = -a |eₖ| + b |eₖ₊₁|`. Together with
`|eₖ| = aₖ₊₂ |eₖ₊₁| + |eₖ₊₂|` and `qₖ₊₂ = aₖ₊₂ qₖ₊₁ + qₖ`, the constraint `0 ≤ n < N ≤ qₖ₊₂`
bounds `a` and `b` so that a signed error of the sign of `eₖ₊₁` is at least `|eₖ₊₁|`
(`Real.abs_convErr_succ_le_neg_one_pow_mul_sub`), and one of the opposite sign is at least
`|eₖ| - m |eₖ₊₁|` in absolute value.

Whenever the partial quotient `aₖ₊₁` exists, the first `qₖ₊₁` points cut the circle into
`qₖ₊₁ - qₖ` gaps of length `|eₖ|` and `qₖ` gaps of length `|eₖ| + |eₖ₊₁|`. Both lengths occur
and are distinct if `qₖ < qₖ₊₁` and `aₖ₊₂` exists. At the last denominator of a terminating
expansion the two expressions coincide.

## Main statements

* `card_orbitFract_of_le_convDen`: for `N ≤ qⱼ` the first `N` points are distinct.
* `etaPos_eq_abs_convErr_succ_of_odd`, `etaNeg_eq_abs_convErr_sub_mul_of_odd`,
  `etaNeg_eq_abs_convErr_succ_of_even`, `etaPos_eq_abs_convErr_sub_mul_of_even`: the two lengths
  for `qₖ₊₁ < N ≤ qₖ₊₂`.
* `returnPos_eq_convDen_succ_of_odd`, `returnNeg_eq_convDen_add_mul_of_odd`,
  `returnNeg_eq_convDen_succ_of_even`, `returnPos_eq_convDen_add_mul_of_even`: the two return
  indices are `qₖ₊₁` and `qₖ + m qₖ₊₁`.
* `gaps_eq_replicate_of_convDen_lt`: for `qₖ₊₁ < N ≤ qₖ₊₂` there are `N - qₖ₊₁` gaps `|eₖ₊₁|`,
  `N - (qₖ + m qₖ₊₁)` gaps `|eₖ| - m |eₖ₊₁|` and `qₖ + (m + 1) qₖ₊₁ - N` gaps of their sum.
* `gaps_toFinset_subset_of_convDen_lt`: for `qₖ₊₁ < N ≤ qₖ₊₂` the gap lengths are among
  `|eₖ₊₁|`, `|eₖ| - m |eₖ₊₁|` and their sum.
* `returnPos_eq_one_of_le_convDen_one`, `returnNeg_eq_sub_one_of_le_convDen_one`: for
  `2 ≤ N ≤ q₁` the return indices are `1` and `N - 1`.
* `etaPos_eq_fract_of_le_convDen_one`, `etaNeg_eq_one_sub_mul_fract_of_le_convDen_one`:
  for `2 ≤ N ≤ q₁` the two lengths are `{α}` and `1 - (N - 1) {α}`.
* `gaps_eq_replicate_of_le_convDen_one`: for `1 ≤ N ≤ q₁` the multiset consists of `N - 1`
  copies of `{α}` and one wrap-around gap.
* `gaps_toFinset_subset_of_le_convDen_one`: for `N ≤ q₁` the gap lengths are among `{α}`,
  `1 - (N - 1) {α}` and their sum.
* `gaps_convDen_succ`: the gap multiset at every convergent denominator `qₖ₊₁` for which `aₖ₊₁`
  exists.
* `card_toFinset_gaps_convDen_succ`: exactly two distinct lengths at `qₖ₊₁` when
  `qₖ < qₖ₊₁` and `aₖ₊₂` exists.

## References

* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, §10.15,
  for Lagrange's best approximation bound used in the first range.
* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §3, the *Three distance theorem*.
* V. T. Sós, *On the distribution mod 1 of the sequence nα*, Ann. Univ. Sci. Budapest. Eötvös
  Sect. Math. 1 (1958), 127–134.
* N. B. Slater, *Gaps and steps for the sequence nθ mod 1*, Proc. Cambridge Philos. Soc. 63
  (1967), 1115–1123.
-/

public section

open Finset GenContFract
open GenContFract (of)

namespace TauCeti

namespace Rotation

variable {α : ℝ} {N k : ℕ}

/-! ### The first `qⱼ` points are distinct -/

/-- For `N ≤ qⱼ`, the first `N` points of the orbit are distinct. For irrational `α` this holds
for every `N`; for rational `α` the denominators `qⱼ` are at most the denominator of `α`. -/
theorem card_orbitFract_of_le_convDen {j : ℕ} (hN : N ≤ α.convDen j) :
    #(orbitFract α N) = N := by
  by_cases hα : Irrational α
  · exact card_orbitFract_of_irrational hα N
  obtain ⟨r, rfl⟩ : ∃ r : ℚ, (r : ℝ) = α := by simpa [Irrational] using hα
  obtain ⟨n, hn⟩ := (terminates_iff_rat (r : ℝ)).2 ⟨r, rfl⟩
  have hconv : (r : ℝ).convergent n = r :=
    Rat.cast_injective (Real.convergent_eq_self_of_terminatedAt hn)
  have hle := Real.monotone_den_convergent (r : ℝ) (le_max_left j n)
  dsimp only at hle
  rw [Real.convergent_eq_of_terminatedAt hn (le_max_right j n), hconv] at hle
  rw [Real.convDen_def] at hN
  rw [card_orbitFract_ratCast, min_eq_left (hN.trans hle)]

/-! ### The lattice argument

Let `c = aₖ₊₂` be the next partial denominator. Writing `(n, p) = a (qₖ, pₖ) + b (qₖ₊₁, pₖ₊₁)`,
the signed error `(-1) ^ (k + 1) (n α - p)` is `-a |eₖ| + b |eₖ₊₁|`
(`Real.exists_convDen_add_two_eq_and_neg_one_pow_mul_sub_eq`). -/

/-- The integer `m = (N - 1 - qₖ) / qₖ₊₁` is the largest with `qₖ + m qₖ₊₁ < N`. -/
private theorem convDen_add_mul_lt (hk : α.convDen (k + 1) < N) :
    α.convDen k + (N - 1 - α.convDen k) / α.convDen (k + 1) * α.convDen (k + 1) < N ∧
      N ≤ α.convDen k +
        ((N - 1 - α.convDen k) / α.convDen (k + 1) + 1) * α.convDen (k + 1) := by
  have hmono : α.convDen k ≤ α.convDen (k + 1) := by
    simpa only [Real.convDen_def] using Real.monotone_den_convergent α k.le_succ
  have h1 := Nat.div_mul_le_self (N - 1 - α.convDen k) (α.convDen (k + 1))
  have h2 := Nat.lt_div_mul_add (a := N - 1 - α.convDen k) (Real.convDen_pos α (k + 1))
  rw [add_one_mul]
  constructor <;> omega

/-- For `0 ≤ n < N ≤ qₖ₊₂` with `qₖ₊₁ < N`, a signed error `(-1) ^ (k + 1) (n α - p)` of the sign
opposite to `eₖ₊₁` is at least `|eₖ| - m |eₖ₊₁|` in absolute value, where
`m = (N - 1 - qₖ) / qₖ₊₁`. -/
private theorem abs_convErr_sub_mul_le (hk : α.convDen (k + 1) < N)
    (hN : N ≤ α.convDen (k + 2)) {n : ℕ} (hnN : n < N) {p : ℤ}
    (hs : (-1) ^ (k + 1) * (n * α - p) < 0) :
    |α.convErr k| - ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| ≤
      -((-1) ^ (k + 1) * (n * α - p)) := by
  have h := Real.not_terminatedAt_of_convDen_lt (hk.trans_le hN)
  obtain ⟨hm1, hm2⟩ := convDen_add_mul_lt hk
  set m := (N - 1 - α.convDen k) / α.convDen (k + 1)
  obtain ⟨c, hq, hE, a, b, hn', hs'⟩ :=
    Real.exists_convDen_add_two_eq_and_neg_one_pow_mul_sub_eq h n p
  rw [Int.cast_natCast] at hs'
  have hF := Real.abs_convErr_pos h
  have hE0 := abs_nonneg (α.convErr k)
  have hG := abs_nonneg (α.convErr (k + 2))
  have hq0 : (0 : ℤ) < α.convDen k := mod_cast Real.convDen_pos α k
  have hq1 : (0 : ℤ) < α.convDen (k + 1) := mod_cast Real.convDen_pos α (k + 1)
  rw [hs'] at hs ⊢
  -- The sign forces `a ≥ 1`: for `a ≤ 0` it would force `b < 0`, and then `n < 0`.
  have ha : 1 ≤ a := by
    by_contra ha
    have ha' : (a : ℝ) ≤ 0 := mod_cast (show a ≤ 0 by omega)
    have hb : (b : ℝ) < 0 := by nlinarith
    have hb' : b < 0 := mod_cast hb
    have : (n : ℤ) < 0 := by rw [hn']; nlinarith
    omega
  have ha' : (1 : ℝ) ≤ a := mod_cast ha
  rcases le_or_gt b m with hbm | hbm
  · have hbm' : (b : ℝ) ≤ m := mod_cast hbm
    nlinarith
  · -- For `b > m`, `a = 1` would give `n ≥ qₖ + (m + 1) qₖ₊₁ ≥ N`; so `a ≥ 2`, and then
    -- `n < qₖ₊₂ = c qₖ₊₁ + qₖ` forces `b < c`.
    have hm2' : (N : ℤ) ≤ α.convDen k + (m + 1) * α.convDen (k + 1) := mod_cast hm2
    have ha2 : 2 ≤ a := by
      by_contra ha2
      obtain rfl : a = 1 := by omega
      have : (N : ℤ) ≤ n := by rw [hn']; nlinarith [hm2']
      omega
    have hbc : b < c := by
      by_contra! hbc
      have : (α.convDen (k + 2) : ℤ) ≤ n := by
        rw [hn', hq]
        push_cast
        nlinarith [hbc]
      omega
    have ha2' : (2 : ℝ) ≤ a := mod_cast ha2
    have hbc' : (b : ℝ) + 1 ≤ c := mod_cast hbc
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-! ### The two lengths and the return indices -/

/-- The two lengths `|eₖ₊₁|` and `|eₖ| - m |eₖ₊₁|` lie in `(0, 1)`. -/
private theorem lengths_mem_Ioo (hk : α.convDen (k + 1) < N) (hN : N ≤ α.convDen (k + 2)) :
    0 < |α.convErr (k + 1)| ∧ |α.convErr (k + 1)| < 1 ∧
      0 < |α.convErr k| -
        ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| ∧
      |α.convErr k| -
        ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| < 1 := by
  have h := Real.not_terminatedAt_of_convDen_lt (hk.trans_le hN)
  have h0 : ¬(of α).TerminatedAt k := mt (terminated_stable k.le_succ) h
  obtain ⟨hm1, -⟩ := convDen_add_mul_lt hk
  set m := (N - 1 - α.convDen k) / α.convDen (k + 1)
  obtain ⟨c, hq, hE, -⟩ := Real.exists_convDen_add_two_eq_and_neg_one_pow_mul_sub_eq h 0 0
  have hF := Real.abs_convErr_pos h
  have hFE := Real.abs_convErr_succ_lt h0
  have hE1 : |α.convErr k| < 1 := by
    have := Real.abs_convErr_lt_inv_convDen_succ h
    have hq1 : (1 : ℝ) ≤ α.convDen (k + 1) := mod_cast Real.convDen_pos α (k + 1)
    exact this.trans_le (div_le_one_of_le₀ hq1 (by positivity))
  -- `qₖ + m qₖ₊₁ < N ≤ c qₖ₊₁ + qₖ` forces `m < c`.
  have hmc : m < c := by
    by_contra hmc
    have := Nat.mul_le_mul_right (α.convDen (k + 1)) (not_lt.1 hmc)
    omega
  have hmc' : (m : ℝ) + 1 ≤ c := mod_cast hmc
  have hG := abs_nonneg (α.convErr (k + 2))
  refine ⟨hF, hFE.trans hE1, by nlinarith, by nlinarith [Nat.cast_nonneg (α := ℝ) m]⟩

section Range

variable (hk : α.convDen (k + 1) < N) (hN : N ≤ α.convDen (k + 2))
include hk hN

/-- For odd `k`, the point of index `qₖ₊₁` is `|eₖ₊₁|`. -/
private theorem fract_convDen_succ_mul_of_odd (hodd : Odd k) :
    Int.fract (α.convDen (k + 1) * α) = |α.convErr (k + 1)| := by
  obtain ⟨hF0, hF1, -⟩ := lengths_mem_Ioo hk hN
  refine Int.fract_eq_iff.2 ⟨hF0.le, hF1, α.convNum (k + 1), ?_⟩
  rw [Real.abs_convErr, hodd.add_one.neg_one_pow, one_mul, Real.convErr_def, sub_sub_cancel]

/-- For even `k`, the point of index `qₖ₊₁` is `1 - |eₖ₊₁|`. -/
private theorem fract_convDen_succ_mul_of_even (heven : Even k) :
    Int.fract (α.convDen (k + 1) * α) = 1 - |α.convErr (k + 1)| := by
  obtain ⟨hF0, hF1, -⟩ := lengths_mem_Ioo hk hN
  refine Int.fract_eq_iff.2 ⟨by linarith, by linarith, α.convNum (k + 1) - 1, ?_⟩
  rw [Real.abs_convErr, heven.add_one.neg_one_pow, Real.convErr_def]
  push_cast
  ring

/-- For odd `k`, the point of index `qₖ + m qₖ₊₁` is `1 - (|eₖ| - m |eₖ₊₁|)`. -/
private theorem fract_convDen_add_mul_mul_of_odd (hodd : Odd k) :
    Int.fract (((α.convDen k + (N - 1 - α.convDen k) / α.convDen (k + 1) * α.convDen (k + 1) :
      ℕ) : ℝ) * α) = 1 - (|α.convErr k| -
        ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)|) := by
  obtain ⟨-, -, hX0, hX1⟩ := lengths_mem_Ioo hk hN
  set m := (N - 1 - α.convDen k) / α.convDen (k + 1)
  refine Int.fract_eq_iff.2 ⟨by linarith, by linarith, α.convNum k + m * α.convNum (k + 1) - 1, ?_⟩
  have := Real.mul_sub_eq_mul_convErr_add_mul_convErr (ξ := α) (n := k) (a := 1) (b := m) rfl rfl
  rw [Real.abs_convErr, Real.abs_convErr, hodd.add_one.neg_one_pow, hodd.neg_one_pow]
  push_cast at this ⊢
  linarith

/-- For even `k`, the point of index `qₖ + m qₖ₊₁` is `|eₖ| - m |eₖ₊₁|`. -/
private theorem fract_convDen_add_mul_mul_of_even (heven : Even k) :
    Int.fract (((α.convDen k + (N - 1 - α.convDen k) / α.convDen (k + 1) * α.convDen (k + 1) :
      ℕ) : ℝ) * α) = |α.convErr k| -
        ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| := by
  obtain ⟨-, -, hX0, hX1⟩ := lengths_mem_Ioo hk hN
  set m := (N - 1 - α.convDen k) / α.convDen (k + 1)
  refine Int.fract_eq_iff.2 ⟨hX0.le, hX1, α.convNum k + m * α.convNum (k + 1), ?_⟩
  have := Real.mul_sub_eq_mul_convErr_add_mul_convErr (ξ := α) (n := k) (a := 1) (b := m) rfl rfl
  rw [Real.abs_convErr, Real.abs_convErr, heven.add_one.neg_one_pow, heven.neg_one_pow]
  push_cast at this ⊢
  linarith

/-- For odd `k` and `qₖ₊₁ < N ≤ qₖ₊₂`, the least positive point is `|eₖ₊₁|`, the point of index
`qₖ₊₁`. -/
theorem etaPos_eq_abs_convErr_succ_of_odd (hodd : Odd k) :
    etaPos α N = |α.convErr (k + 1)| := by
  have h := Real.not_terminatedAt_of_convDen_lt (hk.trans_le hN)
  have hσ : ((-1 : ℝ) ^ (k + 1)) = 1 := hodd.add_one.neg_one_pow
  refine etaPos_eq_of_forall_le hk (fract_convDen_succ_mul_of_odd hk hN hodd)
    (Real.abs_convErr_pos h).ne' fun n hn hnN => ?_
  have := Real.abs_convErr_succ_le_neg_one_pow_mul_sub hn (hnN.trans_le hN) (p := ⌊n * α⌋)
    (by rw [hσ, one_mul, Int.self_sub_floor]; exact Int.fract_nonneg _)
  rwa [hσ, one_mul, Int.self_sub_floor] at this

/-- For odd `k` and `qₖ₊₁ < N ≤ qₖ₊₂`, the wrap-around gap is `|eₖ| - m |eₖ₊₁|` with
`m = (N - 1 - qₖ) / qₖ₊₁`: the largest point is the point of index `qₖ + m qₖ₊₁`. -/
theorem etaNeg_eq_abs_convErr_sub_mul_of_odd (hodd : Odd k) :
    etaNeg α N = |α.convErr k| -
      ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| := by
  have hσ : ((-1 : ℝ) ^ (k + 1)) = 1 := hodd.add_one.neg_one_pow
  refine etaNeg_eq_of_forall_le (convDen_add_mul_lt hk).1
    (fract_convDen_add_mul_mul_of_odd hk hN hodd) fun n hnN => ?_
  have := abs_convErr_sub_mul_le hk hN hnN (p := ⌊n * α⌋ + 1)
    (by push_cast; rw [hσ, one_mul]; linarith [Int.self_sub_floor (n * α),
      Int.fract_lt_one (n * α)])
  push_cast at this
  rw [hσ, one_mul] at this
  linarith [Int.self_sub_floor (n * α)]

/-- For even `k` and `qₖ₊₁ < N ≤ qₖ₊₂`, the wrap-around gap is `|eₖ₊₁|`: the largest point is
the point of index `qₖ₊₁`. -/
theorem etaNeg_eq_abs_convErr_succ_of_even (heven : Even k) :
    etaNeg α N = |α.convErr (k + 1)| := by
  have hσ : ((-1 : ℝ) ^ (k + 1)) = -1 := heven.add_one.neg_one_pow
  refine etaNeg_eq_of_forall_le hk (fract_convDen_succ_mul_of_even hk hN heven) fun n hnN => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (lengths_mem_Ioo hk hN).2.1.le
  have := Real.abs_convErr_succ_le_neg_one_pow_mul_sub hn (hnN.trans_le hN) (p := ⌊n * α⌋ + 1)
    (by push_cast; rw [hσ]; linarith [Int.self_sub_floor (n * α), Int.fract_lt_one (n * α)])
  push_cast at this
  rw [hσ] at this
  linarith [Int.self_sub_floor (n * α)]

/-- For even `k` and `qₖ₊₁ < N ≤ qₖ₊₂`, the least positive point is `|eₖ| - m |eₖ₊₁|` with
`m = (N - 1 - qₖ) / qₖ₊₁`, the point of index `qₖ + m qₖ₊₁`. -/
theorem etaPos_eq_abs_convErr_sub_mul_of_even (heven : Even k) :
    etaPos α N = |α.convErr k| -
      ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| := by
  have h := Real.not_terminatedAt_of_convDen_lt (hk.trans_le hN)
  have hσ : ((-1 : ℝ) ^ (k + 1)) = -1 := heven.add_one.neg_one_pow
  refine etaPos_eq_of_forall_le (convDen_add_mul_lt hk).1
    (fract_convDen_add_mul_mul_of_even hk hN heven) (lengths_mem_Ioo hk hN).2.2.1.ne'
    fun n hn hnN => ?_
  -- The point of index `n` is not `0`, since `0` is a signed error of the sign of `eₖ₊₁`.
  have hpos : 0 < Int.fract (n * α) := by
    refine (Int.fract_nonneg _).lt_of_ne fun h0 => ?_
    have := Real.abs_convErr_succ_le_neg_one_pow_mul_sub hn (hnN.trans_le hN) (p := ⌊n * α⌋)
      (by rw [Int.self_sub_floor, ← h0, mul_zero])
    rw [Int.self_sub_floor, ← h0, mul_zero] at this
    linarith [Real.abs_convErr_pos h]
  have := abs_convErr_sub_mul_le hk hN hnN (p := ⌊n * α⌋)
    (by rw [hσ, Int.self_sub_floor]; linarith)
  rw [hσ, Int.self_sub_floor] at this
  linarith

/-- For odd `k` and `qₖ₊₁ < N ≤ qₖ₊₂`, the return index `returnPos α N` is `qₖ₊₁`. -/
theorem returnPos_eq_convDen_succ_of_odd (hodd : Odd k) : returnPos α N = α.convDen (k + 1) :=
  ((eq_returnPos_iff (by rwa [card_orbitFract_of_le_convDen hN])).2
    ((fract_convDen_succ_mul_of_odd hk hN hodd).trans
      (etaPos_eq_abs_convErr_succ_of_odd hk hN hodd).symm)).symm

/-- For odd `k` and `qₖ₊₁ < N ≤ qₖ₊₂`, the return index `returnNeg α N` is `qₖ + m qₖ₊₁` with
`m = (N - 1 - qₖ) / qₖ₊₁`. -/
theorem returnNeg_eq_convDen_add_mul_of_odd (hodd : Odd k) :
    returnNeg α N =
      α.convDen k + (N - 1 - α.convDen k) / α.convDen (k + 1) * α.convDen (k + 1) :=
  ((eq_returnNeg_iff (by rw [card_orbitFract_of_le_convDen hN]; exact (convDen_add_mul_lt hk).1)).2
    ((fract_convDen_add_mul_mul_of_odd hk hN hodd).trans
      (by rw [etaNeg_eq_abs_convErr_sub_mul_of_odd hk hN hodd]))).symm

/-- For even `k` and `qₖ₊₁ < N ≤ qₖ₊₂`, the return index `returnNeg α N` is `qₖ₊₁`. -/
theorem returnNeg_eq_convDen_succ_of_even (heven : Even k) : returnNeg α N = α.convDen (k + 1) :=
  ((eq_returnNeg_iff (by rwa [card_orbitFract_of_le_convDen hN])).2
    ((fract_convDen_succ_mul_of_even hk hN heven).trans
      (by rw [etaNeg_eq_abs_convErr_succ_of_even hk hN heven]))).symm

/-- For even `k` and `qₖ₊₁ < N ≤ qₖ₊₂`, the return index `returnPos α N` is `qₖ + m qₖ₊₁` with
`m = (N - 1 - qₖ) / qₖ₊₁`. -/
theorem returnPos_eq_convDen_add_mul_of_even (heven : Even k) :
    returnPos α N =
      α.convDen k + (N - 1 - α.convDen k) / α.convDen (k + 1) * α.convDen (k + 1) :=
  ((eq_returnPos_iff (by rw [card_orbitFract_of_le_convDen hN]; exact (convDen_add_mul_lt hk).1)).2
    ((fract_convDen_add_mul_mul_of_even hk hN heven).trans
      (etaPos_eq_abs_convErr_sub_mul_of_even hk hN heven).symm)).symm

/-- **The gaps through the continued fraction.** For `qₖ₊₁ < N ≤ qₖ₊₂` and
`m = (N - 1 - qₖ) / qₖ₊₁`, the points `Int.fract (n * α)`, `n < N`, cut the circle into
`N - qₖ₊₁` gaps `|eₖ₊₁|`, `N - (qₖ + m qₖ₊₁)` gaps `|eₖ| - m |eₖ₊₁|` and
`qₖ + (m + 1) qₖ₊₁ - N` gaps `|eₖ| - m |eₖ₊₁| + |eₖ₊₁|`. -/
theorem gaps_eq_replicate_of_convDen_lt :
    gaps α N = Multiset.replicate (N - α.convDen (k + 1)) |α.convErr (k + 1)| +
      Multiset.replicate
        (N - (α.convDen k + (N - 1 - α.convDen k) / α.convDen (k + 1) * α.convDen (k + 1)))
        (|α.convErr k| -
          ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)|) +
      Multiset.replicate
        (α.convDen k + ((N - 1 - α.convDen k) / α.convDen (k + 1) + 1) * α.convDen (k + 1) - N)
        (|α.convErr k| -
          ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| +
            |α.convErr (k + 1)|) := by
  have h2 : 2 ≤ #(orbitFract α N) := by
    rw [card_orbitFract_of_le_convDen hN]
    have := Real.convDen_pos α (k + 1)
    omega
  rw [gaps_eq_replicate_add h2, card_orbitFract_of_le_convDen hN, add_one_mul]
  rcases k.even_or_odd with heven | hodd
  · rw [etaPos_eq_abs_convErr_sub_mul_of_even hk hN heven,
      etaNeg_eq_abs_convErr_succ_of_even hk hN heven,
      returnPos_eq_convDen_add_mul_of_even hk hN heven,
      returnNeg_eq_convDen_succ_of_even hk hN heven, add_comm (Multiset.replicate _ _)]
    congr 2
    omega
  · rw [etaPos_eq_abs_convErr_succ_of_odd hk hN hodd,
      etaNeg_eq_abs_convErr_sub_mul_of_odd hk hN hodd,
      returnPos_eq_convDen_succ_of_odd hk hN hodd,
      returnNeg_eq_convDen_add_mul_of_odd hk hN hodd, add_comm |α.convErr (k + 1)|]
    congr 2
    omega

/-- **The gap lengths through the continued fraction.** For `qₖ₊₁ < N ≤ qₖ₊₂`, every gap
between the points `Int.fract (n * α)`, `n < N`, is `|eₖ₊₁|`, `|eₖ| - m |eₖ₊₁|` or their sum,
where `m = (N - 1 - qₖ) / qₖ₊₁`. -/
theorem gaps_toFinset_subset_of_convDen_lt :
    (gaps α N).toFinset ⊆
      {|α.convErr (k + 1)|,
        |α.convErr k| - ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)|,
        |α.convErr k| - ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| +
          |α.convErr (k + 1)|} := by
  intro x hx
  rw [gaps_eq_replicate_of_convDen_lt hk hN] at hx
  simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end Range

/-! ### Two gap lengths at a convergent denominator -/

/-- The case `k + 1` of `gaps_convDen_succ`. -/
private theorem gaps_convDen_add_two (h : α.convDen (k + 1) < α.convDen (k + 2)) :
    gaps α (α.convDen (k + 2)) =
      Multiset.replicate (α.convDen (k + 2) - α.convDen (k + 1)) |α.convErr (k + 1)| +
        Multiset.replicate (α.convDen (k + 1)) (|α.convErr (k + 1)| + |α.convErr (k + 2)|) := by
  obtain ⟨c, hq, hE, -⟩ := Real.exists_convDen_add_two_eq_and_neg_one_pow_mul_sub_eq
    (Real.not_terminatedAt_of_convDen_lt h) 0 0
  obtain ⟨hm1, hm2⟩ := convDen_add_mul_lt h
  rw [gaps_eq_replicate_of_convDen_lt h le_rfl]
  generalize (α.convDen (k + 2) - 1 - α.convDen k) / α.convDen (k + 1) = m at *
  -- At `N = qₖ₊₂ = c qₖ₊₁ + qₖ`, the integer `m` is `c - 1`.
  obtain rfl : c = m + 1 := by
    have h₁ : c * α.convDen (k + 1) ≤ (m + 1) * α.convDen (k + 1) := by omega
    have h₂ : m * α.convDen (k + 1) < c * α.convDen (k + 1) := by omega
    exact le_antisymm (Nat.le_of_mul_le_mul_right h₁ (Real.convDen_pos α (k + 1)))
      (Nat.lt_of_mul_lt_mul_right h₂)
  rw [add_one_mul] at hq
  have hX : |α.convErr k| - m * |α.convErr (k + 1)| =
      |α.convErr (k + 1)| + |α.convErr (k + 2)| := by
    rw [hE]
    push_cast
    ring
  have h₁ : α.convDen (k + 2) - (α.convDen k + m * α.convDen (k + 1)) = α.convDen (k + 1) := by
    omega
  have h₀ : α.convDen k + (m + 1) * α.convDen (k + 1) - α.convDen (k + 2) = 0 := by
    rw [add_one_mul]
    omega
  rw [hX, h₁, h₀, Multiset.replicate_zero, add_zero]

/-! ### The first range `N ≤ q₁` -/

/-- For `2 ≤ N ≤ q₁`, the least positive orbit point is `{α} = |e₀|`. -/
theorem etaPos_eq_fract_of_le_convDen_one (h2 : 2 ≤ N) (hN : N ≤ α.convDen 1) :
    etaPos α N = Int.fract α := by
  refine etaPos_eq_of_forall_le (n₀ := 1) h2 (by simp) ?_ fun n hn hnN => ?_
  · have h : α.convDen 0 < α.convDen (0 + 1) := by rw [Real.convDen_zero]; exact h2.trans hN
    simpa only [Real.convErr_zero] using
      Real.convErr_ne_zero (Real.not_terminatedAt_of_convDen_lt h)
  -- Taking p = ⌊n α⌋ in Lagrange's bound makes the error exactly the fractional part.
  simpa [Real.convergent_zero, Int.self_sub_floor, Int.abs_fract] using
    Real.abs_den_convergent_mul_sub_num_convergent_le α 0 (q := n) (by exact_mod_cast hn.ne')
      (by simpa only [Int.natAbs_natCast, ← Real.convDen_def] using hnN.trans_le hN) ⌊n * α⌋

/-- For `2 ≤ N ≤ q₁`, the least positive point has index `1`. -/
theorem returnPos_eq_one_of_le_convDen_one (h2 : 2 ≤ N) (hN : N ≤ α.convDen 1) :
    returnPos α N = 1 := by
  refine ((eq_returnPos_iff (h2.trans_eq (card_orbitFract_of_le_convDen hN).symm)).2 ?_).symm
  simp [etaPos_eq_fract_of_le_convDen_one h2 hN]

/-- For `N ≤ q₁`, the negative return index is `N - 1`, including the value `0` for `N ≤ 1`. -/
theorem returnNeg_eq_sub_one_of_le_convDen_one (hN : N ≤ α.convDen 1) :
    returnNeg α N = N - 1 := by
  rcases lt_or_ge N 2 with h2 | h2
  · interval_cases N <;> simp
  have hcard := card_orbitFract_of_le_convDen hN
  have hsum := le_returnPos_add_returnNeg (h2.trans_eq hcard.symm)
  rw [hcard, returnPos_eq_one_of_le_convDen_one h2 hN] at hsum
  have hlt := returnNeg_lt α (N := N) (by omega)
  omega

/-- For `1 ≤ N ≤ q₁`, the multiset of gaps contains `N - 1` copies of `{α}` and one
copy of the wrap-around length. -/
theorem gaps_eq_replicate_of_le_convDen_one (h1 : 0 < N) (hN : N ≤ α.convDen 1) :
    gaps α N = Multiset.replicate (N - 1) (Int.fract α) + {etaNeg α N} := by
  rcases (Nat.succ_le_of_lt h1).eq_or_lt with h | h2
  · subst N
    simp [etaNeg_def]
  have hcard := card_orbitFract_of_le_convDen hN
  rw [gaps_eq_replicate_add (h2.trans_eq hcard.symm), hcard,
    returnPos_eq_one_of_le_convDen_one h2 hN, returnNeg_eq_sub_one_of_le_convDen_one hN,
    etaPos_eq_fract_of_le_convDen_one h2 hN]
  simp [Nat.sub_sub_self h1, Nat.add_sub_of_le h1]

/-- For `N ≤ q₁`, `etaNeg α N = 1 - (N - 1) {α}`, also giving `1` for the empty orbit. -/
theorem etaNeg_eq_one_sub_mul_fract_of_le_convDen_one (hN : N ≤ α.convDen 1) :
    etaNeg α N = 1 - (N - 1 : ℕ) * Int.fract α := by
  rcases N.eq_zero_or_pos with rfl | h1
  · simp
  have h := sum_gaps α h1
  rw [gaps_eq_replicate_of_le_convDen_one h1 hN, Multiset.sum_add, Multiset.sum_replicate,
    nsmul_eq_mul, Multiset.sum_singleton] at h
  exact eq_sub_of_add_eq' h

/-- **The gap lengths before the first convergent denominator.** For `N ≤ q₁`, the points
`Int.fract (n * α)`, `n < N`, are the multiples `n {α}`, and every gap is `{α}`,
`1 - (N - 1) {α}` or their sum. -/
theorem gaps_toFinset_subset_of_le_convDen_one (hN : N ≤ α.convDen 1) :
    (gaps α N).toFinset ⊆
      {Int.fract α, 1 - (N - 1 : ℕ) * Int.fract α,
        1 - (N - 1 : ℕ) * Int.fract α + Int.fract α} := by
  rcases lt_or_ge N 2 with hN2 | hN2
  · interval_cases N <;> simp
  refine (gaps_toFinset_subset α N).trans_eq ?_
  rw [etaPos_eq_fract_of_le_convDen_one hN2 hN,
    etaNeg_eq_one_sub_mul_fract_of_le_convDen_one hN, add_comm (Int.fract α)]

/-! ### All convergent denominators from `q₁` onwards -/

/-- **Two gap lengths at a convergent denominator.** When the partial quotient `aₖ₊₁` exists, the
first `qₖ₊₁` points cut the circle into `qₖ₊₁ - qₖ` gaps of length `|eₖ|` and `qₖ` gaps of length
`|eₖ| + |eₖ₊₁|`. -/
theorem gaps_convDen_succ (h : ¬(of α).TerminatedAt k) :
    gaps α (α.convDen (k + 1)) =
      Multiset.replicate (α.convDen (k + 1) - α.convDen k) |α.convErr k| +
        Multiset.replicate (α.convDen k) (|α.convErr k| + |α.convErr (k + 1)|) := by
  cases k with
  | succ k => exact gaps_convDen_add_two (Real.convDen_succ_lt_convDen_add_two h)
  | zero =>
    have hq := Real.abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen h
    have h1 := Real.convDen_pos α 1
    rw [gaps_eq_replicate_of_le_convDen_one h1 le_rfl,
      etaNeg_eq_one_sub_mul_fract_of_le_convDen_one le_rfl, Real.convDen_zero,
      Multiset.replicate_one, Nat.cast_sub h1]
    simp only [Real.convErr_zero, Int.abs_fract, Real.convDen_zero, Nat.cast_one, mul_one] at hq ⊢
    rw [add_right_inj, Multiset.singleton_inj]
    linear_combination -hq

/-- If `qₖ < qₖ₊₁` and the continued fraction continues past `qₖ₊₁`, the gaps at `qₖ₊₁` have
exactly two distinct lengths. -/
theorem card_toFinset_gaps_convDen_succ (hlt : α.convDen k < α.convDen (k + 1))
    (h : ¬(of α).TerminatedAt (k + 1)) : #(gaps α (α.convDen (k + 1))).toFinset = 2 := by
  rw [gaps_convDen_succ (Real.not_terminatedAt_of_convDen_lt hlt)]
  simp [Multiset.toFinset_add, (Nat.sub_pos_of_lt hlt).ne', (Real.convDen_pos α k).ne',
    (Real.abs_convErr_pos h).ne']

end Rotation

end TauCeti
