/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Rotation.ThreeGap.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents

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
The range `N ≤ q₁` is not of this form; there the points are `n {α}` and the lengths are
`{α}`, `1 - (N - 1) {α}` and their sum. No hypothesis on `α` is needed: once the continued
fraction has terminated the denominators are constant, and the range `qₖ₊₁ < N ≤ qₖ₊₂` is empty.

The proof is the lattice argument of the theory of best approximations. Since
`pₖ qₖ₊₁ - pₖ₊₁ qₖ = ±1`, every pair of integers `(n, p)` is `a (qₖ, pₖ) + b (qₖ₊₁, pₖ₊₁)` for
integers `a` and `b`, and then `(-1) ^ (k + 1) (n α - p) = -a |eₖ| + b |eₖ₊₁|`. Together with
`|eₖ| = aₖ₊₂ |eₖ₊₁| + |eₖ₊₂|` and `qₖ₊₂ = aₖ₊₂ qₖ₊₁ + qₖ`, the constraint `0 ≤ n < N ≤ qₖ₊₂`
bounds `a` and `b` so that a signed error of the sign of `eₖ₊₁` is at least `|eₖ₊₁|`, and one of
the opposite sign is at least `|eₖ| - m |eₖ₊₁|` in absolute value.

At `N = qₖ₊₂` the third length does not occur: the `qₖ₊₂` points cut the circle into
`qₖ₊₂ - qₖ₊₁` gaps of length `|eₖ₊₁|` and `qₖ₊₁` gaps of length `|eₖ₊₁| + |eₖ₊₂|`.

## Main statements

* `card_orbitFract_of_le_convDen`: for `N ≤ qⱼ` the first `N` points are distinct.
* `etaPos_eq_abs_convErr_succ_of_odd`, `etaNeg_eq_abs_convErr_sub_mul_of_odd`,
  `etaNeg_eq_abs_convErr_succ_of_even`, `etaPos_eq_abs_convErr_sub_mul_of_even`: the two lengths
  for `qₖ₊₁ < N ≤ qₖ₊₂`.
* `returnPos_eq_convDen_succ_of_odd`, `returnNeg_eq_convDen_add_mul_of_odd`,
  `returnNeg_eq_convDen_succ_of_even`, `returnPos_eq_convDen_add_mul_of_even`: the two return
  indices are `qₖ₊₁` and `qₖ + m qₖ₊₁`.
* `gaps_toFinset_subset_of_convDen_lt`: for `qₖ₊₁ < N ≤ qₖ₊₂` the gap lengths are among
  `|eₖ₊₁|`, `|eₖ| - m |eₖ₊₁|` and their sum.
* `gaps_toFinset_subset_of_le_convDen_one`: for `N ≤ q₁` the gap lengths are among `{α}`,
  `1 - (N - 1) {α}` and their sum.
* `gaps_convDen_add_two`: at `N = qₖ₊₂` there are `qₖ₊₂ - qₖ₊₁` gaps `|eₖ₊₁|` and `qₖ₊₁` gaps
  `|eₖ₊₁| + |eₖ₊₂|`.

## References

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
  have hconv : (r : ℝ).convergent n = r := Rat.cast_injective (α := ℝ) <| by
    rw [← Real.convs_eq_convergent, ← of_correctness_of_terminatedAt hn]
  have hle := Real.monotone_den_convergent (r : ℝ) (le_max_left j n)
  dsimp only at hle
  rw [Real.convergent_eq_of_terminatedAt hn (le_max_right j n), hconv] at hle
  rw [Real.convDen_def] at hN
  rw [card_orbitFract_ratCast, min_eq_left (hN.trans hle)]

/-! ### The lattice argument

Let `c = aₖ₊₂` be the next partial denominator. Writing `(n, p) = a (qₖ, pₖ) + b (qₖ₊₁, pₖ₊₁)`,
the signed error `(-1) ^ (k + 1) (n α - p)` is `-a |eₖ| + b |eₖ₊₁|`. -/

/-- The data of the lattice argument: the next partial denominator `c`, with
`qₖ₊₂ = c qₖ₊₁ + qₖ` and `|eₖ| = c |eₖ₊₁| + |eₖ₊₂|`, and the coordinates `(a, b)` of `(n, p)` in
the basis `(qₖ, pₖ)`, `(qₖ₊₁, pₖ₊₁)`. -/
private theorem exists_coords (h : ¬(of α).TerminatedAt (k + 1)) (n : ℕ) (p : ℤ) :
    ∃ c : ℕ, α.convDen (k + 2) = c * α.convDen (k + 1) + α.convDen k ∧
      |α.convErr k| = c * |α.convErr (k + 1)| + |α.convErr (k + 2)| ∧
      ∃ a b : ℤ, (n : ℤ) = a * α.convDen k + b * α.convDen (k + 1) ∧
        (-1) ^ (k + 1) * (n * α - p) = -a * |α.convErr k| + b * |α.convErr (k + 1)| := by
  obtain ⟨c, hc⟩ := exists_nat_partDens_get?_eq h
  obtain ⟨a, b, hn, hp⟩ := Real.exists_eq_mul_convDen_add_mul_convDen
    (mt (terminated_stable k.le_succ) h) n p
  refine ⟨c, Real.convDen_add_two hc, Real.abs_convErr_eq_mul_abs_convErr_succ_add hc, a, b, hn,
    ?_⟩
  have hnR : (n : ℝ) = a * α.convDen k + b * α.convDen (k + 1) := by exact_mod_cast hn
  have hpR : (p : ℝ) = a * α.convNum k + b * α.convNum (k + 1) := by exact_mod_cast hp
  rw [Real.abs_convErr, Real.abs_convErr, Real.convErr_def, Real.convErr_def, hnR, hpR]
  ring

/-- For `0 < n < N ≤ qₖ₊₂`, a signed error `(-1) ^ (k + 1) (n α - p)` of the sign of `eₖ₊₁`, or
zero, is at least `|eₖ₊₁|`. -/
private theorem abs_convErr_succ_le (h : ¬(of α).TerminatedAt (k + 1))
    (hN : N ≤ α.convDen (k + 2)) {n : ℕ} (hn : 0 < n) (hnN : n < N) {p : ℤ}
    (hs : 0 ≤ (-1) ^ (k + 1) * (n * α - p)) :
    |α.convErr (k + 1)| ≤ (-1) ^ (k + 1) * (n * α - p) := by
  obtain ⟨c, hq, hE, a, b, hn', hs'⟩ := exists_coords h n p
  have hF := Real.abs_convErr_pos h
  have hE0 := abs_nonneg (α.convErr k)
  have hG := abs_nonneg (α.convErr (k + 2))
  have hq0 : (0 : ℤ) < α.convDen k := mod_cast Real.convDen_pos α k
  have hq1 : (0 : ℤ) < α.convDen (k + 1) := mod_cast Real.convDen_pos α (k + 1)
  rw [hs'] at hs ⊢
  rcases le_or_gt a 0 with ha | ha
  · -- Since `0 < n`, `b ≥ 1`, and both terms are at least `0`, the second at least `|eₖ₊₁|`.
    have hb : 1 ≤ b := by
      by_contra hb
      have : (n : ℤ) ≤ 0 := by rw [hn']; nlinarith
      omega
    have ha' : (a : ℝ) ≤ 0 := mod_cast ha
    have hb' : (1 : ℝ) ≤ b := mod_cast hb
    nlinarith
  · -- For `a ≥ 1` the sign forces `b ≥ c`, and then `n ≥ qₖ₊₂ ≥ N`.
    exfalso
    have ha' : (1 : ℝ) ≤ a := mod_cast ha
    have hbc : (c : ℝ) ≤ b := le_of_mul_le_mul_right (by nlinarith) hF
    have hbc' : (c : ℤ) ≤ b := mod_cast hbc
    have : (α.convDen (k + 2) : ℤ) ≤ n := by
      rw [hn', hq]
      push_cast
      nlinarith
    omega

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
  obtain ⟨c, hq, hE, a, b, hn', hs'⟩ := exists_coords h n p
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
  obtain ⟨c, hq, hE, -⟩ := exists_coords h 0 0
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

/-- The signed error of the index `qₖ + m qₖ₊₁` is `eₖ + m eₖ₊₁`. -/
private theorem convDen_add_mul_mul_sub (m : ℕ) :
    ((α.convDen k + m * α.convDen (k + 1) : ℕ) : ℝ) * α -
        ((α.convNum k + m * α.convNum (k + 1) : ℤ) : ℝ) =
      α.convErr k + m * α.convErr (k + 1) := by
  rw [Real.convErr_def, Real.convErr_def]
  push_cast
  ring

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
  have := convDen_add_mul_mul_sub (α := α) (k := k) m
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
  have := convDen_add_mul_mul_sub (α := α) (k := k) m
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
  have := abs_convErr_succ_le h hN hn hnN (p := ⌊n * α⌋)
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
  have h := Real.not_terminatedAt_of_convDen_lt (hk.trans_le hN)
  have hσ : ((-1 : ℝ) ^ (k + 1)) = -1 := heven.add_one.neg_one_pow
  refine etaNeg_eq_of_forall_le hk (fract_convDen_succ_mul_of_even hk hN heven) fun n hnN => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (lengths_mem_Ioo hk hN).2.1.le
  have := abs_convErr_succ_le h hN hn hnN (p := ⌊n * α⌋ + 1)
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
    have := abs_convErr_succ_le h hN hn hnN (p := ⌊n * α⌋)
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

/-- **The gap lengths through the continued fraction.** For `qₖ₊₁ < N ≤ qₖ₊₂`, every gap
between the points `Int.fract (n * α)`, `n < N`, is `|eₖ₊₁|`, `|eₖ| - m |eₖ₊₁|` or their sum,
where `m = (N - 1 - qₖ) / qₖ₊₁`. -/
theorem gaps_toFinset_subset_of_convDen_lt :
    (gaps α N).toFinset ⊆
      {|α.convErr (k + 1)|,
        |α.convErr k| - ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)|,
        |α.convErr k| - ((N - 1 - α.convDen k) / α.convDen (k + 1) : ℕ) * |α.convErr (k + 1)| +
          |α.convErr (k + 1)|} := by
  refine (gaps_toFinset_subset α N).trans_eq ?_
  rcases k.even_or_odd with heven | hodd
  · rw [etaPos_eq_abs_convErr_sub_mul_of_even hk hN heven,
      etaNeg_eq_abs_convErr_succ_of_even hk hN heven, Finset.insert_comm]
  · rw [etaPos_eq_abs_convErr_succ_of_odd hk hN hodd,
      etaNeg_eq_abs_convErr_sub_mul_of_odd hk hN hodd,
      add_comm |α.convErr (k + 1)|]

end Range

/-! ### Two gap lengths at a convergent denominator -/

/-- **Two gap lengths at a convergent denominator.** If `qₖ₊₁ < qₖ₊₂`, the first `qₖ₊₂` points
cut the circle into `qₖ₊₂ - qₖ₊₁` gaps of length `|eₖ₊₁|` and `qₖ₊₁` gaps of length
`|eₖ₊₁| + |eₖ₊₂|`. -/
theorem gaps_convDen_add_two (h : α.convDen (k + 1) < α.convDen (k + 2)) :
    gaps α (α.convDen (k + 2)) =
      Multiset.replicate (α.convDen (k + 2) - α.convDen (k + 1)) |α.convErr (k + 1)| +
        Multiset.replicate (α.convDen (k + 1)) (|α.convErr (k + 1)| + |α.convErr (k + 2)|) := by
  obtain ⟨c, hq, hE, -⟩ := exists_coords (Real.not_terminatedAt_of_convDen_lt h) 0 0
  obtain ⟨hm1, hm2⟩ := convDen_add_mul_lt h
  have h2 : 2 ≤ #(orbitFract α (α.convDen (k + 2))) := by
    rw [card_orbitFract_of_le_convDen le_rfl]
    have := Real.convDen_pos α (k + 1)
    omega
  rw [gaps_eq_replicate_add h2, card_orbitFract_of_le_convDen le_rfl]
  rcases k.even_or_odd with heven | hodd
  on_goal 1 =>
    rw [etaPos_eq_abs_convErr_sub_mul_of_even h le_rfl heven,
      etaNeg_eq_abs_convErr_succ_of_even h le_rfl heven,
      returnPos_eq_convDen_add_mul_of_even h le_rfl heven,
      returnNeg_eq_convDen_succ_of_even h le_rfl heven]
  on_goal 2 =>
    rw [etaPos_eq_abs_convErr_succ_of_odd h le_rfl hodd,
      etaNeg_eq_abs_convErr_sub_mul_of_odd h le_rfl hodd,
      returnPos_eq_convDen_succ_of_odd h le_rfl hodd,
      returnNeg_eq_convDen_add_mul_of_odd h le_rfl hodd]
  all_goals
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
    have h₀ : α.convDen (k + 1) + (α.convDen k + m * α.convDen (k + 1)) - α.convDen (k + 2) = 0 :=
      by omega
    simp only [hX, h₁, h₀, Multiset.replicate_zero, zero_add, add_comm]

/-! ### The first range `N ≤ q₁` -/

/-- **The gap lengths before the first convergent denominator.** For `N ≤ q₁`, the points
`Int.fract (n * α)`, `n < N`, are the multiples `n {α}`, and every gap is `{α}`,
`1 - (N - 1) {α}` or their sum. -/
theorem gaps_toFinset_subset_of_le_convDen_one (hN : N ≤ α.convDen 1) :
    (gaps α N).toFinset ⊆
      {Int.fract α, 1 - (N - 1 : ℕ) * Int.fract α,
        1 - (N - 1 : ℕ) * Int.fract α + Int.fract α} := by
  rcases lt_or_ge N 2 with hN2 | hN2
  · interval_cases N <;> simp
  have h := Real.not_terminatedAt_of_convDen_lt (n := 0) (ξ := α)
    (by rw [Real.convDen_zero, zero_add]; omega)
  have hf := Real.abs_convErr_pos h
  have hq := Real.abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen h
  rw [Real.convErr_zero, abs_of_nonneg (Int.fract_nonneg α)] at hf hq
  have hf1 : Int.fract α * α.convDen 1 ≤ 1 := by
    nlinarith [abs_nonneg (α.convErr 1), Real.cast_convDen_pos α 0]
  -- The point of index `n < N` is `n {α}`.
  have hpt : ∀ n < N, Int.fract (n * α) = n * Int.fract α := fun n hn => by
    refine Int.fract_eq_iff.2 ⟨by positivity, ?_, n * ⌊α⌋, ?_⟩
    · have : (n : ℝ) + 1 ≤ α.convDen 1 := by exact_mod_cast (show n + 1 ≤ α.convDen 1 by omega)
      nlinarith
    · push_cast
      rw [← mul_sub, Int.self_sub_fract]
  have hpos := etaPos_eq_of_forall_le (α := α) (N := N) (n₀ := 1) (by omega) (by simp)
    hf.ne' fun n hn hnN => by
      rw [hpt n hnN]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
  have hneg := etaNeg_eq_of_forall_le (α := α) (N := N) (n₀ := N - 1)
    (x := 1 - (N - 1 : ℕ) * Int.fract α) (by omega) (by rw [hpt _ (by omega), sub_sub_cancel])
    fun n hnN => by
      rw [hpt n hnN, sub_sub_cancel]
      have : (n : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast (show n ≤ N - 1 by omega)
      nlinarith
  refine (gaps_toFinset_subset α N).trans_eq ?_
  rw [hpos, hneg, add_comm (Int.fract α)]

end Rotation

end TauCeti
