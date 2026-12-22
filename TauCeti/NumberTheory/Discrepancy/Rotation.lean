/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Discrepancy.Star
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Ostrowski.DigitBound
public import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Ostrowski.Representation
import TauCeti.Algebra.Order.Floor.BigOperators
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Algebra.Order.Floor.Ring

/-!
# Discrepancy of rotations

A reduced rational rotation visits an equally spaced grid. If its lifted points move by
amounts in `[a, b]`, the size-weighted star discrepancy of their fractional parts is at most
`1 + q * (b - a)`. The estimate allows points to cross an integer: strict cut counts are sums
of differences of floors, and Hermite's identity evaluates the bounding sums.

For the first `qₖ` points of an orbit of the rotation by `α`, where `qₖ` is a convergent
denominator, the displacements all have the same sign and lie between zero and the convergent
error `qₖ α - pₖ`. The error bound `|qₖ α - pₖ| ≤ 1 / qₖ₊₁` then gives a size-weighted star
discrepancy at most `1 + qₖ / qₖ₊₁`, for every real `α` and every starting point
(`Real.convDen_mul_starDiscrepancy_block_le`). If the continued fraction has not terminated at
`k + 1`, then both inequalities are strict (`Real.convDen_mul_starDiscrepancy_block_lt`).

Since the non-strict bound is uniform in the starting point, consecutive orbit blocks can be
concatenated: an orbit segment of length `∑ bₖ qₖ` has size-weighted star discrepancy at most
`∑ bₖ (1 + qₖ / qₖ₊₁)` (`Real.weight_mul_starDiscrepancy_fract_le`).

The Ostrowski digits `bₖ` of `N` cut `N` consecutive orbit points into `bₖ` blocks of length `qₖ`
for each `k`, so for `N ≥ 1` the size-weighted star discrepancy `N D*` of these points is bounded by
continued-fraction data:

* `natCast_mul_starDiscrepancy_fract_lt`: `N D* < ∑ (bₖ + 1)` over the nonzero digits.
* `Irrational.natCast_mul_starDiscrepancy_fract_lt_of_partQuot_le`: if `α` is irrational and all
  partial quotients are at most `K`, then `N D* < Nat.boundedQuotientConst K * log (N + 1)`.
* `Irrational.exists_natCast_mul_starDiscrepancy_fract_le_log`: if `α` is irrational and the
  averages of the partial quotients are bounded, then `N D* ≤ C log N` for `N ≥ 2`, with `C`
  independent of `N`.
* `natCast_mul_starDiscrepancy_fract_goldenRatio_lt`: for the golden rotation,
  `N D* < 2 / log 2 * log (N + 1)`.

All these bounds are uniform in the starting point `x` of the orbit `x + j α`; the orbit
`j α` of `0` is the case `x = 0`.

## References

* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF
  Regional Conference Series in Applied Mathematics 63, SIAM, 1992, Theorem 3.3 (p. 26) and
  Corollaries 3.4 and 3.5 (p. 27).
-/

public section

open Finset

namespace TauCeti

/-- A sample whose lifts differ from a reduced rational grid by amounts in `[a, b]` has
size-weighted star discrepancy at most `1 + q * (b - a)`. No restriction on crossing integers
is needed. -/
theorem mul_starDiscrepancy_fract_le_of_sub_mem_Icc {q : ℕ} (y : Fin q → ℝ)
    (p : ℤ) (hpq : IsCoprime p (q : ℤ)) (x a b : ℝ)
    (hy : ∀ j, y j - (x + j * p / q) ∈ Set.Icc a b) :
    q * starDiscrepancy (fun j ↦ Int.fract (y j)) ≤ 1 + q * (b - a) := by
  apply (mul_starDiscrepancy_le_iff _).mpr
  intro t ht
  have hsum (u v : ℝ) :
      ∑ j : Fin q, (⌊u + j * p / q⌋ - ⌊v + j * p / q⌋) =
        ⌊q * u⌋ - ⌊q * v⌋ := by
    exact (Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ ⌊u + j * p / (q : ℝ)⌋ - ⌊v + j * p / (q : ℝ)⌋) q).trans
        (Int.sum_floor_sub_floor_mul_div p q hpq u v)
  have hcount : ((univ.filter fun j ↦ Int.fract (y j) < t).card : ℤ) =
      ∑ j, (⌊y j⌋ - ⌊y j - t⌋) := by
    simp_rw [Int.floor_sub_floor_sub_eq_ite _ ht]
    exact (sum_boole _ _).symm
  have hlo : ⌊q * (x + a)⌋ - ⌊q * (x + b - t)⌋ ≤
      ((univ.filter fun j ↦ Int.fract (y j) < t).card : ℤ) := by
    rw [hcount, ← hsum]
    apply sum_le_sum
    intro j _
    apply sub_le_sub <;> apply Int.floor_mono
    · linarith [(hy j).1]
    · linarith [(hy j).2]
  have hhi : ((univ.filter fun j ↦ Int.fract (y j) < t).card : ℤ) ≤
      ⌊q * (x + b)⌋ - ⌊q * (x + a - t)⌋ := by
    rw [hcount, ← hsum]
    apply sum_le_sum
    intro j _
    apply sub_le_sub <;> apply Int.floor_mono
    · linarith [(hy j).2]
    · linarith [(hy j).1]
  have hloR := (Int.cast_le (R := ℝ)).mpr hlo
  have hhiR := (Int.cast_le (R := ℝ)).mpr hhi
  have h₁ := (abs_lt.mp (Int.abs_floor_sub_floor_sub_lt
    (q * (x + b - t)) (q * (x + a)))).1
  have h₂ := (abs_lt.mp (Int.abs_floor_sub_floor_sub_lt
    (q * (x + a - t)) (q * (x + b)))).2
  push_cast at hloR hhiR h₁ h₂
  exact (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩).le

/-- The size-weighted star discrepancy of a rotation block at a convergent denominator `qₖ`
exceeds one by at most `qₖ` times the absolute value of the convergent error, for every
starting point. -/
private theorem convDen_mul_starDiscrepancy_block_le_one_add (α : ℝ) (k : ℕ) (x : ℝ) :
    α.convDen k * starDiscrepancy (fun j : Fin (α.convDen k) ↦
      Int.fract (x + j * α)) ≤ 1 + α.convDen k * |α.convErr k| := by
  let e := α.convErr k
  have hq := α.cast_convDen_pos k
  have happrox := mul_starDiscrepancy_fract_le_of_sub_mem_Icc
    (fun j : Fin (α.convDen k) ↦ x + j * α) (α.convNum k)
    (α.isCoprime_convNum_convDen k) x (min 0 e) (max 0 e) ?_
  · have hwidth : max 0 e - min 0 e = |e| := by
      rw [max_sub_min_eq_abs]
      simp
    rw [hwidth] at happrox
    exact happrox
  · intro j
    have hj : (0 : ℝ) ≤ (j : ℝ) / α.convDen k ∧ (j : ℝ) / α.convDen k ≤ 1 := by
      constructor
      · positivity
      · apply (div_le_one hq).mpr
        exact_mod_cast j.isLt.le
    have heq : (x + j * α) - (x + j * α.convNum k / α.convDen k) =
        ((j : ℝ) / α.convDen k) * e := by
      dsimp [e]
      rw [Real.convErr_def]
      field_simp
      ring
    rw [heq]
    constructor <;> by_cases he : 0 ≤ e
    · simp only [min_eq_left he]
      exact mul_nonneg hj.1 he
    · rw [min_eq_right (le_of_not_ge he)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hj.2) (neg_nonneg.mpr (le_of_not_ge he))]
    · rw [max_eq_right he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hj.2) he]
    · rw [max_eq_left (le_of_not_ge he)]
      exact mul_nonpos_of_nonneg_of_nonpos hj.1 (le_of_not_ge he)

/-- A rotation block at a convergent denominator has size-weighted star discrepancy less than
`1 + qₖ / qₖ₊₁`, for every starting point, provided the continued fraction has not terminated
at `k + 1`. -/
theorem _root_.Real.convDen_mul_starDiscrepancy_block_lt (α : ℝ) {k : ℕ}
    (h : ¬(GenContFract.of α).TerminatedAt (k + 1)) (x : ℝ) :
    α.convDen k * starDiscrepancy (fun j : Fin (α.convDen k) ↦
      Int.fract (x + j * α)) < 1 + (α.convDen k : ℝ) / α.convDen (k + 1) := by
  refine (convDen_mul_starDiscrepancy_block_le_one_add α k x).trans_lt ?_
  rw [← mul_one_div]
  gcongr
  · exact α.cast_convDen_pos k
  · exact Real.abs_convErr_lt_inv_convDen_succ h

/-- A rotation block at a convergent denominator has size-weighted star discrepancy at most
`1 + qₖ / qₖ₊₁`, for every starting point and every rotation, rational or not. -/
theorem _root_.Real.convDen_mul_starDiscrepancy_block_le (α : ℝ) (k : ℕ) (x : ℝ) :
    α.convDen k * starDiscrepancy (fun j : Fin (α.convDen k) ↦
      Int.fract (x + j * α)) ≤ 1 + (α.convDen k : ℝ) / α.convDen (k + 1) := by
  refine (convDen_mul_starDiscrepancy_block_le_one_add α k x).trans ?_
  rw [← mul_one_div]
  gcongr
  exact Real.abs_convErr_le_inv_convDen_succ α k

/-! ### Concatenating blocks -/

/-- Cutting an orbit segment of a rotation into two segments: the size-weighted star
discrepancy of the whole is at most the sum of those of the two parts. -/
theorem _root_.Real.add_mul_starDiscrepancy_fract_add_mul_le (α x : ℝ) (m n : ℕ) :
    ((m + n : ℕ) : ℝ) * starDiscrepancy (fun j : Fin (m + n) ↦ Int.fract (x + j * α)) ≤
      m * starDiscrepancy (fun j : Fin m ↦ Int.fract (x + j * α)) +
        n * starDiscrepancy (fun j : Fin n ↦ Int.fract (x + m * α + j * α)) := by
  let f : Fin (m + n) → ℝ := fun j ↦ Int.fract (x + j * α)
  have h := add_mul_starDiscrepancy_append_le (fun j ↦ f (Fin.castAdd n j))
    (fun j ↦ f (Fin.natAdd m j))
  rw [Fin.append_castAdd_natAdd] at h
  simpa [f, add_mul, add_assoc] using h

/-- If the orbit segment has length `∑ bₖ qₖ`, for any finitely supported string of natural
numbers `bₖ`, then it splits into `bₖ` blocks of length `qₖ` for each `k`, and its size-weighted
star discrepancy is at most the sum of the bounds `1 + qₖ / qₖ₊₁` for the blocks. -/
theorem _root_.Real.weight_mul_starDiscrepancy_fract_le (α x : ℝ) (b : ℕ →₀ ℕ) :
    (Finsupp.weight α.convDen b : ℝ) * starDiscrepancy
        (fun j : Fin (Finsupp.weight α.convDen b) ↦ Int.fract (x + j * α)) ≤
      b.sum fun k d ↦ d * (1 + (α.convDen k : ℝ) / α.convDen (k + 1)) := by
  induction b using Finsupp.induction_linear generalizing x with
  | zero => simp
  | add b c hb hc =>
    rw [map_add, Finsupp.sum_add_index' (by simp) (fun k d e ↦ by push_cast; ring)]
    exact (α.add_mul_starDiscrepancy_fract_add_mul_le x _ _).trans (add_le_add (hb x) (hc _))
  | single k d =>
    rw [Finsupp.weight_single, smul_eq_mul, Finsupp.sum_single_index (by simp)]
    induction d generalizing x with
    | zero => simp
    | succ d ih =>
      rw [add_one_mul, Nat.cast_succ, add_one_mul]
      exact (α.add_mul_starDiscrepancy_fract_add_mul_le x _ _).trans
        (add_le_add (ih x) (α.convDen_mul_starDiscrepancy_block_le k _))

/-! ### Bounds by Ostrowski digits and partial quotients -/

/-- **The digit bound for the discrepancy of a rotation.** If `b` is the Ostrowski
representation of `N ≥ 1` in the convergent denominators of `α`, then `N` consecutive points of
the orbit have size-weighted star discrepancy less than the sum of `b k + 1` over the nonzero
digits. The starting point is arbitrary, and `α` may be rational. -/
theorem natCast_mul_starDiscrepancy_fract_lt {α : ℝ} {b : ℕ →₀ ℕ} (hb : IsOstrowskiRep α b)
    {N : ℕ} (hN : 0 < N) (hbN : Finsupp.weight α.convDen b = N) (x : ℝ) :
    N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * α)) <
      ∑ k ∈ b.support, (b k + 1 : ℝ) := by
  subst hbN
  have hne : b.support.Nonempty := Finsupp.support_nonempty_iff.mpr (ne_zero_of_map hN.ne')
  refine (α.weight_mul_starDiscrepancy_fract_le x b).trans_lt (sum_lt_sum_of_nonempty hne ?_)
  intro k _
  have hlt : (b k * α.convDen k : ℝ) < α.convDen (k + 1) := mod_cast hb.apply_mul_convDen_lt k
  simp only [mul_one_add, ← mul_div_assoc]
  gcongr
  exact (div_lt_one (α.cast_convDen_pos (k + 1))).mpr hlt

/-- If all partial quotients of an irrational number `α` are at most `K`, then `N ≥ 1`
consecutive orbit points of the rotation by `α` have size-weighted star discrepancy less than
`Nat.boundedQuotientConst K * log (N + 1)`. -/
theorem _root_.Irrational.natCast_mul_starDiscrepancy_fract_lt_of_partQuot_le {α : ℝ}
    (hα : Irrational α) {K : ℕ} (hK : ∀ k, α.partQuot k ≤ K) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * α)) <
      K.boundedQuotientConst * Real.log (N + 1) := by
  obtain ⟨b, ⟨hb, hbN⟩, -⟩ := existsUnique_isOstrowskiRep hα N
  refine (natCast_mul_starDiscrepancy_fract_lt hb hN hbN x).trans_le ?_
  simpa only [hbN] using hb.sum_support_le_boundedQuotientConst_mul_log
    fun k ↦ (hb.apply_le_partQuot k).trans (hK k)

/-- If the averages of the partial quotients of an irrational number `α` are bounded, then the
star discrepancy of `N` consecutive orbit points of the rotation by `α` is `O(log N / N)`,
uniformly in the starting point. -/
theorem _root_.Irrational.exists_natCast_mul_starDiscrepancy_fract_le_log {α : ℝ}
    (hα : Irrational α) (h : ∃ C : ℝ, ∀ m : ℕ, (∑ k ∈ range m, α.partQuot k : ℝ) ≤ C * m) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∀ x : ℝ,
      N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * α)) ≤ C * Real.log N := by
  obtain ⟨C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    simpa using (sum_nonneg fun k _ ↦ Nat.cast_nonneg (α.partQuot k)).trans (hC 1)
  have hφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C * (1 / Real.log Real.goldenRatio + 2 / Real.log 2), fun N hN x ↦ ?_⟩
  obtain ⟨b, ⟨hb, hbN⟩, -⟩ := existsUnique_isOstrowskiRep hα N
  have hne : b.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (ne_zero_of_map (hbN.trans_ne (by omega)))
  -- The leading index `l` of `N` satisfies `φ ^ (l - 1) ≤ q_l ≤ N`.
  let l := b.support.max' hne
  have hl : α.convDen l ≤ N := hbN ▸
    Finsupp.le_weight_of_ne_zero' _ (Finsupp.mem_support_iff.mp (b.support.max'_mem hne))
  have hs : b.support ⊆ range (l + 1) := fun k hk ↦
    mem_range_succ_iff.mpr (b.support.le_max' k hk)
  have hlog : l * Real.log Real.goldenRatio ≤ Real.log Real.goldenRatio + Real.log N := by
    rw [← Real.log_pow, ← Real.log_mul Real.goldenRatio_ne_zero (by positivity)]
    refine Real.log_le_log (pow_pos Real.goldenRatio_pos l)
      ((α.goldenRatio_pow_le_mul_convDen (.inr (hα.not_of_terminatedAt _))).trans ?_)
    gcongr
  have hindex : (l + 1 : ℝ) ≤
      (1 / Real.log Real.goldenRatio + 2 / Real.log 2) * Real.log N := by
    have h1 : (l : ℝ) ≤ 1 + Real.log N / Real.log Real.goldenRatio := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hφ]
      linarith
    have h2 : 2 ≤ 2 / Real.log 2 * Real.log N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      gcongr
      exact_mod_cast hN
    rw [add_mul, one_div_mul_eq_div]
    linarith
  calc N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * α))
      ≤ ∑ k ∈ b.support, (b k + 1 : ℝ) :=
        (natCast_mul_starDiscrepancy_fract_lt hb (by omega) hbN x).le
    _ ≤ ∑ k ∈ range (l + 1), (α.partQuot k : ℝ) := by
        exact_mod_cast hb.sum_support_le_sum_partQuot hα hs
    _ ≤ C * (l + 1 : ℝ) := by exact_mod_cast hC (l + 1)
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-- The golden rotation is a low-discrepancy sequence with an explicit constant: `N ≥ 1`
consecutive orbit points have size-weighted star discrepancy less than
`2 / log 2 * log (N + 1)`. -/
theorem natCast_mul_starDiscrepancy_fract_goldenRatio_lt {N : ℕ} (hN : 0 < N) (x : ℝ) :
    N * starDiscrepancy (fun j : Fin N ↦ Int.fract (x + j * Real.goldenRatio)) <
      2 / Real.log 2 * Real.log (N + 1) := by
  rw [← Nat.boundedQuotientConst_of_le_three (K := 1) (by norm_num)]
  exact Real.goldenRatio_irrational.natCast_mul_starDiscrepancy_fract_lt_of_partQuot_le
    (fun k ↦ (Real.partQuot_goldenRatio k).le) hN x

end TauCeti
