/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Data.Multiset.Sort

/-!
# Top-weight sums of a multiset of weights

Let `s : Multiset ℤ` be the weights, listed with multiplicity, of a filtration on a vector space
(for instance the adjoint Hodge numbers `h^a = count a s` of a filtration on a Lie algebra), and let
`D = card s`. List the weights in nonincreasing order `w₀ ≥ w₁ ≥ ⋯ ≥ w_{D-1}`. The *top-weight sum*
`T = Multiset.topWeightSum s` is the function `ℝ → ℝ` whose value at an integer `0 ≤ m ≤ D` is the
sum `w₀ + ⋯ + w_{m-1}` of the `m` largest weights, interpolated linearly in between:
`T(x) = w₀ + ⋯ + w_{⌊x⌋-1} + (x - ⌊x⌋) w_{⌊x⌋}` for `0 ≤ x ≤ D`. It is extended by `0` on
`x ≤ 0` and by the total `s.sum` on `x ≥ D`.

Numerical criteria for the non-density of integral points (Lawrence–Venkatesh, Lawrence–Sawin)
compare `T` at small arguments with the sum `B = ∑_{a > 0} a h^a` of the positive weights; the
proofs use that `T` is continuous, strictly increasing up to `A = #{a ∈ s | 0 < a}` with
`T(A) = B`, and constant equal to `B` between `A` and `A + h^0`.

The definition is the sum `∑ⱼ wⱼ · clamp(x - j)`, where `clamp(y) = max 0 (min 1 y)` is the
ramp from `0` to `1` on `[0, 1]`; this makes continuity evident and agrees with the formula above
on `[0, D]` (`Multiset.topWeightSum_eq_sum_take_floor_add`). At integer arguments `T(m)` is the
largest sum of `m` of the weights, the multiset counterpart of the largest subset sum
`TauCeti.maxSubsetSum` of a vector indexed by a finite type.

## Main definitions

* `Multiset.topWeightSum s x`: the top-weight sum `T(x)` of the weights `s`.

## Main results

* `Multiset.topWeightSum_natCast`: `T(m)` is the sum of the first `m` weights in nonincreasing
  order; `Multiset.sum_le_topWeightSum_natCast` and `Multiset.exists_le_sum_eq_topWeightSum`
  identify it with the largest sum of a submultiset of `m` weights.
* `Multiset.topWeightSum_natCast_add` and `Multiset.topWeightSum_eq_sum_take_floor_add`: `T` is
  affine with slope `w_m` on `[m, m + 1]`.
* `Multiset.topWeightSum_of_nonpos`, `Multiset.topWeightSum_of_card_le`,
  `Multiset.topWeightSum_card`: `T = 0` on `x ≤ 0` and `T = s.sum` on `x ≥ D`.
* `Multiset.continuous_topWeightSum`: `T` is continuous.
* `Multiset.monotoneOn_topWeightSum`: `T` is monotone up to the number `A + h^0` of nonnegative
  weights.
* `Multiset.strictMonoOn_topWeightSum`: `T` is strictly increasing on `[0, A]`, where `A` is the
  number of positive weights.
* `Multiset.topWeightSum_countP_pos` and `Multiset.topWeightSum_countP_nonneg`:
  `T(A) = T(A + h^0) = B`, the sum of the positive weights.
* `Multiset.topWeightSum_nsmul`: repeating every weight `d` times rescales `T`:
  `T_{d • s}(d x) = d T_s(x)`.
* `Multiset.topWeightSum_cons_of_forall_le` and `Multiset.topWeightSum_add_of_forall_le`: adding
  weights above all the others.

## References

* Brian Lawrence and Will Sawin, *The Shafarevich conjecture for hypersurfaces in abelian
  varieties*, arXiv:2004.09046, Definitions 5.44 and 5.45.
* Brian Lawrence and Akshay Venkatesh, *Diophantine problems and p-adic period mappings*,
  Invent. Math. 221 (2020), §10.1, (10.2) and (10.3).
-/

public section

namespace Multiset

/-! ### The ramp function and sums of ramps over a list -/

section Ramp

/-- The ramp `max 0 (min 1 y)` vanishes for `y ≤ 0`. -/
private theorem ramp_of_nonpos {y : ℝ} (hy : y ≤ 0) : max 0 (min 1 y) = 0 :=
  max_eq_left (min_le_of_right_le hy)

/-- The ramp `max 0 (min 1 y)` is `1` for `1 ≤ y`. -/
private theorem ramp_of_one_le {y : ℝ} (hy : 1 ≤ y) : max 0 (min 1 y) = 1 := by
  rw [min_eq_left hy, max_eq_right zero_le_one]

/-- The ramp `max 0 (min 1 y)` is `y` on `[0, 1]`. -/
private theorem ramp_of_mem {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ 1) : max 0 (min 1 y) = y := by
  rw [min_eq_right h₁, max_eq_right h₀]

private theorem ramp_mono : Monotone fun y : ℝ ↦ max 0 (min 1 y) :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)

/-- The sum `∑ⱼ lⱼ · max 0 (min 1 (x - j))` over the entries of a list. -/
private noncomputable def rampSum (l : List ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range l.length, (l.getD j 0 : ℝ) * max 0 (min 1 (x - j))

private theorem rampSum_nil (x : ℝ) : rampSum [] x = 0 := by
  simp [rampSum]

private theorem rampSum_cons (a : ℤ) (l : List ℤ) (x : ℝ) :
    rampSum (a :: l) x = a * max 0 (min 1 x) + rampSum l (x - 1) := by
  simp only [rampSum, List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
    List.getD_cons_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_sub, add_comm (1 : ℝ)]

private theorem rampSum_of_nonpos (l : List ℤ) {x : ℝ} (hx : x ≤ 0) : rampSum l x = 0 := by
  induction l generalizing x with
  | nil => exact rampSum_nil x
  | cons a l ih => rw [rampSum_cons, ramp_of_nonpos hx, ih (by linarith)]; simp

private theorem rampSum_of_length_le (l : List ℤ) {x : ℝ} (hx : (l.length : ℝ) ≤ x) :
    rampSum l x = l.sum := by
  induction l generalizing x with
  | nil => simp [rampSum_nil]
  | cons a l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hx
    have h₀ : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    rw [rampSum_cons, ramp_of_one_le (by linarith [h₀]), ih (by linarith), List.sum_cons]
    push_cast
    ring

private theorem rampSum_natCast (l : List ℤ) (m : ℕ) : rampSum l m = (l.take m).sum := by
  induction l generalizing m with
  | nil => simp [rampSum_nil]
  | cons a l ih =>
    cases m with
    | zero => simpa using rampSum_of_nonpos (a :: l) le_rfl
    | succ m =>
      rw [rampSum_cons, ramp_of_one_le (by simp), List.take_succ_cons, List.sum_cons]
      push_cast
      rw [add_sub_cancel_right, ih]
      ring

private theorem rampSum_natCast_add (l : List ℤ) (m : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    rampSum l (m + t) = (l.take m).sum + t * l.getD m 0 := by
  induction l generalizing m with
  | nil => simp [rampSum_nil]
  | cons a l ih =>
    cases m with
    | zero =>
      rw [rampSum_cons, Nat.cast_zero, zero_add, ramp_of_mem ht₀ ht₁,
        rampSum_of_nonpos l (by linarith)]
      simp [mul_comm]
    | succ m =>
      have h₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [rampSum_cons, ramp_of_one_le (by push_cast; linarith [h₀]), List.take_succ_cons,
        List.getD_cons_succ, List.sum_cons]
      push_cast
      rw [show (m : ℝ) + 1 + t - 1 = m + t by ring, ih]
      ring

private theorem rampSum_append (l₁ l₂ : List ℤ) (x : ℝ) :
    rampSum (l₁ ++ l₂) x = rampSum l₁ x + rampSum l₂ (x - l₁.length) := by
  induction l₁ generalizing x with
  | nil => simp [rampSum_nil]
  | cons a l ih =>
    rw [List.cons_append, rampSum_cons, rampSum_cons, ih, List.length_cons, Nat.cast_succ,
      sub_sub, add_comm (1 : ℝ), add_assoc]

/-- The ramps `clamp(y - k)` for `k < d` add up to the ramp from `0` to `d` on `[0, d]`. -/
private theorem ramp_add_clamp (d : ℕ) (y : ℝ) :
    max 0 (min 1 y) + max 0 (min (d : ℝ) (y - 1)) = max 0 (min ((d : ℝ) + 1) y) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [max_def, min_def]
  split_ifs <;> linarith [hd]

private theorem rampSum_replicate (d : ℕ) (a : ℤ) (y : ℝ) :
    rampSum (List.replicate d a) y = a * max 0 (min (d : ℝ) y) := by
  induction d generalizing y with
  | zero => simp [rampSum_nil]
  | succ d ih =>
    rw [List.replicate_succ, rampSum_cons, ih, ← mul_add, ramp_add_clamp, Nat.cast_succ]

private theorem rampSum_flatMap_replicate (d : ℕ) (l : List ℤ) (x : ℝ) :
    rampSum (l.flatMap (List.replicate d)) (d * x) = d * rampSum l x := by
  induction l generalizing x with
  | nil => simp [rampSum_nil]
  | cons a l ih =>
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [List.flatMap_cons, rampSum_append, rampSum_replicate, List.length_replicate,
      show (d : ℝ) * x - d = d * (x - 1) by ring, ih, rampSum_cons,
      show min (d : ℝ) (d * x) = d * min 1 x by rw [mul_min_of_nonneg _ _ hd, mul_one],
      show max (0 : ℝ) (d * min 1 x) = d * max 0 (min 1 x) by
        rw [mul_max_of_nonneg _ _ hd, mul_zero]]
    ring

/-- Every entry of a nonincreasing list is at most its head. -/
private theorem le_head_of_mem {a b : ℤ} {l : List ℤ} (hl : (a :: l).Pairwise (· ≥ ·))
    (hb : b ∈ a :: l) : b ≤ a := by
  rcases List.mem_cons.1 hb with rfl | hb
  · exact le_rfl
  · exact List.rel_of_pairwise_cons hl hb

private theorem monotoneOn_rampSum {l : List ℤ} (hl : l.Pairwise (· ≥ ·)) :
    MonotoneOn (rampSum l) (Set.Iic (l.countP (0 ≤ ·) : ℝ)) := by
  induction l with
  | nil => intro x _ y _ _; simp [rampSum_nil]
  | cons a l ih =>
    by_cases ha : 0 ≤ a
    · rw [List.countP_cons_of_pos (by simpa using ha), Nat.cast_succ]
      intro x hx y hy hxy
      rw [Set.mem_Iic] at hx hy
      rw [rampSum_cons, rampSum_cons]
      gcongr ?_ + ?_
      · exact mul_le_mul_of_nonneg_left (ramp_mono hxy) (by exact_mod_cast ha)
      · exact ih hl.of_cons (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 (by linarith))
          (by linarith)
    · -- All the entries are negative, so the sum vanishes on `Iic 0`.
      have h0 : (a :: l).countP (0 ≤ ·) = 0 := List.countP_eq_zero.2 fun b hb ↦ by
        simpa using (le_head_of_mem hl hb).trans_lt (not_le.1 ha)
      rw [h0, Nat.cast_zero]
      intro x hx y hy _
      rw [rampSum_of_nonpos _ hx, rampSum_of_nonpos _ hy]

private theorem strictMonoOn_rampSum {l : List ℤ} (hl : l.Pairwise (· ≥ ·)) :
    StrictMonoOn (rampSum l) (Set.Icc 0 (l.countP (0 < ·) : ℝ)) := by
  induction l with
  | nil =>
    intro x hx y hy hxy
    simp only [List.countP_nil, Nat.cast_zero, Set.mem_Icc] at hx hy
    linarith [hx.1, hy.2]
  | cons a l ih =>
    by_cases ha : 0 < a
    · rw [List.countP_cons_of_pos (by simpa using ha), Nat.cast_succ]
      intro x hx y hy hxy
      rw [Set.mem_Icc] at hx hy
      rw [rampSum_cons, rampSum_cons]
      rcases lt_or_ge x 1 with hx1 | hx1
      · -- The first ramp is strictly increasing on `[0, 1]`, the rest is monotone.
        have hlt : max 0 (min 1 x) < max 0 (min 1 y) := by
          rw [ramp_of_mem hx.1 hx1.le]
          exact lt_max_of_lt_right (lt_min hx1 hxy)
        have hle : (l.countP (0 < ·) : ℝ) ≤ l.countP (0 ≤ ·) := by
          exact_mod_cast List.countP_mono_left fun b _ hb ↦ by simpa using (of_decide_eq_true hb).le
        exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by exact_mod_cast ha))
          (monotoneOn_rampSum hl.of_cons (Set.mem_Iic.2 (by linarith))
            (Set.mem_Iic.2 (by linarith)) (by linarith))
      · -- Both arguments lie past the first ramp, which is constant there.
        rw [ramp_of_one_le hx1, ramp_of_one_le (by linarith)]
        exact add_lt_add_right (ih hl.of_cons ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩ (by linarith)) _
    · -- No entry is positive, so the interval is `{0}`.
      have h0 : (a :: l).countP (0 < ·) = 0 := List.countP_eq_zero.2 fun b hb ↦ by
        simpa using (le_head_of_mem hl hb).trans (not_lt.1 ha)
      rw [h0, Nat.cast_zero]
      intro x hx y hy hxy
      rw [Set.mem_Icc] at hx hy
      linarith [hx.1, hy.2]

/-- If the head of a nonincreasing list is not positive, no entry is. -/
private theorem filter_pos_eq_nil {a : ℤ} {l : List ℤ} (hl : (a :: l).Pairwise (· ≥ ·))
    (ha : a ≤ 0) : (a :: l).filter (0 < ·) = [] :=
  List.filter_eq_nil_iff.2 fun b hb ↦ by simpa using (le_head_of_mem hl hb).trans ha

private theorem rampSum_countP_pos {l : List ℤ} (hl : l.Pairwise (· ≥ ·)) :
    rampSum l (l.countP (0 < ·)) = (l.filter (0 < ·)).sum := by
  induction l with
  | nil => simp [rampSum_nil]
  | cons a l ih =>
    by_cases ha : 0 < a
    · rw [List.countP_cons_of_pos (by simpa using ha), List.filter_cons_of_pos (by simpa using ha),
        rampSum_cons, Nat.cast_succ, add_sub_cancel_right, ramp_of_one_le (by simp),
        ih hl.of_cons, List.sum_cons]
      push_cast
      ring
    · have hnil := filter_pos_eq_nil hl (not_lt.1 ha)
      rw [hnil, List.countP_eq_length_filter, hnil, List.length_nil, Nat.cast_zero,
        rampSum_of_nonpos _ le_rfl, List.sum_nil, Int.cast_zero]

private theorem rampSum_countP_nonneg {l : List ℤ} (hl : l.Pairwise (· ≥ ·)) :
    rampSum l (l.countP (0 ≤ ·)) = (l.filter (0 < ·)).sum := by
  induction l with
  | nil => simp [rampSum_nil]
  | cons a l ih =>
    by_cases ha : 0 ≤ a
    · rw [List.countP_cons_of_pos (by simpa using ha), rampSum_cons, Nat.cast_succ,
        add_sub_cancel_right, ramp_of_one_le (by simp), ih hl.of_cons]
      rcases ha.lt_or_eq with ha | rfl
      · rw [List.filter_cons_of_pos (by simpa using ha), List.sum_cons]
        push_cast
        ring
      · rw [List.filter_cons_of_neg (by simp)]
        simp
    · -- All the entries are negative.
      have h0 : (a :: l).countP (0 ≤ ·) = 0 := List.countP_eq_zero.2 fun b hb ↦ by
        simpa using (le_head_of_mem hl hb).trans_lt (not_le.1 ha)
      rw [filter_pos_eq_nil hl (not_le.1 ha).le, h0, Nat.cast_zero, rampSum_of_nonpos _ le_rfl,
        List.sum_nil, Int.cast_zero]

/-- Along a nonincreasing list `l`, a submultiset of `k` entries sums to at most the first `k`
entries. -/
private theorem sum_le_sum_take {l : List ℤ} (hl : l.Pairwise (· ≥ ·)) {t : Multiset ℤ}
    (ht : t ≤ l) : t.sum ≤ (l.take (card t)).sum := by
  induction l generalizing t with
  | nil => simp [le_zero.1 ht]
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [← cons_coe] at ht
    by_cases ha : a ∈ t
    · -- The largest entry `a` is used: remove it from both sides.
      have ht' : t.erase a ≤ l := by simpa using erase_le_erase a ht
      rw [← cons_erase ha, sum_cons, card_cons, List.take_succ_cons, List.sum_cons]
      exact add_le_add le_rfl (ih hl.2 ht')
    · -- Otherwise any entry `b` of `t` is at most `a`, which takes its place.
      rw [le_cons_of_notMem ha] at ht
      rcases empty_or_exists_mem t with rfl | ⟨b, hb⟩
      · simp
      have ht' : t.erase b ≤ l := (erase_le b t).trans ht
      rw [← cons_erase hb, sum_cons, card_cons, List.take_succ_cons, List.sum_cons]
      exact add_le_add (hl.1 b (mem_coe.1 (mem_of_le ht hb))) (ih hl.2 ht')

end Ramp

/-! ### The top-weight sum -/

variable (s t : Multiset ℤ) (x : ℝ)

/-- The **top-weight sum** of a multiset of integer weights `s`. If `w₀ ≥ w₁ ≥ ⋯` lists `s` in
nonincreasing order, it is the continuous piecewise linear function
`T(x) = ∑ⱼ wⱼ · max 0 (min 1 (x - j))`: at an integer `0 ≤ m ≤ card s` it is the sum of the `m`
largest weights, it is affine on each interval `[m, m + 1]`, it vanishes for `x ≤ 0`, and it equals
`s.sum` for `x ≥ card s`. -/
noncomputable def topWeightSum (s : Multiset ℤ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (card s), ((s.sort (· ≥ ·)).getD j 0 : ℝ) * max 0 (min 1 (x - j))

theorem topWeightSum_def :
    s.topWeightSum x =
      ∑ j ∈ Finset.range (card s), ((s.sort (· ≥ ·)).getD j 0 : ℝ) * max 0 (min 1 (x - j)) :=
  (rfl)

private theorem topWeightSum_eq_rampSum : s.topWeightSum x = rampSum (s.sort (· ≥ ·)) x := by
  rw [topWeightSum_def, rampSum, length_sort]

/-- Counting with a predicate on a multiset is counting along its sorted list. -/
private theorem countP_eq_countP_sort (p : ℤ → Prop) [DecidablePred p] :
    countP p s = (s.sort (· ≥ ·)).countP (p ·) := by
  conv_lhs => rw [← sort_eq s (· ≥ ·)]
  rw [coe_countP]

/-- The positive weights of a multiset are those of its sorted list. -/
private theorem sum_filter_eq_sum_filter_sort (p : ℤ → Prop) [DecidablePred p] :
    (s.filter p).sum = ((s.sort (· ≥ ·)).filter (p ·)).sum := by
  conv_lhs => rw [← sort_eq s (· ≥ ·)]
  rw [filter_coe, sum_coe]

/-- The top-weight sum of no weights is zero. -/
@[simp]
theorem topWeightSum_zero : topWeightSum 0 = 0 := by
  ext x
  simp [topWeightSum_def]

/-- The top-weight sum vanishes for `x ≤ 0`. -/
theorem topWeightSum_of_nonpos {x : ℝ} (hx : x ≤ 0) : s.topWeightSum x = 0 := by
  rw [topWeightSum_eq_rampSum, rampSum_of_nonpos _ hx]

/-- The top-weight sum vanishes at `0`. -/
@[simp]
theorem topWeightSum_apply_zero : s.topWeightSum 0 = 0 :=
  s.topWeightSum_of_nonpos le_rfl

/-- The top-weight sum is the total weight for `x ≥ card s`. -/
theorem topWeightSum_of_card_le {x : ℝ} (hx : (card s : ℝ) ≤ x) : s.topWeightSum x = s.sum := by
  rw [topWeightSum_eq_rampSum, rampSum_of_length_le _ (by rwa [length_sort]),
    ← sum_coe, sort_eq]

/-- The top-weight sum at `card s` is the sum of all the weights. -/
@[simp]
theorem topWeightSum_card : s.topWeightSum (card s) = s.sum :=
  s.topWeightSum_of_card_le le_rfl

/-- At a natural number `m`, the top-weight sum is the sum of the first `m` weights in
nonincreasing order, that is, of the `m` largest weights. -/
theorem topWeightSum_natCast (m : ℕ) :
    s.topWeightSum m = ((s.sort (· ≥ ·)).take m).sum := by
  rw [topWeightSum_eq_rampSum, rampSum_natCast]

/-- Every sum of a submultiset `t` of the weights is at most the top-weight sum at `card t`. -/
theorem sum_le_topWeightSum_natCast {t : Multiset ℤ} (ht : t ≤ s) :
    (t.sum : ℝ) ≤ s.topWeightSum (card t) := by
  rw [topWeightSum_natCast]
  exact_mod_cast sum_le_sum_take (pairwise_sort s (· ≥ ·)) (by rwa [sort_eq])

/-- For `m ≤ card s`, the top-weight sum at `m` is the sum of a submultiset of `m` weights. With
`Multiset.sum_le_topWeightSum_natCast`, it is the largest sum of `m` of the weights. -/
theorem exists_le_sum_eq_topWeightSum {m : ℕ} (hm : m ≤ card s) :
    ∃ t ≤ s, card t = m ∧ (t.sum : ℝ) = s.topWeightSum m := by
  refine ⟨((s.sort (· ≥ ·)).take m : List ℤ), ?_, ?_, ?_⟩
  · conv_rhs => rw [← sort_eq s (· ≥ ·)]
    exact coe_le.2 (List.take_sublist _ _).subperm
  · simpa [length_sort] using hm
  · rw [topWeightSum_natCast, sum_coe]

/-- On `[m, m + 1]` the top-weight sum is affine, with slope the weight `w_m` in position `m` of
the nonincreasing list of weights (and slope `0` past the last weight). -/
theorem topWeightSum_natCast_add (m : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    s.topWeightSum (m + t) = s.topWeightSum m + t * (s.sort (· ≥ ·)).getD m 0 := by
  rw [topWeightSum_eq_rampSum, rampSum_natCast_add _ _ ht₀ ht₁, topWeightSum_natCast]

/-- The top-weight sum at `x ≥ 0` is the sum of the `⌊x⌋` largest weights plus the fractional
part of `x` times the next weight: `T(x) = w₀ + ⋯ + w_{⌊x⌋-1} + (x - ⌊x⌋) w_{⌊x⌋}`. -/
theorem topWeightSum_eq_sum_take_floor_add {x : ℝ} (hx : 0 ≤ x) :
    s.topWeightSum x = ((s.sort (· ≥ ·)).take ⌊x⌋₊).sum +
      (x - ⌊x⌋₊) * (s.sort (· ≥ ·)).getD ⌊x⌋₊ 0 := by
  have h := s.topWeightSum_natCast_add ⌊x⌋₊ (t := x - ⌊x⌋₊) (sub_nonneg.2 (Nat.floor_le hx))
    (by linarith [Nat.lt_floor_add_one x])
  rwa [add_sub_cancel, topWeightSum_natCast] at h

/-- The top-weight sum is continuous. -/
theorem continuous_topWeightSum : Continuous s.topWeightSum := by
  have : s.topWeightSum = fun x : ℝ ↦
      ∑ j ∈ Finset.range (card s), ((s.sort (· ≥ ·)).getD j 0 : ℝ) * max 0 (min 1 (x - j)) :=
    funext (topWeightSum_def s)
  rw [this]
  fun_prop

/-- The top-weight sum is monotone up to the number of nonnegative weights, the sum `A + h^0` of
the number `A` of positive weights and the multiplicity `h^0` of the weight `0`. -/
theorem monotoneOn_topWeightSum :
    MonotoneOn s.topWeightSum (Set.Iic (countP (0 ≤ ·) s : ℝ)) := by
  have h := monotoneOn_rampSum (pairwise_sort s (· ≥ ·))
  rw [countP_eq_countP_sort]
  intro x hx y hy hxy
  rw [topWeightSum_eq_rampSum, topWeightSum_eq_rampSum]
  exact h hx hy hxy

/-- The top-weight sum is strictly increasing on `[0, A]`, where `A` is the number of positive
weights. -/
theorem strictMonoOn_topWeightSum :
    StrictMonoOn s.topWeightSum (Set.Icc 0 (countP (0 < ·) s : ℝ)) := by
  have h := strictMonoOn_rampSum (pairwise_sort s (· ≥ ·))
  rw [countP_eq_countP_sort]
  intro x hx y hy hxy
  rw [topWeightSum_eq_rampSum, topWeightSum_eq_rampSum]
  exact h hx hy hxy

/-- At the number `A` of positive weights, the top-weight sum is the sum `B` of the positive
weights. -/
theorem topWeightSum_countP_pos : s.topWeightSum (countP (0 < ·) s) = (s.filter (0 < ·)).sum := by
  rw [topWeightSum_eq_rampSum, countP_eq_countP_sort, sum_filter_eq_sum_filter_sort,
    rampSum_countP_pos (pairwise_sort s (· ≥ ·))]

/-- At the number `A + h^0` of nonnegative weights, the top-weight sum is still the sum `B` of
the positive weights. -/
theorem topWeightSum_countP_nonneg :
    s.topWeightSum (countP (0 ≤ ·) s) = (s.filter (0 < ·)).sum := by
  rw [topWeightSum_eq_rampSum, countP_eq_countP_sort, sum_filter_eq_sum_filter_sort,
    rampSum_countP_nonneg (pairwise_sort s (· ≥ ·))]

/-- Adding a weight `a` at least as large as all the others: the top-weight sum of `a ::ₘ s` is
`a` times the ramp on `[0, 1]` plus the top-weight sum of `s` shifted by one. -/
theorem topWeightSum_cons_of_forall_le {a : ℤ} (h : ∀ b ∈ s, b ≤ a) :
    (a ::ₘ s).topWeightSum x = a * max 0 (min 1 x) + s.topWeightSum (x - 1) := by
  rw [topWeightSum_eq_rampSum, sort_cons _ _ _ h, rampSum_cons, topWeightSum_eq_rampSum]

/-- If every weight of `t` is at most every weight of `s`, the top-weight sum of `s + t` is that of
`s` plus that of `t` shifted by `card s`. -/
theorem topWeightSum_add_of_forall_le (h : ∀ a ∈ s, ∀ b ∈ t, b ≤ a) :
    (s + t).topWeightSum x = s.topWeightSum x + t.topWeightSum (x - card s) := by
  rw [topWeightSum_eq_rampSum, sort_add _ h, rampSum_append, length_sort, topWeightSum_eq_rampSum,
    topWeightSum_eq_rampSum]

/-- Repeating every weight `d` times rescales the top-weight sum: `T_{d • s}(d x) = d T_s(x)`.
This is how the top-weight sum of a restriction of scalars of degree `d` is computed. -/
theorem topWeightSum_nsmul (d : ℕ) :
    (d • s).topWeightSum (d * x) = d * s.topWeightSum x := by
  rw [topWeightSum_eq_rampSum, sort_nsmul, rampSum_flatMap_replicate, topWeightSum_eq_rampSum]

end Multiset
