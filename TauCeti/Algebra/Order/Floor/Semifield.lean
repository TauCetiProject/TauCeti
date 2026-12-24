/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Ceilings and floors of quotients by a step

For a step `τ > 0` in a linearly ordered division semiring, the multiples `n τ` of the step
lying in a half-open interval `[s, t)` are those with `n ∈ [⌈s / τ⌉₊, ⌈t / τ⌉₊)`. With ordered
subtraction and `s ≤ t`, there are strictly fewer than `(t - s) / τ + 1` of them. These are the
index counts of time discretizations with step `τ`. The counting bound also holds for `τ = 0`.

Dually, for `B > 0` and any natural degree bound `n`, multiplying `B < ⌊B⌋₊ + 1` by
`n / B < ⌊n / B⌋₊ + 1` gives `n < (⌊B⌋₊ + 1) * (⌊n / B⌋₊ + 1)`, and in particular
`n < (2 * ⌊B⌋₊ + 1) * (⌊n / B⌋₊ + 1)`. This includes `n = 0` and `B < 1`, and counts the available
jet conditions on an integer interval of radius `B`.
Rounding a dyadic rescaling down, `⌊a * 2 ^ k⌋₊ + 1 ≤ (⌊a⌋₊ + 1) * 2 ^ max k 0` for every
integer `k`, which bounds counts of points in dyadic dilates of a box.

A sequence in an ordered field, bounded by an endpoint and advancing by at least a fixed
positive amount unless its next value reaches the endpoint, attains that endpoint within
an explicit ceiling bound.

For closed intervals `[0, W]` subdivided into `n > 0` equal cells of step `W / n`, clamping the
floor index `⌊x / (W / n)⌋₊` at `n - 1` keeps the right endpoint `W` inside the last cell while
preserving `[k * (W / n), (k + 1) * (W / n)]` for all `x ∈ [0, W]`. Similarly, `max 1 ⌈t⌉₊` gives
a positive cell count bounded by `t + 1` for `t ≥ 0`, and strictly below `t + 1` whenever `t > 0`.
In an ordered ring, the integers `a ≤ k ≤ ⌊y⌋₊` number at most `(y + 1 − a)⁺`, which bounds a sum
of terms at most `M ≥ 0` over them by `(y + 1 − a)⁺ M`. In an ordered semiring with ordered
subtraction, for `z ≤ y`, the natural numbers strictly between `⌊z⌋₊` and `⌈y⌉₊` number at most
`y - z + 1`.
In an ordered field, grouping `i < n` into blocks of length `H > 0` gives
`∑ i < n, ⌊i / H⌋ = H (q choose 2) + ρ q` for `n = H q + ρ`, so a bound
`c ∑ i < n, ⌊i / H⌋ ≤ n x` with `c > 0` forces `n < H (⌊2 x / c⌋₊ + 2)`. This counts the slopes
lying under a line above a block lower polygon.

## Main results

* `TauCeti.natFloor_natCast_add_inv_two`: `⌊N + 1/2⌋₊ = N`.
* `TauCeti.exists_le_eq_of_forall_lt_imp_eq_or_add_le`: a sequence bounded by `T` that advances
  by at least a fixed `m > 0` unless its next value equals `T` reaches `T` within
  `⌈(T - t 0) / m⌉₊` steps.
* `TauCeti.le_ceil_div_mul`: `t ≤ ⌈t / τ⌉₊ * τ` for `τ > 0`.
* `TauCeti.ceil_div_mul_lt_add`: `⌈t / τ⌉₊ * τ < t + τ` for `t ≥ 0` and `τ > 0`.
* `TauCeti.natCast_ceil_div_lt_mul_ceil_div`: `⌈t / b⌉₊ < (a / b + a / t) * ⌈t / a⌉₊` for positive
  `a`, `b` and `t`.
* `TauCeti.natCast_ceil_div_sub_ceil_div_lt`: `⌈t / τ⌉₊ - ⌈s / τ⌉₊ < (t - s) / τ + 1`.
* `TauCeti.mem_Ico_ceil_div_iff`: `n ∈ [⌈s / τ⌉₊, ⌈t / τ⌉₊)` if and only if `n τ ∈ [s, t)`.
* `TauCeti.exists_pos_nat_mul_bounds`: a positive multiple `N a` lies in `(t, t + a]`.
* `TauCeti.exists_eq_natCast_mul_of_pos`: a positive `t` is `N τ` for some `N : ℕ` and
  `0 < τ < 1`.
* `TauCeti.pairwiseDisjoint_Ico_ceil_div`: the index sets `[⌈sᵢ / τ⌉₊, ⌈tᵢ / τ⌉₊)` are pairwise
  disjoint whenever the intervals `(sᵢ, tᵢ]` are.
* `TauCeti.card_biUnion_Ico_ceil_div_le`: the union of these index sets over `k` intervals has at
  most `(∑ᵢ (tᵢ - sᵢ)) / τ + k` elements.
* `TauCeti.lt_floor_add_one_mul_floor_div_add_one`: `n < (⌊B⌋₊ + 1) * (⌊n / B⌋₊ + 1)` for `B > 0`.
* `TauCeti.lt_two_mul_floor_add_one_mul_floor_div_add_one`:
  `n < (2 * ⌊B⌋₊ + 1) * (⌊n / B⌋₊ + 1)` for `B > 0`.
* `TauCeti.floor_mul_two_zpow_add_one_le`: `⌊a * 2 ^ k⌋₊ + 1 ≤ (⌊a⌋₊ + 1) * 2 ^ max k 0` for
  `k : ℤ`.
* `TauCeti.mem_Icc_min_sub_one_natFloor_div`: for `0 < n`, every `x ∈ [0, W]` lies in
  the closed cell of step `W / n` indexed by `min (n - 1) ⌊x / (W / n)⌋₊`.
* `TauCeti.natCast_max_one_ceil_lt_add_one` and `TauCeti.natCast_max_one_ceil_le_add_one`:
  `max 1 ⌈t⌉₊ < t + 1` for `0 < t`, and `max 1 ⌈t⌉₊ ≤ t + 1` for `0 ≤ t`.
* `TauCeti.sum_Icc_floor_le_max_mul`: a sum of terms at most `M ≥ 0` over the integers
  `a ≤ k ≤ y` is at most `(y + 1 − a)⁺ M`, for `y ≥ 0`.
* `TauCeti.card_Ioo_floor_ceil_le`: the natural numbers strictly between `⌊z⌋₊` and `⌈y⌉₊`
  number at most `y - z + 1`, for `z ≤ y`.
* `TauCeti.lt_mul_floor_add_two_of_mul_sum_range_div_le`: if `c > 0` and
  `c ∑ i < n, ⌊i / H⌋ ≤ n x`, then `n < H (⌊2 x / c⌋₊ + 2)`.
* `TauCeti.natFloor_one_div_pos`: `0 < ⌊1 / δ⌋₊` for `0 < δ ≤ 1`.
* `TauCeti.natFloor_one_div_add_div_le`: `⌊1 / δ⌋₊ + (c / δ ^ 2) / ⌊1 / δ⌋₊ ≤ 2 / δ` for
  `0 < δ ≤ 1 / 2` and `c ≤ 8 / 9`.
-/

public section

namespace TauCeti

variable {K : Type*} [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
  {τ s t B : K}

/-- The natural floor of a half-integer: `⌊N + 1/2⌋₊ = N`. -/
@[simp]
theorem natFloor_natCast_add_inv_two (N : ℕ) : ⌊(N : K) + 2⁻¹⌋₊ = N := by
  rw [add_comm, Nat.floor_add_natCast (by positivity),
    Nat.floor_eq_zero.mpr (inv_lt_one_of_one_lt₀ one_lt_two), zero_add]

/-- For a positive step `τ`, `t ≤ ⌈t / τ⌉₊ * τ`. -/
theorem le_ceil_div_mul (hτ : 0 < τ) : t ≤ (⌈t / τ⌉₊ : K) * τ :=
  (div_le_iff₀ hτ).1 (Nat.le_ceil _)

/-- For `0 ≤ t` and a positive step `τ`, `⌈t / τ⌉₊ * τ < t + τ`. -/
theorem ceil_div_mul_lt_add (ht : 0 ≤ t) (hτ : 0 < τ) :
    (⌈t / τ⌉₊ : K) * τ < t + τ := by
  simpa [add_mul, div_mul_cancel₀ t hτ.ne'] using
    mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg ht hτ.le)) hτ

/-- For positive steps `a` and `b` and `t > 0`, the factor `a / b + a / t` compares the
two ceiling quotients. The term `a / t` accounts for rounding up by less than one. -/
theorem natCast_ceil_div_lt_mul_ceil_div {R : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] {a b t : R} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    (⌈t / b⌉₊ : R) < (a / b + a / t) * ⌈t / a⌉₊ := by
  calc
    _ < t / b + 1 := Nat.ceil_lt_add_one (by positivity)
    _ = (a / b + a / t) * (t / a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)

/-- For a nonnegative step `τ` and `s ≤ t`, the indices in `[⌈s / τ⌉₊, ⌈t / τ⌉₊)` number
strictly less than `(t - s) / τ + 1`. This holds for both ordinary and truncated subtraction. -/
theorem natCast_ceil_div_sub_ceil_div_lt [Sub K] [OrderedSub K] (hτ : 0 ≤ τ) (hst : s ≤ t) :
    ((⌈t / τ⌉₊ - ⌈s / τ⌉₊ : ℕ) : K) < (t - s) / τ + 1 := by
  -- For `t < 0` both ceilings vanish.
  rcases lt_or_ge t 0 with ht | ht
  · rw [Nat.ceil_eq_zero.2 (div_nonpos_of_nonpos_of_nonneg ht.le hτ), Nat.zero_sub,
      Nat.cast_zero]
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (le_tsub_of_add_le_left ((add_zero s).trans_le hst)) hτ) zero_lt_one
  have hle : ⌈s / τ⌉₊ ≤ ⌈t / τ⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right hst hτ)
  have hdiv : t / τ ≤ (t - s) / τ + s / τ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right le_tsub_add hτ
  apply (add_lt_add_iff_right (⌈s / τ⌉₊ : K)).mp
  calc
    ((⌈t / τ⌉₊ - ⌈s / τ⌉₊ : ℕ) : K) + ⌈s / τ⌉₊ = (⌈t / τ⌉₊ : K) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hle]
    _ < t / τ + 1 := Nat.ceil_lt_add_one (div_nonneg ht hτ)
    _ ≤ (t - s) / τ + s / τ + 1 := by gcongr
    _ ≤ (t - s) / τ + 1 + ⌈s / τ⌉₊ := by
      rw [add_right_comm]
      gcongr
      exact Nat.le_ceil _

/-- For a step `τ > 0`, an index `n` lies in `[⌈s / τ⌉₊, ⌈t / τ⌉₊)` exactly when the multiple
`n τ` lies in `[s, t)`. -/
theorem mem_Ico_ceil_div_iff (hτ : 0 < τ) {n : ℕ} :
    n ∈ Finset.Ico ⌈s / τ⌉₊ ⌈t / τ⌉₊ ↔ n * τ ∈ Set.Ico s t := by
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, div_le_iff₀ hτ, lt_div_iff₀ hτ, Set.mem_Ico]

/-- For a step `τ > 0`, the index sets `[⌈sᵢ / τ⌉₊, ⌈tᵢ / τ⌉₊)` of the multiples of `τ` in
`[sᵢ, tᵢ)` are pairwise disjoint whenever the intervals `(sᵢ, tᵢ]` are. -/
theorem pairwiseDisjoint_Ico_ceil_div (hτ : 0 < τ) {ι : Type*} {s t : ι → K} {S : Set ι}
    (h : S.PairwiseDisjoint fun i ↦ Set.Ioc (s i) (t i)) :
    S.PairwiseDisjoint fun i ↦ Finset.Ico ⌈s i / τ⌉₊ ⌈t i / τ⌉₊ := by
  intro i hi j hj hij
  refine Finset.disjoint_left.2 fun n hni hnj ↦ ?_
  rw [mem_Ico_ceil_div_iff hτ] at hni hnj
  exact Set.disjoint_left.1 (h hi hj hij)
    ⟨lt_of_le_of_lt hni.1 (lt_min hni.2 hnj.2), min_le_left _ _⟩
    ⟨lt_of_le_of_lt hnj.1 (lt_min hni.2 hnj.2), min_le_right _ _⟩

/-- For `0 ≤ τ` and `sᵢ ≤ tᵢ` for `k` indices `i`, the union `⋃ᵢ [⌈sᵢ / τ⌉₊, ⌈tᵢ / τ⌉₊)` has at
most `(∑ᵢ (tᵢ - sᵢ)) / τ + k` elements. The intervals need not be disjoint. -/
theorem card_biUnion_Ico_ceil_div_le [Sub K] [OrderedSub K] (hτ : 0 ≤ τ)
    {ι : Type*} (I : Finset ι) {s t : ι → K} (hst : ∀ i ∈ I, s i ≤ t i) :
    ((I.biUnion fun i ↦ Finset.Ico ⌈s i / τ⌉₊ ⌈t i / τ⌉₊).card : K) ≤
      (∑ i ∈ I, (t i - s i)) / τ + I.card := by
  calc ((I.biUnion fun i ↦ Finset.Ico ⌈s i / τ⌉₊ ⌈t i / τ⌉₊).card : K)
      ≤ ((∑ i ∈ I, (Finset.Ico ⌈s i / τ⌉₊ ⌈t i / τ⌉₊).card : ℕ) : K) :=
        Nat.cast_le.2 Finset.card_biUnion_le
    _ = ∑ i ∈ I, ((⌈t i / τ⌉₊ - ⌈s i / τ⌉₊ : ℕ) : K) := by simp
    _ ≤ ∑ i ∈ I, ((t i - s i) / τ + 1) :=
        Finset.sum_le_sum fun i hi ↦ (natCast_ceil_div_sub_ceil_div_lt hτ (hst i hi)).le
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_div]; simp

/-- For `B > 0` and any `n : ℕ`, `(⌊B⌋₊ + 1) * (⌊n / B⌋₊ + 1)` strictly exceeds `n`, including
when `n = 0` or `B < 1`. -/
theorem lt_floor_add_one_mul_floor_div_add_one (hB : 0 < B) (n : ℕ) :
    n < (⌊B⌋₊ + 1) * (⌊(n : K) / B⌋₊ + 1) := by
  -- Multiply `n / B < ⌊n / B⌋₊ + 1` by `B < ⌊B⌋₊ + 1`; the left side is `n / B * B = n`.
  have h := mul_lt_mul'' (Nat.lt_floor_add_one ((n : K) / B)) (Nat.lt_floor_add_one B)
    (div_nonneg n.cast_nonneg hB.le) hB.le
  rw [div_mul_cancel₀ (n : K) hB.ne'] at h
  rw [Nat.mul_comm]
  exact_mod_cast h

/-- For `B > 0` and any `n : ℕ`, `(2 * ⌊B⌋₊ + 1) * (⌊n / B⌋₊ + 1)` strictly exceeds `n`: an
integer interval `[-⌊B⌋₊, ⌊B⌋₊]` with derivative orders up to `⌊n / B⌋₊` has more than `n`
point-order pairs, also when `n = 0` or `B < 1`. -/
theorem lt_two_mul_floor_add_one_mul_floor_div_add_one (hB : 0 < B) (n : ℕ) :
    n < (2 * ⌊B⌋₊ + 1) * (⌊(n : K) / B⌋₊ + 1) :=
  (lt_floor_add_one_mul_floor_div_add_one hB n).trans_le (Nat.mul_le_mul_right _ (by omega))

/-- Rounding `a * 2 ^ k` down and adding one costs at most the factor `2 ^ max k 0` over
`⌊a⌋₊ + 1`, for any `a` (the left side is `1` when `a ≤ 0`) and any integer `k`. -/
theorem floor_mul_two_zpow_add_one_le (a : K) (k : ℤ) :
    ⌊a * 2 ^ k⌋₊ + 1 ≤ (⌊a⌋₊ + 1) * 2 ^ k.toNat := by
  rcases lt_or_ge a 0 with ha | ha
  · -- for negative `a` the left side is `1`
    rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha.le (zpow_nonneg zero_le_two k)),
      zero_add]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h₁ : a * 2 ^ k ≤ a * 2 ^ k.toNat := by
    gcongr
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ one_le_two (Int.self_le_toNat k)
  have h₂ : a * 2 ^ k.toNat < (⌊a⌋₊ + 1) * 2 ^ k.toNat :=
    mul_lt_mul_of_pos_right (Nat.lt_floor_add_one a) (by positivity)
  have h₃ : ⌊a * 2 ^ k⌋₊ < (⌊a⌋₊ + 1) * 2 ^ k.toNat := by
    rw [Nat.floor_lt (mul_nonneg ha (zpow_nonneg zero_le_two k))]
    push_cast
    exact h₁.trans_lt h₂
  omega

/-- For a nonnegative `t` and positive `a`, some positive multiple `N a` lies in `(t, t + a]`. -/
theorem exists_pos_nat_mul_bounds {t a : K} (ht : 0 ≤ t) (ha : 0 < a) :
    ∃ N : ℕ, 1 ≤ N ∧ t < N * a ∧ N * a ≤ t + a := by
  have htdiv : 0 ≤ t / a := div_nonneg ht ha.le
  refine ⟨⌊t / a⌋₊ + 1, by omega, ?_, ?_⟩
  · have h := Nat.lt_floor_add_one (t / a)
    exact (div_lt_iff₀ ha).mp (by simpa only [Nat.cast_add, Nat.cast_one] using h)
  · push_cast
    rw [add_mul, one_mul]
    exact add_le_add_left ((le_div_iff₀ ha).mp (Nat.floor_le htdiv)) a

/-- A positive `t` is a natural multiple `N τ` of some `0 < τ < 1`, for instance with
`N = ⌊t⌋₊ + 1`. -/
theorem exists_eq_natCast_mul_of_pos (ht : 0 < t) :
    ∃ (N : ℕ) (τ : K), 0 < τ ∧ τ < 1 ∧ t = N * τ := by
  have hN : (0 : K) < (⌊t⌋₊ + 1 : ℕ) := by positivity
  refine ⟨⌊t⌋₊ + 1, t / (⌊t⌋₊ + 1 : ℕ), div_pos ht hN, (div_lt_iff₀ hN).2 ?_, ?_⟩
  · push_cast
    rw [one_mul]
    exact Nat.lt_floor_add_one t
  · rw [Nat.cast_comm, div_mul_cancel₀ t hN.ne']

/-- For `0 < δ ≤ 1`, the integer floor `⌊1 / δ⌋₊` is positive. -/
theorem natFloor_one_div_pos {δ : K} (hδ : 0 < δ) (hδ' : δ ≤ 1) : 0 < ⌊1 / δ⌋₊ :=
  Nat.floor_pos.mpr ((le_div_iff₀ hδ).mpr (by simpa using hδ'))

/-- For `n = 3` and `B = 1 / 2`, `⌊B⌋₊ = 0` and `⌊n / B⌋₊ = 6`, giving `1 * 7 > 3`; for `n = 2`
and `B = 3`, `⌊B⌋₊ = 3` and `⌊n / B⌋₊ = 0`, giving `7 * 1 > 2`. -/
example : ⌊(1 / 2 : ℚ)⌋₊ = 0 ∧ ⌊(3 : ℚ) / (1 / 2)⌋₊ = 6 ∧
    3 < (2 * ⌊(1 / 2 : ℚ)⌋₊ + 1) * (⌊(3 : ℚ) / (1 / 2)⌋₊ + 1) ∧
    ⌊(3 : ℚ)⌋₊ = 3 ∧ ⌊(2 : ℚ) / 3⌋₊ = 0 ∧
    2 < (2 * ⌊(3 : ℚ)⌋₊ + 1) * (⌊(2 : ℚ) / 3⌋₊ + 1) := by
  refine ⟨?_, ?_, lt_two_mul_floor_add_one_mul_floor_div_add_one (by norm_num) 3, ?_, ?_,
    lt_two_mul_floor_add_one_mul_floor_div_add_one (by norm_num) 2⟩ <;> norm_num

/-- For `0 < n`, every `x ∈ [0, W]` lies in the closed cell
`[k * (W / n), (k + 1) * (W / n)]` of step `W / n` indexed by
`k = min (n - 1) ⌊x / (W / n)⌋₊`, including at `W = 0` and at the right endpoint `x = W`. -/
theorem mem_Icc_min_sub_one_natFloor_div {W x : K} {n : ℕ} (hn : 0 < n)
    (hx : x ∈ Set.Icc 0 W) :
    x ∈ Set.Icc ((min (n - 1) ⌊x / (W / n)⌋₊ : ℕ) * (W / n))
      (((min (n - 1) ⌊x / (W / n)⌋₊ : ℕ) + 1) * (W / n)) := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hW
  · simp [le_antisymm hx.2 hx.1]
  have hnpos : (0 : K) < n := Nat.cast_pos.2 hn
  have hτ : 0 < W / n := div_pos hW hnpos
  refine ⟨?_, ?_⟩
  · rw [← le_div_iff₀ hτ]
    exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (div_nonneg hx.1 hτ.le))
  · rcases le_total (n - 1) ⌊x / (W / n)⌋₊ with h | h
    · have hn1 : ((n - 1 : ℕ) : K) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
      rw [min_eq_left h, hn1, Nat.cast_comm, div_mul_cancel₀ W hnpos.ne']
      exact hx.2
    · rw [min_eq_right h, ← div_le_iff₀ hτ]
      exact (Nat.lt_floor_add_one _).le

section Semiring

variable {R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]

/-- For a positive `t`, the positive cell count `max 1 ⌈t⌉₊` is strictly below `t + 1`, including
when `t` is a positive natural number. -/
theorem natCast_max_one_ceil_lt_add_one {t : R} (ht : 0 < t) :
    ((max 1 ⌈t⌉₊ : ℕ) : R) < t + 1 := by
  rw [max_eq_right (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht).ne')]
  exact Nat.ceil_lt_add_one ht.le

/-- For a nonnegative `t`, the positive cell count `max 1 ⌈t⌉₊` is at most `t + 1`. -/
theorem natCast_max_one_ceil_le_add_one {t : R} (ht : 0 ≤ t) :
    ((max 1 ⌈t⌉₊ : ℕ) : R) ≤ t + 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact (natCast_max_one_ceil_lt_add_one ht).le

/-- For `z ≤ y`, the natural numbers strictly between `⌊z⌋₊` and `⌈y⌉₊` number at most
`y - z + 1`. For `y ≤ 0` there are none. This holds for both ordinary and truncated subtraction. -/
theorem card_Ioo_floor_ceil_le [Sub R] [OrderedSub R] {y z : R} (hzy : z ≤ y) :
    ((Finset.Ioo ⌊z⌋₊ ⌈y⌉₊).card : R) ≤ y - z + 1 := by
  rw [Nat.card_Ioo, Nat.sub_sub]
  rcases le_or_gt ⌈y⌉₊ (⌊z⌋₊ + 1) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact add_nonneg (le_tsub_of_add_le_left ((add_zero z).trans_le hzy)) zero_le_one
  · have hy : 0 ≤ y := (Nat.ceil_pos.1 (Nat.zero_lt_of_lt h)).le
    apply (add_le_add_iff_right ((⌊z⌋₊ + 1 : ℕ) : R)).mp
    calc
      ((⌈y⌉₊ - (⌊z⌋₊ + 1) : ℕ) : R) + (⌊z⌋₊ + 1 : ℕ) = ⌈y⌉₊ := by
        rw [← Nat.cast_add, Nat.sub_add_cancel h.le]
      _ ≤ y + 1 := (Nat.ceil_lt_add_one hy).le
      _ ≤ y - z + z + 1 := by gcongr; exact le_tsub_add
      _ ≤ y - z + 1 + (⌊z⌋₊ + 1 : ℕ) := by
        rw [add_right_comm, Nat.cast_add_one]
        gcongr
        exact (Nat.lt_floor_add_one z).le

end Semiring

section Ring

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] [FloorSemiring R]

/-- A sum of terms at most `M ≥ 0` over the integers `a ≤ k ≤ y` is at most `(y + 1 − a)⁺ M`, for
`y ≥ 0`: there are at most `(y + 1 − a)⁺` such `k`. -/
theorem sum_Icc_floor_le_max_mul {y M : R} (hy : 0 ≤ y) (hM : 0 ≤ M) (a : ℕ)
    {f : ℕ → R} (hf : ∀ k ∈ Finset.Icc a ⌊y⌋₊, f k ≤ M) :
    ∑ k ∈ Finset.Icc a ⌊y⌋₊, f k ≤ max (y + 1 - a) 0 * M := by
  refine (Finset.sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul, Nat.card_Icc]
  gcongr
  rcases le_total (⌊y⌋₊ + 1) a with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    exact le_max_right _ _
  · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    exact le_max_of_le_left (by gcongr; exact Nat.floor_le hy)

end Ring

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

open Finset in
/-- **Counting bound for the block lower polygon.** Let `H > 0` and `c > 0`. If
`c ∑ i < n, ⌊i / H⌋ ≤ n x`, then `n < H (⌊2 x / c⌋₊ + 2)`. Writing `n = H q + ρ` with `ρ < H`,
the sum is `H q (q - 1) / 2 + ρ q`, and the inequality forces `q - 1 ≤ 2 x / c`. -/
theorem lt_mul_floor_add_two_of_mul_sum_range_div_le {H n : ℕ} (hH : 0 < H) {c x : K}
    (hc : 0 < c) (h : c * (∑ i ∈ range n, i / H : ℕ) ≤ n * x) :
    n < H * (⌊2 * x / c⌋₊ + 2) := by
  have hn := Nat.div_add_mod n H
  have hρ := Nat.mod_lt n hH
  rw [sum_range_div] at h
  set q := n / H
  set ρ := n % H
  rcases q.eq_zero_or_pos with hq | hq
  · rw [hq, Nat.mul_zero, Nat.zero_add] at hn
    rw [← hn]
    nlinarith
  -- The number of complete blocks is at most `⌊2 x / c⌋₊ + 1`.
  have key : ((q - 1 : ℕ) : K) ≤ 2 * x / c := by
    rw [le_div_iff₀ hc]
    by_contra hlt
    rw [not_le] at hlt
    have hnR : (n : K) = H * q + ρ := by exact_mod_cast hn.symm
    push_cast [Nat.cast_sub hq, Nat.cast_choose_two] at h hlt
    have hnpos : (0 : K) < n := by
      rw [hnR]
      have : (1 : K) ≤ H := by exact_mod_cast hH
      positivity
    -- `2 n x < n c (q - 1) ≤ 2 c (H q (q - 1) / 2 + ρ q) ≤ 2 n x`.
    have h₁ := mul_lt_mul_of_pos_left hlt hnpos
    have h₂ : 0 ≤ c * ρ * (q + 1) := by positivity
    have h₃ : (n : K) * ((q - 1) * c) = c * H * q * (q - 1) + c * ρ * (q - 1) := by
      rw [hnR]
      ring
    linarith
  have hfl := Nat.le_floor key
  calc n = H * q + ρ := hn.symm
    _ < H * (q + 1) := by nlinarith
    _ ≤ H * (⌊2 * x / c⌋₊ + 2) := Nat.mul_le_mul_left _ (by omega)

/-- For `0 < δ ≤ 1 / 2` and `c ≤ 8 / 9`, setting `L = ⌊1 / δ⌋₊` gives
`L + (c / δ ^ 2) / L ≤ 2 / δ`. -/
theorem natFloor_one_div_add_div_le {δ c : K} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hc : c ≤ 8 / 9) :
    (⌊1 / δ⌋₊ : K) + (c / δ ^ 2) / (⌊1 / δ⌋₊ : K) ≤ 2 / δ := by
  let L : ℕ := ⌊1 / δ⌋₊
  have hL_ge_two : 2 ≤ L := Nat.le_floor (by rw [Nat.cast_ofNat, le_div_iff₀ hδ]; linarith)
  have hL_pos : (0 : K) < (L : K) := Nat.cast_pos.mpr (by omega)
  have hr_le : (L : K) * δ ≤ 1 := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  have hr_ge : 2 / 3 ≤ (L : K) * δ := by
    have h1 : (1 : K) < ((L : K) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (1 / δ))
    have h2 : (2 : K) ≤ (L : K) := by exact_mod_cast hL_ge_two
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hδ.le]
  have hsq : (1 - (L : K) * δ) ^ 2 ≤ (1 / 3 : K) ^ 2 := by
    nlinarith [hr_le, hr_ge]
  have hquad : ((L : K) * δ) ^ 2 + c ≤ 2 * ((L : K) * δ) := by
    linarith [hsq, hc]
  have hmul :
      ((L : K) + (c / δ ^ 2) / (L : K)) * ((L : K) * δ ^ 2) ≤ (2 / δ) * ((L : K) * δ ^ 2) := by
    have hLHS :
        ((L : K) + (c / δ ^ 2) / (L : K)) * ((L : K) * δ ^ 2) = ((L : K) * δ) ^ 2 + c := by
      field_simp [hL_pos.ne', hδ.ne']
    have hRHS : (2 / δ) * ((L : K) * δ ^ 2) = 2 * ((L : K) * δ) := by
      field_simp [hδ.ne']
    rw [hLHS, hRHS]
    exact hquad
  exact le_of_mul_le_mul_right hmul (by positivity)

end Field

/-- A sequence bounded above by `T`, whose preterminal steps reach `T` or advance by
at least `m > 0`, attains `T` within `⌈(T - t 0) / m⌉₊` steps. -/
theorem exists_le_eq_of_forall_lt_imp_eq_or_add_le {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] {t : ℕ → R} {T m : R} (hm : 0 < m)
    (hbound : ∀ k, t k ≤ T)
    (hprogress : ∀ k, t k < T → t (k + 1) = T ∨ t k + m ≤ t (k + 1)) :
    ∃ k ≤ ⌈(T - t 0) / m⌉₊, t k = T := by
  let N := ⌈(T - t 0) / m⌉₊
  by_contra! hne
  have hstep (k : ℕ) (hk : k < N) : t k + m ≤ t (k + 1) :=
    (hprogress k (lt_of_le_of_ne (hbound k) (hne k hk.le))).resolve_left
      (hne (k + 1) (Nat.succ_le_iff.mpr hk))
  have hlower (k : ℕ) (hk : k ≤ N) : t 0 + (k : R) * m ≤ t k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hl := ih (Nat.le_of_succ_le hk)
      have hs := hstep k (Nat.lt_of_succ_le hk)
      push_cast
      linarith
  have hN : T - t 0 ≤ (N : R) * m := by
    simpa only [N] using le_ceil_div_mul (t := T - t 0) hm
  exact (hne N le_rfl) (le_antisymm (hbound N) (by linarith [hlower N le_rfl]))

end TauCeti
