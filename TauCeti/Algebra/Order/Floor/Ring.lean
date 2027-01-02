/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Order.Floor.Abs
import TauCeti.Data.Int.Interval

/-!
# Floors and decompositions into intervals

A point of `[0, n)` in an ordered ring with a floor operation is the sum of an index in
`Fin n` and a remainder in `[0, 1)`, and the remainder is positive when the point is not an
integer. This describes, for example, time along one of the
finitely many edges in a polygonal boundary parametrization. The sums of a remainder in `[0, 1)`
and a natural number are exactly the nonnegative elements, those of a remainder in `(0, 1]` and a
natural number are exactly the positive ones, and in both cases the two summands are determined by
their sum. In the same way, a `1`-periodic
function is determined by its values on `[0, 1)`: it takes the same value at `t` and at the
fractional part of `t`, and a function constant on each interval `[i - 1, i]` with `i : ℤ` is
constant. For integers `m < n`, every point of `[m, n]` lies in one of the unit intervals
`[x, x + 1]`, `x : ℤ`, contained in `[m, n]`.
The integers in `[a, y)` number `max (y - a) 0` up to one, a closed interval `[a, b]`
with `a ≤ b + 1` contains at most `b - a + 1` integers, and for `N ≠ 0` only finitely many points
`q` of a closed interval have `N q` an integer.

Strict cuts of the fractional part are differences of floors: for `t ∈ [0, 1]`,
`⌊x⌋ - ⌊x - t⌋` is `1` when `Int.fract x < t` and `0` otherwise. Likewise, for `t ∈ [0, 1)`,
`⌊x + t⌋` is `⌈x⌉` when `Int.fract (-x) ≤ t` and `⌈x⌉ - 1` otherwise.

For a step `δ > 0` in a linearly ordered field with an integer floor, the multiples of `δ` cut
the line into the closed intervals `[δ m, δ (m + 1)]` with `m ∈ ℤ`. Every point `x` lies in the
interval indexed by `⌊x / δ⌋`, and an interval meeting `[-R, R]` has its index between
`⌈-R / δ⌉ - 1` and `⌊R / δ⌋`. Two points with no multiple of `δ` between them lie in the same
interval, and an open interval of length `L` contains at most `⌈L / δ⌉₊` multiples of `δ`.
A point `x` that is not a multiple of `δ` lies strictly inside its interval, `x / δ` is then not
an integer, so `⌈x / δ⌉ = ⌊x / δ⌋ + 1`, and shifting `x` by `δ d` with `d : ℤ` keeps it off the
multiples of `δ` and moves its index by `d`. Rounding up to the multiples of `δ` moves a point by
less than `δ`. For inputs in `[-R, R]`,
the grid uses only multiples indexed by the integers in `[-⌈R / δ⌉₊, ⌈R / δ⌉₊]`, an
interval of size `2 * ⌈R / δ⌉₊ + 1` by `Int.card_Icc_neg_natCast_natCast`.

## Main results

* `Int.floor_sub_floor_sub_eq_ite`: for `t ∈ [0, 1]`, `⌊x⌋ - ⌊x - t⌋` is `1` if
  `Int.fract x < t` and `0` otherwise.
* `Int.floor_add_eq_ceil_sub_ite`: for `t ∈ [0, 1)`, `⌊x + t⌋` is `⌈x⌉` if
  `Int.fract (-x) ≤ t` and `⌈x⌉ - 1` otherwise.
* `TauCeti.add_mul_intCast_ne`: if `c ∉ p ℤ`, then the shift `c + p d` with `d : ℤ` is again
  off the multiples of `p`.
* `TauCeti.exists_eq_natCast_add_of_mem_Ico`: a point of `[0, n)` is an index in `Fin n` plus
  a remainder in `[0, 1)`.
* `TauCeti.exists_int_le_le_add_one`: for integers `m < n`, a point of `[m, n]` lies in
  `[x, x + 1]` for an integer `x` with `m ≤ x < n`.
* `TauCeti.exists_fin_mem_Ioo_of_mem_Ico`: a point of `[0, n)` that is not a natural number
  lies strictly between `j` and `j + 1` for an index `j : Fin n`.
* `TauCeti.image_add_natCast_Ico_prod_univ`, `TauCeti.image_add_natCast_Ioc_prod_univ`: the sums
  `x + n` with `n : ℕ` fill `[0, ∞)` for `x ∈ [0, 1)` and `(0, ∞)` for `x ∈ (0, 1]`.
* `TauCeti.injOn_add_natCast`: if any two elements of a set differ by less than `1`, then the sum
  `x + n` of an element `x` of it and `n : ℕ` determines `x` and `n`.
* `Function.Periodic.apply_fract`: a `1`-periodic function takes the same value at `t` and at
  its fractional part `Int.fract t`. `Function.Periodic.apply_fract_snd` is the version for the
  second coordinate of a product.
* `TauCeti.forall_of_forall_mem_univ_prod_Ico`: a property of the points of a product with period
  one in the second coordinate holds everywhere if it holds over `[0, 1)`.
* `TauCeti.apply_eq_apply_zero_of_forall_mem_Icc_intCast_sub_one`: a function constant on every
  interval `[i - 1, i]` with `i : ℤ` is constant.
* `Int.fract_sub_eq_sub_iff`, `Int.fract_sub_eq_sub_add_one_iff`: the fractional part of
  `a - b` is `fract a - fract b` exactly when `fract b ≤ fract a`, and `fract a - fract b + 1`
  exactly when `fract a < fract b`.
* `Int.fract_natCast_sub_mul_of_le`, `Int.fract_natCast_sub_mul_of_lt`,
  `Int.fract_natCast_add_mul_of_lt`, `Int.fract_natCast_add_mul_of_le`: the fractional part of
  the natural multiple `(j - i) * a` or `(i + j) * a`, in terms of those of `i * a` and `j * a`.
* `TauCeti.fst_add_neg_floor_mem`: translating `p` by `-⌊p.1⌋` in the first coordinate moves
  that coordinate into `[0, 1]`.
* `Nat.cast_lt_iff_le_ceil_sub_one`: `(n : R) < a ↔ (n : R) ≤ ⌈a⌉₊ - 1` for natural `n`.
* `Nat.ceil_add_one_of_neg_one_lt`: `⌈a + 1⌉₊ = ⌈a⌉₊ + 1` for `-1 < a`.
* `Nat.filter_Ioc_floor_cast_lt`: the `n ∈ (0, ⌊x⌋₊]` with `n < x` are those of
  `(0, ⌈x⌉₊ - 1]`.
* `TauCeti.abs_card_Ico_ceil_sub_le`: `|#[a, ⌈y⌉) - max (y - a) 0| ≤ 1` for an integer `a`.
* `TauCeti.card_Icc_ceil_floor_le`: `#[⌈a⌉, ⌊b⌋] ≤ b - a + 1` for `a ≤ b + 1`.
* `TauCeti.finite_setOf_mem_Icc_natCast_mul_eq_intCast`: for `N ≠ 0`, the points `q` of
  `[a, b]` with `N q` an integer form a finite set.
* `TauCeti.fract_inv_two`: `{1/2} = 1/2`.
* `TauCeti.mem_Icc_mul_floor_div`: `x ∈ [δ ⌊x / δ⌋, δ (⌊x / δ⌋ + 1)]`.
* `TauCeti.mem_Ioo_mul_floor_div`: for `x ∉ δ ℤ`, `x ∈ (δ ⌊x / δ⌋, δ (⌊x / δ⌋ + 1))`.
* `TauCeti.ceil_div_eq_floor_div_add_one`: for `x ∉ δ ℤ`, `⌈x / δ⌉ = ⌊x / δ⌋ + 1`.
* `TauCeti.floor_add_mul_intCast_div`: `⌊(x + δ d) / δ⌋ = ⌊x / δ⌋ + d` for `δ ≠ 0` and `d : ℤ`.
* `TauCeti.mem_Icc_ceil_floor_of_mem_Icc`: if `x ∈ [δ m, δ (m + 1)]` and `|x| ≤ R`, then
  `m ∈ [⌈-R / δ⌉ - 1, ⌊R / δ⌋]`.
* `TauCeti.exists_finset_forall_exists_le_lt_add`: at most `(2 * ⌈R / δ⌉₊ + 1) ^ Nat.card κ`
  families suffice to round up every family on `κ` with entries in `[-R, R]`, by less than
  `δ` per entry.
* `TauCeti.floor_div_eq_of_forall_intCast_mul_notMem_uIcc`: if no multiple of `δ > 0` lies
  between `a` and `b`, then `⌊a / δ⌋ = ⌊b / δ⌋`.
* `TauCeti.encard_setOf_intCast_mul_mem_Ioo_le`: an open interval of length `L` contains at most
  `⌈L / δ⌉₊` multiples of `δ > 0`.
* `TauCeti.abs_sub_lt_one_div_of_natFloor_mul_eq`: for `t > 0`, nonnegative elements `a`, `b`
  with `⌊a * t⌋₊ = ⌊b * t⌋₊` differ by less than `1 / t`.
* `TauCeti.natFloor_add_mul_pow_lt_pow_succ` bounds the index of a shifted grid cell.
* `TauCeti.natFloor_add_mul_pow_eq_of_abs_sub_lt` shows that a perturbation smaller than the
  distance to the grid preserves the cell index.
* `TauCeti.finite_inter_Icc_of_forall_le_sub`: a set whose distinct points are at least `ε > 0`
  apart meets every closed interval in a finite set.
-/

public section

namespace Int

/-- A strict cut of the fractional part is the difference of two floors, for a cut in
`[0, 1]`. The strict inequality includes the correct convention at both endpoints. -/
theorem floor_sub_floor_sub_eq_ite {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] (x : R) {t : R} (ht : t ∈ Set.Icc 0 1) :
    ⌊x⌋ - ⌊x - t⌋ = if fract x < t then 1 else 0 := by
  split_ifs with h
  · have hfloor : ⌊x - t⌋ = ⌊x⌋ - 1 := by
      apply floor_eq_iff.mpr
      push_cast
      rw [fract] at h
      constructor
      · exact (sub_le_sub_right (floor_le x) 1).trans (sub_le_sub_left ht.2 x)
      · simpa only [sub_add_cancel] using
          (sub_lt_iff_lt_add').mpr ((sub_lt_iff_lt_add).mp h)
    omega
  · have hfloor : ⌊x - t⌋ = ⌊x⌋ := by
      apply floor_eq_iff.mpr
      rw [fract] at h
      constructor
      · exact (le_sub_iff_add_le).mpr ((le_sub_iff_add_le').mp (le_of_not_gt h))
      · exact (sub_le_self x ht.1).trans_lt (lt_floor_add_one x)
    omega

/-- For `t ∈ [0, 1)`, the integer part of `x + t` is `⌈x⌉` or `⌈x⌉ - 1`, according to whether `t`
has reached the point `{-x}` or not. -/
theorem floor_add_eq_ceil_sub_ite {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] (x : R) {t : R} (ht : t ∈ Set.Ico 0 1) :
    ⌊x + t⌋ = ⌈x⌉ - if fract (-x) ≤ t then 0 else 1 := by
  have h : fract (-x) = ⌈x⌉ - x := by rw [fract, floor_neg]; push_cast; abel
  rw [h, floor_eq_iff]
  split_ifs with hc
  · rw [sub_zero]
    exact ⟨sub_le_iff_le_add'.mp hc, add_lt_add_of_le_of_lt (le_ceil x) ht.2⟩
  · push_cast
    rw [sub_add_cancel]
    exact ⟨(sub_le_iff_le_add.mpr (ceil_lt_add_one x).le).trans (le_add_of_nonneg_right ht.1),
      lt_sub_iff_add_lt'.mp (lt_of_not_ge hc)⟩

end Int

namespace TauCeti

/-- Shifting an element `c` that is not an integer multiple of `p` by `p d`, with `d : ℤ`, gives
again an element that is not an integer multiple of `p`. -/
theorem add_mul_intCast_ne {R : Type*} [CommRing R] {c p : R} (hc : ∀ k : ℤ, c ≠ p * k) (d : ℤ) :
    ∀ k : ℤ, c + p * d ≠ p * k :=
  fun k h ↦ hc (k - d) (by push_cast; linear_combination h)

/-- A point of `[0, n)` is an index in `Fin n` plus a remainder in `[0, 1)`. -/
theorem exists_eq_natCast_add_of_mem_Ico {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] {n : ℕ} {t : R} (ht : t ∈ Set.Ico (0 : R) n) :
    ∃ j : Fin n, ∃ u ∈ Set.Ico (0 : R) 1, t = (j : ℕ) + u :=
  ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2⟩, t - ⌊t⌋₊,
    ⟨sub_nonneg.2 (Nat.floor_le ht.1),
      (sub_lt_iff_lt_add).2 (by simpa only [add_comm] using Nat.lt_floor_add_one t)⟩, by simp⟩

/-- For integers `m < n`, a point `t` of `[m, n]` lies in a unit interval `[x, x + 1] ⊆ [m, n]`
with integer endpoints, and `t` is its right endpoint only if `x + 1 = n`. -/
theorem exists_int_le_le_add_one {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    {m n : ℤ} {t : R} (hmn : m < n) (hm : m ≤ t) (hn : t ≤ n) :
    ∃ x : ℤ, (m ≤ x ∧ x < n) ∧ (x ≤ t ∧ t ≤ x + 1) ∧ (t = x + 1 → x + 1 = n) := by
  obtain rfl | h := hn.eq_or_lt
  · -- the cast is monotone as the lower adjoint of `⌊·⌋`, with no order axioms on the ring
    exact ⟨n - 1, by omega, ⟨Int.gc_coe_floor.monotone_l (by omega), by simp⟩, by simp⟩
  · have hlt := Int.lt_floor_add_one t
    exact ⟨⌊t⌋, ⟨Int.le_floor.2 hm, Int.floor_lt.2 h⟩, ⟨Int.floor_le t, hlt.le⟩,
      fun ht => absurd ht hlt.ne⟩

/-- A point of `[0, n)` that is not a natural number lies strictly between `j` and `j + 1` for an
index `j : Fin n`. -/
theorem exists_fin_mem_Ioo_of_mem_Ico {R : Type*} [Semiring R] [LinearOrder R] [FloorSemiring R]
    {n : ℕ} {t : R} (ht : t ∈ Set.Ico (0 : R) n) (ht' : ∀ m : ℕ, (m : R) ≠ t) :
    ∃ j : Fin n, t ∈ Set.Ioo ((j : ℕ) : R) (j + 1) :=
  ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2⟩,
    (Nat.floor_le ht.1).lt_of_ne (ht' ⌊t⌋₊), Nat.lt_floor_add_one t⟩

/-- In an ordered ring with a natural floor, the sums of an element of `[0, 1)` and a natural
number are exactly the nonnegative elements. -/
theorem image_add_natCast_Ico_prod_univ {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] :
    (fun p : R × ℕ => p.1 + p.2) '' (Set.Ico 0 1 ×ˢ Set.univ) = Set.Ici 0 := by
  ext x
  constructor
  · rintro ⟨⟨y, n⟩, ⟨hy, -⟩, rfl⟩
    exact add_nonneg hy.1 n.cast_nonneg
  · intro hx
    exact ⟨(x - ⌊x⌋₊, ⌊x⌋₊), ⟨⟨sub_nonneg.2 (Nat.floor_le hx),
      sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one x)⟩, Set.mem_univ _⟩, sub_add_cancel _ _⟩

/-- In an ordered ring with a natural ceiling, the sums of an element of `(0, 1]` and a natural
number are exactly the positive elements. -/
theorem image_add_natCast_Ioc_prod_univ {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] :
    (fun p : R × ℕ => p.1 + p.2) '' (Set.Ioc 0 1 ×ˢ Set.univ) = Set.Ioi 0 := by
  ext x
  constructor
  · rintro ⟨⟨y, n⟩, ⟨hy, -⟩, rfl⟩
    exact add_pos_of_pos_of_nonneg hy.1 n.cast_nonneg
  · intro hx
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ceil_pos.2 (Set.mem_Ioi.1 hx)).ne'
    have h₁ : (n : R) < x := Nat.lt_ceil.1 (by omega)
    have h₂ : x ≤ n + 1 := by exact_mod_cast Nat.ceil_le.1 hn.le
    exact ⟨(x - n, n), ⟨⟨sub_pos.2 h₁, sub_le_iff_le_add'.2 h₂⟩, Set.mem_univ _⟩,
      sub_add_cancel _ _⟩

/-- If any two elements of `I` have a difference less than `1`, then an element of `I` and a
natural number are determined by their sum. -/
theorem injOn_add_natCast {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    {I : Set R} (hI : ∀ x ∈ I, ∀ y ∈ I, x - y < 1) :
    Set.InjOn (fun p : R × ℕ => p.1 + p.2) (I ×ˢ Set.univ) := by
  have key {x y : R} {n m : ℕ} (hxy : x - y < 1) (h : x + n = y + m) : m ≤ n := by
    rw [sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _)), sub_lt_iff_lt_add] at hxy
    exact Nat.lt_one_add_iff.1 (by exact_mod_cast hxy)
  rintro ⟨x, n⟩ ⟨hx, -⟩ ⟨y, m⟩ ⟨hy, -⟩ h
  dsimp only at h
  obtain rfl : n = m := (key (hI y hy x hx) h.symm).antisymm (key (hI x hx y hy) h)
  simpa using h

/-- A `1`-periodic function takes the same value at `t` and at its fractional part. -/
theorem _root_.Function.Periodic.apply_fract {R β : Type*} [Ring R] [LinearOrder R]
    [FloorRing R] {f : R → β} (hf : Function.Periodic f 1) (t : R) : f (Int.fract t) = f t := by
  simpa [Int.self_sub_floor] using hf.sub_int_mul_eq (x := t) ⌊t⌋

/-- A function on a product with period one in its second coordinate takes the same value at a point
and at the point whose second coordinate is replaced by its fractional part. -/
theorem _root_.Function.Periodic.apply_fract_snd {γ R β : Type*} [AddZeroClass γ] [Ring R]
    [LinearOrder R] [FloorRing R] {f : γ × R → β} (hf : Function.Periodic f (0, 1)) (z : γ × R) :
    f (z.1, Int.fract z.2) = f z :=
  Function.Periodic.apply_fract (f := fun t ↦ f (z.1, t)) (fun t ↦ by simpa using hf (z.1, t)) z.2

/-- A property of the points of a product which has period one in the second coordinate holds
everywhere if it holds wherever the second coordinate lies in `[0, 1)`. -/
theorem forall_of_forall_mem_univ_prod_Ico {γ R : Type*} [AddZeroClass γ] [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] {P : γ × R → Prop} (hP : ∀ z, P (z + (0, 1)) ↔ P z)
    (h : ∀ z ∈ (Set.univ : Set γ) ×ˢ Set.Ico (0 : R) 1, P z) (z : γ × R) : P z :=
  (Function.Periodic.apply_fract_snd (fun z ↦ propext (hP z)) z).mp
    (h (z.1, Int.fract z.2) ⟨Set.mem_univ _, Int.fract_nonneg _, Int.fract_lt_one _⟩)

/-- Started at a fractional part, the `k`-th iterate of `x ↦ fract (x + c)` adds `k * c` before
reducing modulo one. -/
theorem _root_.Int.iterate_fract_add_apply_fract {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] (c a : R) (k : ℕ) :
    (fun x ↦ Int.fract (x + c))^[k] (Int.fract a) = Int.fract (a + k * c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Int.fract_fract_add, Nat.cast_succ, add_one_mul,
      add_assoc]

/-- The fractional part of a difference is the difference of the fractional parts exactly when
the fractional part of the term taken away is at most the other one. -/
theorem _root_.Int.fract_sub_eq_sub_iff {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] {a b : R} :
    Int.fract (a - b) = Int.fract a - Int.fract b ↔ Int.fract b ≤ Int.fract a := by
  refine ⟨fun h => sub_nonneg.1 (by rw [← h]; exact Int.fract_nonneg _), fun h =>
    Int.fract_eq_iff.2 ⟨sub_nonneg.2 h,
      (sub_le_self _ (Int.fract_nonneg b)).trans_lt (Int.fract_lt_one a), ⌊a⌋ - ⌊b⌋, ?_⟩⟩
  unfold Int.fract
  push_cast
  abel

/-- The fractional part of a difference is the difference of the fractional parts plus one
exactly when the fractional part of the term taken away is the larger one. -/
theorem _root_.Int.fract_sub_eq_sub_add_one_iff {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] {a b : R} :
    Int.fract (a - b) = Int.fract a - Int.fract b + 1 ↔ Int.fract a < Int.fract b := by
  refine ⟨fun h => sub_neg.1 ((add_lt_iff_neg_right 1).1 (by rw [← h]; exact Int.fract_lt_one _)),
    fun h => Int.fract_eq_iff.2 ⟨?_, (add_lt_iff_neg_right 1).2 (sub_neg.2 h), ⌊a⌋ - ⌊b⌋ - 1, ?_⟩⟩
  · rw [sub_add_eq_add_sub, sub_nonneg]
    exact (Int.fract_lt_one b).le.trans (le_add_of_nonneg_left (Int.fract_nonneg a))
  · unfold Int.fract
    push_cast
    abel

/-- For natural numbers `i ≤ j`, if the fractional part of `i * a` is at most that of `j * a`,
then their difference is the fractional part of `(j - i) * a`. -/
theorem _root_.Int.fract_natCast_sub_mul_of_le {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] {a : R} {i j : ℕ} (hij : i ≤ j)
    (h : Int.fract (i * a) ≤ Int.fract (j * a)) :
    Int.fract (↑(j - i) * a) = Int.fract (j * a) - Int.fract (i * a) := by
  rw [Nat.cast_sub hij, sub_mul, Int.fract_sub_eq_sub_iff.2 h]

/-- For natural numbers `i ≤ j`, if the fractional part of `j * a` is less than that of `i * a`,
then their difference plus one is the fractional part of `(j - i) * a`. -/
theorem _root_.Int.fract_natCast_sub_mul_of_lt {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] {a : R} {i j : ℕ} (hij : i ≤ j)
    (h : Int.fract (j * a) < Int.fract (i * a)) :
    Int.fract (↑(j - i) * a) = Int.fract (j * a) - Int.fract (i * a) + 1 := by
  rw [Nat.cast_sub hij, sub_mul, Int.fract_sub_eq_sub_add_one_iff.2 h]

/-- For natural numbers `i` and `j`, if the fractional parts of `i * a` and `j * a` sum to less
than `1`, then their sum is the fractional part of `(i + j) * a`. -/
theorem _root_.Int.fract_natCast_add_mul_of_lt {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] {a : R} {i j : ℕ}
    (h : Int.fract (i * a) + Int.fract (j * a) < 1) :
    Int.fract (↑(i + j) * a) = Int.fract (i * a) + Int.fract (j * a) := by
  rw [Nat.cast_add, add_mul, Int.fract_add_eq_add_iff.2 h]

/-- For natural numbers `i` and `j`, if the fractional parts of `i * a` and `j * a` sum to at
least `1`, then their sum minus one is the fractional part of `(i + j) * a`. -/
theorem _root_.Int.fract_natCast_add_mul_of_le {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] [FloorRing R] {a : R} {i j : ℕ}
    (h : 1 ≤ Int.fract (i * a) + Int.fract (j * a)) :
    Int.fract (↑(i + j) * a) = Int.fract (i * a) + Int.fract (j * a) - 1 := by
  rw [Nat.cast_add, add_mul, Int.fract_add_eq_add_sub_one_iff.2 h]

/-- Translating a pair `p` by `-⌊p.1⌋` in the first coordinate moves that coordinate into
`[0, 1]`, since it becomes the fractional part of `p.1`. This brings a point of `R × M` into the
fundamental domain `[0, 1] × M` of the translations `(x, y) ↦ (x + k, y)`, `k ∈ ℤ`. -/
theorem fst_add_neg_floor_mem {R M : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] [AddZeroClass M] (p : R × M) :
    (p + (((-⌊p.1⌋ : ℤ) : R), 0)).1 ∈ Set.Icc (0 : R) 1 := by
  simp only [Prod.fst_add, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- In an ordered ring with a natural ceiling, a natural number lies strictly below `a` exactly
when it is at most `⌈a⌉₊ - 1`. This turns a strict cutoff into an inclusive one. -/
theorem _root_.Nat.cast_lt_iff_le_ceil_sub_one {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] (n : ℕ) {a : R} :
    (n : R) < a ↔ (n : R) ≤ ⌈a⌉₊ - 1 := by
  rw [← Nat.lt_ceil, le_sub_iff_add_le, ← Nat.cast_add_one, Nat.cast_le, Nat.add_one_le_iff]

/-- In an ordered ring with a natural ceiling, `⌈a + 1⌉₊ = ⌈a⌉₊ + 1` for `-1 < a`. This extends
`Nat.ceil_add_one`, which assumes `0 ≤ a`. For `a ≤ -1` both ceilings are `0`. -/
theorem _root_.Nat.ceil_add_one_of_neg_one_lt {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] {a : R} (ha : -1 < a) : ⌈a + 1⌉₊ = ⌈a⌉₊ + 1 := by
  obtain h0 | h0 := le_or_gt 0 a
  · exact Nat.ceil_add_one h0
  · rw [Nat.ceil_eq_zero.2 h0.le, zero_add, Nat.ceil_eq_iff one_ne_zero]
    exact ⟨by simpa using neg_lt_iff_pos_add.1 ha, by simpa using h0.le⟩

/-- In a linearly ordered semiring with a natural floor and ceiling, the positive integers
`n ≤ ⌊x⌋₊` with `n < x` are those of `(0, ⌈x⌉₊ - 1]`. -/
theorem _root_.Nat.filter_Ioc_floor_cast_lt {R : Type*} [Semiring R] [LinearOrder R]
    [FloorSemiring R] (x : R) :
    {n ∈ Finset.Ioc 0 ⌊x⌋₊ | ((n : ℕ) : R) < x} = Finset.Ioc 0 (⌈x⌉₊ - 1) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, ← Nat.lt_ceil]
  constructor
  · rintro ⟨⟨h0, -⟩, h⟩
    omega
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, Nat.le_floor (Nat.lt_ceil.mp (by omega)).le⟩, by omega⟩

/-- The number of integers in `[a, y)` is `max (y - a) 0` up to an error of at most one. -/
theorem abs_card_Ico_ceil_sub_le {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] (a : ℤ) (y : R) :
    |((Finset.Ico a ⌈y⌉).card : R) - max (y - a) 0| ≤ 1 := by
  rw [Int.card_Ico]
  rcases le_or_gt ⌈y⌉ a with h | h
  · rw [Int.toNat_of_nonpos (by omega), max_eq_right (sub_nonpos.2 (Int.ceil_le.1 h))]
    simp
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega),
      max_eq_left (sub_nonneg.2 (Int.lt_ceil.1 h).le), Int.cast_sub, sub_sub_sub_cancel_right,
      abs_le]
    exact ⟨(neg_nonpos.2 zero_le_one).trans (sub_nonneg.2 (Int.le_ceil y)),
      (sub_lt_iff_lt_add'.2 (Int.ceil_lt_add_one y)).le⟩

/-- The closed interval `[a, b]` contains at most `b - a + 1` integers, for `a ≤ b + 1`. -/
theorem card_Icc_ceil_floor_le {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] {a b : R} (hab : a ≤ b + 1) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : R) ≤ b - a + 1 := by
  rw [Int.card_Icc, ← Int.cast_natCast]
  push_cast [Int.toNat_eq_max, sub_add_eq_add_sub]
  exact max_le (sub_le_sub ((add_le_add_iff_right 1).2 (Int.floor_le b)) (Int.le_ceil a))
    (sub_nonneg.2 hab)

/-- In an ordered ring with an integer floor, the points `q` of `[a, b]` with `N q` an integer
for a fixed `N ≠ 0` form a finite set. In a field these are the points of `[a, b]` in
`(1 / N) ℤ`. -/
theorem finite_setOf_mem_Icc_natCast_mul_eq_intCast {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] {N : ℕ} (hN : N ≠ 0) (a b : R) :
    {q : R | q ∈ Set.Icc a b ∧ ∃ m : ℤ, (N : R) * q = m}.Finite := by
  have hN' : (0 : R) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  -- multiplication by `N` is injective and sends the set into the integers of `[N a, N b]`
  refine (((Set.finite_Icc ⌊(N : R) * a⌋ ⌈(N : R) * b⌉).image ((↑) : ℤ → R)).preimage
    (strictMono_mul_left_of_pos hN').injective.injOn).subset ?_
  rintro q ⟨⟨ha, hb⟩, m, hm⟩
  refine ⟨m, ⟨?_, ?_⟩, hm.symm⟩
  · rw [← Int.floor_intCast (R := R) m, ← hm]
    exact Int.floor_mono (mul_le_mul_of_nonneg_left ha hN'.le)
  · rw [← Int.ceil_intCast (R := R) m, ← hm]
    exact Int.ceil_mono (mul_le_mul_of_nonneg_left hb hN'.le)

/-- A function constant on every interval `[i - 1, i]` with `i : ℤ` is constant: since the
intervals overlap at the integers and cover the line, it takes the same value everywhere as at
`0`. -/
theorem apply_eq_apply_zero_of_forall_mem_Icc_intCast_sub_one {R β : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] [FloorRing R] {f : R → β}
    (h : ∀ (i : ℤ), ∀ x ∈ Set.Icc ((i : R) - 1) i, f x = f ((i : R) - 1)) (x : R) :
    f x = f 0 := by
  -- `f` takes the value `f 0` at every integer, by induction in both directions.
  have hint (i : ℤ) : f i = f 0 := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have hi := h (i + 1) ((i + 1 : ℤ) : R) ⟨sub_le_self _ zero_le_one, le_rfl⟩
      push_cast at hi ih ⊢
      rw [hi, add_sub_cancel_right, ih]
    | pred i ih =>
      have hi := h (-i) ((-i : ℤ) : R) ⟨sub_le_self _ zero_le_one, le_rfl⟩
      push_cast at hi ih ⊢
      rw [← hi, ih]
  -- `x` lies in the interval `[⌈x⌉ - 1, ⌈x⌉]`.
  rw [h ⌈x⌉ x ⟨sub_le_iff_le_add.2 (Int.ceil_lt_add_one x).le, Int.le_ceil x⟩, ← Int.cast_one,
    ← Int.cast_sub, hint]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] {δ : K}

/-- The fractional part of `1/2` is `1/2`. -/
@[simp]
theorem fract_inv_two : Int.fract (2⁻¹ : K) = 2⁻¹ :=
  Int.fract_eq_self.mpr ⟨by positivity, inv_lt_one_of_one_lt₀ one_lt_two⟩

/-- For a step `δ > 0`, the point `x` lies in the interval `[δ m, δ (m + 1)]` with
`m = ⌊x / δ⌋`. -/
theorem mem_Icc_mul_floor_div (hδ : 0 < δ) (x : K) :
    x ∈ Set.Icc (δ * ⌊x / δ⌋) (δ * (⌊x / δ⌋ + 1)) := by
  constructor
  · rw [mul_comm, ← le_div_iff₀ hδ]
    exact Int.floor_le _
  · rw [mul_comm, ← div_le_iff₀ hδ]
    exact (Int.lt_floor_add_one _).le

/-- For a step `δ > 0`, a point `x` that is not an integer multiple of `δ` lies strictly between
`δ ⌊x / δ⌋` and `δ (⌊x / δ⌋ + 1)`. -/
theorem mem_Ioo_mul_floor_div (hδ : 0 < δ) {x : K} (hx : ∀ k : ℤ, x ≠ δ * k) :
    x ∈ Set.Ioo (δ * ⌊x / δ⌋) (δ * (⌊x / δ⌋ + 1)) := by
  have h := mem_Icc_mul_floor_div hδ x
  exact ⟨h.1.lt_of_ne (hx _).symm, h.2.lt_of_ne (by exact_mod_cast hx (⌊x / δ⌋ + 1))⟩

omit [IsStrictOrderedRing K] in
/-- For a point `x` that is not an integer multiple of `δ`, `x / δ` is not an integer, so its
ceiling is its floor plus one. -/
theorem ceil_div_eq_floor_div_add_one (hδ : δ ≠ 0) {x : K} (hx : ∀ k : ℤ, x ≠ δ * k) :
    ⌈x / δ⌉ = ⌊x / δ⌋ + 1 := by
  rw [Int.ceil_eq_floor_add_one_iff_notMem]
  rintro ⟨k, hk⟩
  exact hx k (by rw [hk, mul_div_cancel₀ _ hδ])

/-- Shifting `x` by `δ d`, with `δ ≠ 0` and `d : ℤ`, shifts the index `⌊x / δ⌋` by `d`. -/
theorem floor_add_mul_intCast_div (hδ : δ ≠ 0) (x : K) (d : ℤ) :
    ⌊(x + δ * d) / δ⌋ = ⌊x / δ⌋ + d := by
  rw [add_div, mul_div_cancel_left₀ _ hδ, Int.floor_add_intCast]

/-- For a step `δ > 0`, an interval `[δ m, δ (m + 1)]` that meets `[-R, R]` has its index `m`
in the finite range `[⌈-R / δ⌉ - 1, ⌊R / δ⌋]`. -/
theorem mem_Icc_ceil_floor_of_mem_Icc (hδ : 0 < δ) {R x : K} {m : ℤ}
    (hx : x ∈ Set.Icc (δ * m) (δ * (m + 1))) (hxR : |x| ≤ R) :
    m ∈ Set.Icc (⌈-R / δ⌉ - 1) ⌊R / δ⌋ := by
  obtain ⟨hxR₁, hxR₂⟩ := abs_le.1 hxR
  constructor
  · have : ⌈-R / δ⌉ ≤ m + 1 := Int.ceil_le.2 <| by
      rw [div_le_iff₀ hδ]
      push_cast
      linarith [hx.2]
    omega
  · refine Int.le_floor.2 ?_
    rw [le_div_iff₀ hδ]
    linarith [hx.1]

/-- For a step `δ > 0`, two points with no multiple of `δ` between them have the same index
`⌊x / δ⌋`. -/
theorem floor_div_eq_of_forall_intCast_mul_notMem_uIcc (hδ : 0 < δ) {a b : K}
    (h : ∀ m : ℤ, (m : K) * δ ∉ Set.uIcc a b) : ⌊a / δ⌋ = ⌊b / δ⌋ := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (fun m hm ↦ h m (Set.uIcc_comm a b ▸ hm)) (le_of_not_ge hab)).symm
  refine le_antisymm (Int.floor_mono (div_le_div_of_nonneg_right hab hδ.le)) (not_lt.1 fun hlt ↦ ?_)
  -- the multiple `δ (⌊a / δ⌋ + 1)` would lie in `(a, b]`
  refine h (⌊a / δ⌋ + 1) (Set.mem_uIcc_of_le ?_ ?_)
  · rw [← div_le_iff₀ hδ]
    push_cast
    exact (Int.lt_floor_add_one _).le
  · rw [← le_div_iff₀ hδ]
    exact (Int.cast_le.2 (Int.add_one_le_iff.2 hlt)).trans (Int.floor_le _)

/-- An open interval of length `L` contains at most `⌈L / δ⌉₊` multiples of a step `δ > 0`. -/
theorem encard_setOf_intCast_mul_mem_Ioo_le (hδ : 0 < δ) (c L : K) :
    {k : ℤ | (k : K) * δ ∈ Set.Ioo c (c + L)}.encard ≤ ⌈L / δ⌉₊ := by
  have hsub : {k : ℤ | (k : K) * δ ∈ Set.Ioo c (c + L)} ⊆
      (Finset.Ioo ⌊c / δ⌋ ⌈(c + L) / δ⌉ : Set ℤ) := by
    rintro k ⟨h1, h2⟩
    simp only [Finset.coe_Ioo, Set.mem_Ioo]
    exact ⟨Int.floor_lt.2 ((div_lt_iff₀ hδ).2 h1), Int.lt_ceil.2 ((lt_div_iff₀ hδ).2 h2)⟩
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Ioo]
  have hceil : ⌈(c + L) / δ⌉ ≤ ⌈c / δ⌉ + ⌈L / δ⌉ := by
    rw [add_div]
    exact Int.ceil_add_le _ _
  have hfl : ⌈c / δ⌉ ≤ ⌊c / δ⌋ + 1 := Int.ceil_le_floor_add_one _
  have : (⌈(c + L) / δ⌉ - ⌊c / δ⌋ - 1).toNat ≤ ⌈L / δ⌉₊ := by
    rw [← Int.ceil_toNat]
    exact Int.toNat_le_toNat (by omega)
  exact_mod_cast this

/-- **Rounding up to a grid.** For a step `δ > 0` and a bound `R`, finitely many families on a
finite index type round up every family `a` with entries in `[-R, R]`: some `c` among them has
`a k ≤ c k < a k + δ` for every `k`. There are at most `(2 * m + 1) ^ Nat.card κ` families,
where `m = ⌈R / δ⌉₊`, by using multiples `δ z` with `z ∈ [-m, m]`. -/
theorem exists_finset_forall_exists_le_lt_add {κ : Type*} [Finite κ] (hδ : 0 < δ) (R : K) :
    ∃ T : Finset (κ → K), T.card ≤ (2 * ⌈R / δ⌉₊ + 1) ^ Nat.card κ ∧
      ∀ a : κ → K, (∀ k, |a k| ≤ R) → ∃ c ∈ T, ∀ k, a k ≤ c k ∧ c k < a k + δ := by
  classical
  let inst := Fintype.ofFinite κ
  let m := ⌈R / δ⌉₊
  let I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let round (g : κ → I) (k : κ) : K := (g k : ℤ) * δ
  refine ⟨Finset.univ.image round, ?_, ?_⟩
  · refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Int.card_Icc_neg_natCast_natCast,
      Nat.card_eq_fintype_card]
  · intro a ha
    let g (k : κ) : I := ⟨⌈a k / δ⌉, Finset.mem_Icc.mpr (by
      have hfloor := Int.natAbs_floor_le_natCeil_abs (-(a k / δ))
      simp only [Int.floor_neg, Int.natAbs_neg, abs_neg, abs_div, abs_of_pos hδ] at hfloor
      have hceil : ⌈|a k| / δ⌉₊ ≤ m :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (ha k) hδ.le)
      have hbound := hfloor.trans hceil
      omega)⟩
    refine ⟨round g, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun k ↦ ?_⟩
    have hlo := Int.sub_floor_div_mul_nonneg (-a k) hδ
    have hhi := Int.sub_floor_div_mul_lt (-a k) hδ
    simp only [neg_div, Int.floor_neg, Int.cast_neg, neg_mul, neg_sub_neg] at hlo hhi
    exact ⟨sub_nonneg.mp hlo, sub_lt_iff_lt_add'.mp hhi⟩

/-- For `t > 0`, two nonnegative elements `a`, `b` of an ordered field with the same natural
floor of `x * t` differ by less than `1 / t`: on the nonnegative half-line the cells of the grid of
scale `t` have side `1 / t`. -/
theorem abs_sub_lt_one_div_of_natFloor_mul_eq {a b t : K} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a * t⌋₊ = ⌊b * t⌋₊) : |a - b| < 1 / t := by
  have hcell := Int.abs_sub_lt_one_of_floor_eq_floor (a := a * t) (b := b * t) <| by
    rw [← Int.natCast_floor_eq_floor (by positivity), ← Int.natCast_floor_eq_floor (by positivity),
      h]
  rw [← sub_mul, abs_mul, abs_of_pos ht] at hcell
  rw [lt_div_iff₀ ht]
  exact hcell

/-- A shifted coordinate below two has a grid index below the next power of the base. -/
theorem natFloor_add_mul_pow_lt_pow_succ {R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] {q : ℕ} (hq : 1 < q) {x t : R}
    (hx : x ≤ 1) (ht : t < 1) (n : ℕ) :
    ⌊(x + t) * (q : R) ^ n⌋₊ < q ^ (n + 1) := by
  rw [Nat.floor_lt' (by positivity), Nat.cast_pow, pow_succ']
  have hq' : 2 ≤ q := hq
  have h2 : (1 : R) + 1 ≤ q := by
    rw [one_add_one_eq_two]
    exact_mod_cast hq'
  exact mul_lt_mul_of_pos_right ((add_lt_add_of_le_of_lt hx ht).trans_le h2) (by positivity)

/-- A point farther from the grid than its perturbation stays in its cell. -/
theorem natFloor_add_mul_pow_eq_of_abs_sub_lt {q : ℕ} (hq : 1 < q) {x y t r : K}
    (hx : x ≤ 1) (ht : t < 1) {n : ℕ}
    (h : ∀ i : Fin (q ^ (n + 2)), r ≤ |x + t - i.val / (q : K) ^ n|)
    (hxy : |y - x| < r) :
    ⌊(y + t) * (q : K) ^ n⌋₊ = ⌊(x + t) * (q : K) ^ n⌋₊ := by
  have hp : 0 < (q : K) ^ n := by positivity
  rw [abs_lt] at hxy
  by_cases hneg : x + t < 0
  · have h₀ : r ≤ |x + t| := by simpa using h ⟨0, by positivity⟩
    rw [abs_of_neg hneg] at h₀
    have hy : y + t ≤ 0 := by linarith
    rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hy hp.le),
      Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hneg.le hp.le)]
  have hpos := le_of_not_gt hneg
  let m := ⌊(x + t) * (q : K) ^ n⌋₊
  have hm : m + 1 < q ^ (n + 2) :=
    lt_of_le_of_lt (natFloor_add_mul_pow_lt_pow_succ hq hx ht n)
      (pow_lt_pow_right₀ hq (Nat.lt_succ_self _))
  have h₁ : (m : K) / (q : K) ^ n ≤ x + t :=
    (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg hpos hp.le))
  have h₂ : x + t < ((m : K) + 1) / (q : K) ^ n :=
    (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)
  have h₃ : r ≤ |x + t - m / (q : K) ^ n| := h ⟨m, by omega⟩
  have h₄ : r ≤ |x + t - ((m : K) + 1) / (q : K) ^ n| := by
    simpa only [Nat.cast_add, Nat.cast_one] using h ⟨m + 1, hm⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h₃
  rw [abs_of_neg (sub_neg.mpr h₂)] at h₄
  apply Nat.floor_eq_on_Ico m
  rw [Set.mem_Ico, ← div_le_iff₀ hp, ← lt_div_iff₀ hp]
  constructor <;> linarith

/-- **Separated sets are locally finite.** A set whose distinct points are at least `ε > 0` apart
meets every closed interval `[r, s]` in a finite set: the index `⌊(t - r) / ε⌋` of its cell of
width `ε` is injective on it and lies in `[0, ⌊(s - r) / ε⌋]`. -/
theorem finite_inter_Icc_of_forall_le_sub {S : Set K} {ε : K} (hε : 0 < ε)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a < b → ε ≤ b - a) (r s : K) : (S ∩ Set.Icc r s).Finite := by
  refine Set.Finite.of_finite_image ((Set.finite_Icc 0 ⌊(s - r) / ε⌋).subset ?_)
    (f := fun t ↦ ⌊(t - r) / ε⌋) ?_
  · rintro _ ⟨t, ⟨_, hrt, hts⟩, rfl⟩
    exact ⟨Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hrt) hε.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hε.le)⟩
  · -- two points in the same cell are less than `ε` apart, so they are equal
    intro a ha b hb he
    have hlt : |a - b| < ε := by
      simpa [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] using
        Int.abs_sub_lt_one_of_floor_eq_floor he
    rw [abs_sub_lt_iff] at hlt
    by_contra hab
    rcases lt_or_gt_of_ne hab with hab | hab
    · linarith [hS a ha.1 b hb.1 hab]
    · linarith [hS b hb.1 a ha.1 hab]

end TauCeti
