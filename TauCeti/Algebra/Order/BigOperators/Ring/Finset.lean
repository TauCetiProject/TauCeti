/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.Ring.Units
import TauCeti.Data.Finset.Max

/-!
# Bounds on finite sums: squares, growth, poles, signs, and bipartition gaps

`Finset.sum_sq_le_sum_mul` bounds the sum of squares of nonnegative elements by their sum
times a common upper bound, in a partially ordered semiring.
`Finset.sum_range_sq_sub_le` specializes this to successive differences `t (i + 1) - t i`
along a monotone prefix in a partially ordered ring, bounding the sum of their squares by
the endpoint difference `t n - t 0` times a common upper bound.
These bounds convert sums of squared partition increments into mesh bounds by telescoping.

`Finset.sum_filter_one_le_le_sum_mul` is Markov's inequality for finite sums in a partially
ordered, not necessarily associative semiring: for nonnegative `c` and `g` on `s`, the indices
`i ∈ s` with `1 ≤ g i` have total weight `∑ c i` at most `∑ i ∈ s, c i * g i`. It bounds the cost
of a threshold rounding.

`Finset.prod_abs_eq_neg_one_pow_card_filter_neg_mul_prod` computes the sign of a finite product in
a linearly ordered commutative ring: the product of the absolute values is the product times `-1`
to the number of negative factors.

`TauCeti.eq_zero_of_sum_mul_self_le`: in a linearly ordered ring, a sum of squares that is at most
one of its terms has every other term zero, as all the other squares are nonnegative; this is how
a vector of integers of norm `1` is seen to be `±` a basis vector.

`TauCeti.mul_add_mul_sq_div_le` is the joint convexity of the quadratic-over-linear function
`(x, u) ↦ x ^ 2 / u` on `u > 0` in a linearly ordered field: the two-term case of Sedrakyan's lemma
`Finset.sq_sum_div_le_sum_sq_div`, with weights allowed to vanish. It shows that the square of an
affine function divided by a positive concave function is convex, as in the concavity of Hessian
quotients.

`Finset.sum_div_sub_lt_sum_div_sub` is the strict monotonicity of a sum of simple poles
`∑ i ∈ s, w i / (f i - t)` with nonnegative weights, not all zero, in `t` above every pole.

`TauCeti.sub_one_mul_sum_Ico_add_le_of_mul_le` derives the finite-horizon telescoping bound
`(c - 1) * ∑ j ∈ Finset.Ico M m, f j + f M ≤ f m` for a sequence `f : ℕ → R` in a preordered,
not necessarily associative ring with monotone addition satisfying `c * f k ≤ f (k + 1)` on
`Finset.Ico M m` (`M ≤ m`).

`TauCeti.sum_mul_le_of_bipartition_gap` bounds `∑ k ∈ S, L k * u k` for a zero-sum signed family
`L` separated by a gap `δ` between its positive and negative parts `p` and `¬p`.
-/

public section

namespace Finset

/-- The product of `1 + a i` bounds one plus the sum of the nonnegative terms `a i`. -/
theorem one_add_sum_le_prod {ι R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (t : Finset ι) (a : ι → R) (ha : ∀ i ∈ t, 0 ≤ a i) :
    1 + ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 + a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hi₀ := ha i (mem_insert_self i t)
    have ht (k) (hk : k ∈ t) := ha k (mem_insert_of_mem hk)
    rw [prod_insert hi, sum_insert hi, ← add_assoc]
    calc
      _ ≤ (1 + a i) + (1 + a i) * ∑ k ∈ t, a k := by
        rw [add_mul, one_mul]
        exact add_le_add_right (le_add_of_nonneg_right (mul_nonneg hi₀ (sum_nonneg ht))) _
      _ = (1 + a i) * (1 + ∑ k ∈ t, a k) := by rw [mul_add, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ht) (add_nonneg zero_le_one hi₀)

/-- The sum of squares of nonnegative elements is at most their sum times a common
upper bound. -/
theorem sum_sq_le_sum_mul {ι R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {s : Finset ι} {f : ι → R} {δ : R}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hδ : ∀ i ∈ s, f i ≤ δ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) * δ := by
  rw [sum_mul]
  exact sum_le_sum fun i hi ↦ by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (hδ i hi) (hf i hi)

/-- Markov's inequality for finite sums. If `c` and `g` are nonnegative on `s`, then the indices
`i ∈ s` with `1 ≤ g i` have total weight at most `∑ i ∈ s, c i * g i`. -/
theorem sum_filter_one_le_le_sum_mul {ι R : Type*} [NonAssocSemiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [PosMulMono R] (s : Finset ι) {c g : ι → R}
    [DecidablePred fun i ↦ 1 ≤ g i]
    (hc : ∀ i ∈ s, 0 ≤ c i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s with 1 ≤ g i, c i ≤ ∑ i ∈ s, c i * g i := by
  refine (sum_le_sum fun i hi ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ s) fun i hi _ ↦ mul_nonneg (hc i hi) (hg i hi))
  obtain ⟨his, hgi⟩ := mem_filter.mp hi
  exact le_mul_of_one_le_right (hc i his) hgi

/-- Along a monotone prefix, the sum of squared successive differences is at most the
endpoint difference times any common upper bound on the successive differences. -/
theorem sum_range_sq_sub_le {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (t : ℕ → R) (n : ℕ) (ht : MonotoneOn t (Set.Iic n)) {δ : R}
    (hmesh : ∀ i < n, t (i + 1) - t i ≤ δ) :
    ∑ i ∈ range n, (t (i + 1) - t i) ^ 2 ≤ (t n - t 0) * δ := by
  simpa only [sum_range_sub] using
    sum_sq_le_sum_mul (s := range n) (f := fun i ↦ t (i + 1) - t i)
      (fun i hi ↦ sub_nonneg.mpr
        (ht (by have := mem_range.mp hi; simp only [Set.mem_Iic]; omega)
          (by have := mem_range.mp hi; simp only [Set.mem_Iic]; omega) (Nat.le_succ i)))
      (fun i hi ↦ hmesh i (mem_range.mp hi))

/-- The product of the absolute values of `f` over `s` is the product of `f` over `s` times `-1`
to the number of `i ∈ s` with `f i < 0`. -/
theorem prod_abs_eq_neg_one_pow_card_filter_neg_mul_prod {ι R : Type*} [CommRing R]
    [LinearOrder R] [AddLeftMono R] (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, |f i| = (-1) ^ #{i ∈ s | f i < 0} * ∏ i ∈ s, f i := by
  have hsign : (-1 : R) ^ #{i ∈ s | f i < 0} = ∏ i ∈ s, if f i < 0 then -1 else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  rw [hsign, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [abs_of_neg h, neg_one_mul]
  · rw [abs_of_nonneg (not_lt.mp h), one_mul]

/-- Above every pole, a sum `∑ i ∈ s, w i / (f i - t)` of simple poles with nonnegative weights is
strictly increasing in `t` once some weight is positive. -/
theorem sum_div_sub_lt_sum_div_sub {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s : Finset ι} {f w : ι → K} (hw : ∀ i ∈ s, 0 ≤ w i) (hw₀ : ∃ i ∈ s, 0 < w i) {a b : K}
    (ha : ∀ i ∈ s, f i < a) (hab : a < b) :
    ∑ i ∈ s, w i / (f i - a) < ∑ i ∈ s, w i / (f i - b) := by
  have key {c : K} (hc : 0 < c) {i : ι} (hi : i ∈ s) : c / (f i - a) < c / (f i - b) := by
    rw [← neg_sub a, ← neg_sub b, div_neg, div_neg, neg_lt_neg_iff]
    exact div_lt_div_of_pos_left hc (sub_pos.2 (ha i hi)) (sub_lt_sub_right hab _)
  obtain ⟨i₀, hi₀, hw₀⟩ := hw₀
  refine sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, key hw₀ hi₀⟩
  rcases (hw i hi).lt_or_eq with h | h
  · exact (key h hi).le
  · simp [← h]

end Finset

namespace TauCeti

open Finset

/-- **A sum of squares at most one of its terms.** In a linearly ordered ring, if
`∑ᵢ cᵢ² ≤ c_{i₀}²`, then `cⱼ = 0` for every `j ≠ i₀`: the squares are nonnegative, so those other
than `c_{i₀}²` sum to at most `0`, hence all vanish. -/
theorem eq_zero_of_sum_mul_self_le {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {c : ι → R} {i₀ : ι} (h : ∑ i, c i * c i ≤ c i₀ * c i₀) {j : ι}
    (hj : j ≠ i₀) : c j = 0 := by
  classical
  have hnn : ∀ i ∈ univ.erase i₀, 0 ≤ c i * c i := fun i _ ↦ mul_self_nonneg _
  rw [← add_sum_erase _ _ (mem_univ i₀), add_le_iff_nonpos_right] at h
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm h (sum_nonneg hnn)) j (mem_erase.mpr ⟨hj, mem_univ j⟩))

/-- Along a sequence in a preordered, not necessarily associative ring with monotone addition
satisfying `c * f k ≤ f (k + 1)` for `k ∈ Ico M m` (`M ≤ m`),
`(c - 1) * ∑ j ∈ Ico M m, f j + f M ≤ f m`. -/
theorem sub_one_mul_sum_Ico_add_le_of_mul_le {R : Type*} [NonAssocRing R] [Preorder R]
    [IsOrderedAddMonoid R] {f : ℕ → R} {c : R} {M m : ℕ} (hm : M ≤ m)
    (hstep : ∀ k ∈ Ico M m, c * f k ≤ f (k + 1)) :
    (c - 1) * ∑ j ∈ Ico M m, f j + f M ≤ f m := by
  have hle : ∑ k ∈ Ico M m, (c - 1) * f k ≤ ∑ k ∈ Ico M m, (f (k + 1) - f k) :=
    sum_le_sum fun k hk ↦ by
      rw [sub_mul, one_mul]
      exact sub_le_sub_right (hstep k hk) (f k)
  rw [← mul_sum, sum_Ico_sub f hm] at hle
  exact (add_le_add_left hle (f M)).trans_eq (sub_add_cancel (f m) (f M))

/-- **Joint convexity of `x ^ 2 / u`.** For nonnegative weights `a` and `b` and positive `u`
and `v`, `(a x + b y) ^ 2 / (a u + b v) ≤ a (x ^ 2 / u) + b (y ^ 2 / v)`. For positive weights
this is the two-term case of Sedrakyan's lemma `Finset.sq_sum_div_le_sum_sq_div`; the weights may
also vanish. -/
theorem mul_add_mul_sq_div_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b x y u v : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u) (hv : 0 < v) :
    (a * x + b * y) ^ 2 / (a * u + b * v) ≤ a * (x ^ 2 / u) + b * (y ^ 2 / v) := by
  rcases (by positivity : 0 ≤ a * u + b * v).eq_or_lt with hden | hden
  · rw [← hden, div_zero]
    positivity
  have he : a * (x ^ 2 / u) + b * (y ^ 2 / v) - (a * x + b * y) ^ 2 / (a * u + b * v) =
      a * b * (x * v - y * u) ^ 2 / (u * v * (a * u + b * v)) := by
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ by positivity)

/-- **Bipartition gap estimate for a zero-sum signed family.** If `∑ k ∈ S, L k = 0` with `L ≥ 0`
on `p` and `L ≤ 0` on `¬p`, and `u i + δ ≤ u j` whenever `p i` and `¬p j`, then
`∑ k ∈ S, L k * u k ≤ -(δ * ∑ k ∈ S with p k, L k)`. -/
theorem sum_mul_le_of_bipartition_gap {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {S : Finset ι} {p : ι → Prop} [DecidablePred p] {L u : ι → R} {δ : R}
    (hu : ∀ i ∈ S, ∀ j ∈ S, p i → ¬p j → u i + δ ≤ u j) (hsum : ∑ k ∈ S, L k = 0)
    (hpos : ∀ k ∈ S, p k → 0 ≤ L k) (hneg : ∀ k ∈ S, ¬p k → L k ≤ 0) :
    ∑ k ∈ S, L k * u k ≤ -(δ * ∑ k ∈ S with p k, L k) := by
  obtain ⟨A, hA_pos, hA_neg⟩ := exists_between_image_of_forall_le
    (s := S.filter p) (t := S.filter fun j ↦ ¬p j) (f := fun i ↦ u i + δ) (g := u) (fun i hi j hj ↦
      hu i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  have hterm (k : ι) (hk : k ∈ S) : L k * u k ≤ L k * A - δ * if p k then L k else 0 := by
    split_ifs with hp
    · have hle : u k + δ ≤ A := hA_pos k (Finset.mem_filter.mpr ⟨hk, hp⟩)
      have h1 : L k * (u k + δ) ≤ L k * A := mul_le_mul_of_nonneg_left hle (hpos k hk hp)
      rw [mul_add, mul_comm (L k) δ] at h1
      exact le_sub_iff_add_le.mpr h1
    · have hle : A ≤ u k := hA_neg k (Finset.mem_filter.mpr ⟨hk, hp⟩)
      rw [mul_zero, sub_zero]
      exact mul_le_mul_of_nonpos_left hle (hneg k hk hp)
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_filter, hsum,
    zero_mul, zero_sub]

/-- For a sign-coherent zero-sum family (`0 ≤ (s k : R) * x k` on `S` and `∑ k ∈ S, x k = 0`), the
`L¹` sum `∑ k ∈ S, |x k|` equals twice the sum over the `+1` indices. -/
theorem sum_abs_eq_two_mul_sum_filter_eq_one {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {S : Finset ι} {s : ι → ℤˣ} {x : ι → R}
    (hx_sign : ∀ k ∈ S, 0 ≤ (s k : R) * x k) (hsum : ∑ k ∈ S, x k = 0) :
    ∑ k ∈ S, |x k| = 2 * ∑ k ∈ S with s k = 1, x k := by
  have hterm (k : ι) (hk : k ∈ S) : |x k| = 2 * (if s k = 1 then x k else 0) - x k := by
    have hs := Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hx_sign k hk)
    split_ifs with hsk
    · rw [abs_of_nonneg (hs.1 hsk)]; ring
    · rw [abs_of_nonpos (hs.2 hsk)]; ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hsum, sub_zero]

/-- Positivity of any down-closed prefix factor `1 - c * ∑ l ∈ S with q l, x l` for a zero-sum
signed family satisfying `1 - c * ∑ l ∈ S with s l = 1, x l = r` with `0 < r`. -/
theorem one_sub_mul_sum_filter_pos {ι R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {S : Finset ι} {s : ι → ℤˣ} {x : ι → R} {c r : R}
    (hx_sign : ∀ k ∈ S, 0 ≤ (s k : R) * x k) (hsum_x : ∑ k ∈ S, x k = 0)
    (hpos_eq : 1 - c * ∑ l ∈ S with s l = 1, x l = r) (hr : 0 < r)
    (q : ι → Prop) [DecidablePred q] (hq : ∀ i ∈ S, ∀ j ∈ S, s i = 1 → s j = -1 → q j → q i) :
    0 < 1 - c * ∑ l ∈ S with q l, x l := by
  have := nontrivial_of_lt _ _ hr
  have hnn : 0 ≤ ∑ l ∈ S with q l, x l :=
    sum_filter_nonneg_of_sum_eq_zero (S := S) (p := fun k ↦ s k = 1) (q := q)
      (fun i hi j hj hsi hsj hqj ↦ hq i hi j hj hsi (Int.units_ne_iff_eq_neg.mp hsj) hqj)
      hsum_x (fun k hk hsk ↦ (Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hx_sign k hk)).1 hsk)
      (fun k hk hsk ↦ (Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hx_sign k hk)).2 hsk)
  have hle : ∑ l ∈ S with q l, x l ≤ ∑ l ∈ S with s l = 1, x l := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hs := Units.nonneg_and_nonpos_of_intUnits_mul_nonneg (hx_sign l hl)
    split_ifs with hql hsl hsl
    · exact le_rfl
    · exact hs.2 hsl
    · exact hs.1 hsl
    · exact le_rfl
  rcases le_total c 0 with hc | hc
  · have hcmul : c * ∑ l ∈ S with q l, x l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hnn
    exact lt_of_lt_of_le zero_lt_one (by
      rw [sub_eq_add_neg]; exact le_add_of_nonneg_right (neg_nonneg.mpr hcmul))
  · have hcmul : c * ∑ l ∈ S with q l, x l ≤ c * ∑ l ∈ S with s l = 1, x l :=
      mul_le_mul_of_nonneg_left hle hc
    exact hr.trans_le (hpos_eq ▸ sub_le_sub_left hcmul 1)

end TauCeti
