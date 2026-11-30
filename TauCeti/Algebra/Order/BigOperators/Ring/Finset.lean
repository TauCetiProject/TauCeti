/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Ring.Basic

/-!
# Sums of squares, multiplicative-growth sums, simple poles, signs of products, Bergström equality

`Finset.sum_sq_le_sum_mul` bounds the sum of squares of nonnegative elements by their sum
times a common upper bound, in a partially ordered semiring.
`Finset.sum_range_sq_sub_le` specializes this to successive differences `t (i + 1) - t i`
along a monotone prefix in a partially ordered ring, bounding the sum of their squares by
the endpoint difference `t n - t 0` times a common upper bound.
These bounds convert sums of squared partition increments into mesh bounds by telescoping.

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

`TauCeti.sq_sum_div_eq_sum_sq_div_iff` is the equality case of Bergström's inequality (also called
Sedrakyan's or Titu's lemma) `Finset.sq_sum_div_le_sum_sq_div`: in a linearly ordered semifield
with `ExistsAddOfLE`, if `b > 0` on `s`, then `(∑ a i) ^ 2 / ∑ b i = ∑ a i ^ 2 / b i` if and only
if `a i = c * b i` on `s` for some `c`. Mathlib proves the inequality through the Cauchy-Schwarz
inequality `Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`, whose proof bounds each term by the
AM-GM inequality. The proof here tracks equality in those termwise bounds, specialized to
`2 c a i ≤ a i ^ 2 / b i + c ^ 2 b i` with `c = (∑ a i) / ∑ b i`: the two sides have equal sums
exactly in the equality case, and then the equality case `TauCeti.two_mul_eq_add_sq_iff` of the
AM-GM inequality gives `a i = c * b i` termwise. Over a field the deficit of the inequality is the
weighted sum of squared residuals `Finset.sum_sq_div_sub_sq_sum_div`.

## References

For the equality case of Bergström's inequality, the Cauchy-Schwarz equality case
`DLMF.AlgebraicAnalytic.sq_sum_mul_eq_iff` of lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, `DLMF/AlgebraicAnalytic/Calculus/Inequalities.lean`)
was consulted; the proof here does not use inner product spaces.
-/

public section

namespace Finset

/-- The sum of squares of nonnegative elements is at most their sum times a common
upper bound. -/
theorem sum_sq_le_sum_mul {ι R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {s : Finset ι} {f : ι → R} {δ : R}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hδ : ∀ i ∈ s, f i ≤ δ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) * δ := by
  rw [sum_mul]
  exact sum_le_sum fun i hi ↦ by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (hδ i hi) (hf i hi)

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

/-- **Equality case of Bergström's inequality** (Sedrakyan's or Titu's lemma). In a linearly
ordered semifield with `ExistsAddOfLE`, if `b > 0` on `s`, then
`(∑ a i) ^ 2 / ∑ b i = ∑ a i ^ 2 / b i` if and only if `a` is a constant multiple of `b` on `s`.
For empty `s` both sides are `0` and the condition holds. The inequality itself is
`Finset.sq_sum_div_le_sum_sq_div`. -/
theorem sq_sum_div_eq_sum_sq_div_iff {ι K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] [ExistsAddOfLE K] {s : Finset ι} {a b : ι → K}
    (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) ^ 2 / ∑ i ∈ s, b i = ∑ i ∈ s, a i ^ 2 / b i ↔
      ∃ c : K, ∀ i ∈ s, a i = c * b i := by
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨0, by simp⟩
    set A := ∑ i ∈ s, a i
    set B := ∑ i ∈ s, b i
    have hB : 0 < B := sum_pos hb hs
    refine ⟨A / B, fun i hi ↦ ?_⟩
    -- Termwise AM-GM: `2 c a j ≤ a j ^ 2 / b j + c ^ 2 b j` with `c = A / B`. The two sides
    -- have equal sums by `h`, so every term is an equality.
    have hle : ∀ j ∈ s, 2 * (A / B) * a j ≤ a j ^ 2 / b j + (A / B) ^ 2 * b j := fun j hj ↦ by
      have := two_mul_le_add_sq (a j) (A / B * b j)
      rw [← mul_le_mul_iff_of_pos_right (hb j hj)]
      convert this using 1 <;> field_simp [(hb j hj).ne']
    have hsum : ∑ j ∈ s, 2 * (A / B) * a j = ∑ j ∈ s, (a j ^ 2 / b j + (A / B) ^ 2 * b j) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← h]
      field_simp
      ring
    have heq := congrArg (· * b i) ((sum_eq_sum_iff_of_le hle).mp hsum i hi)
    refine two_mul_eq_add_sq_iff.mp ?_
    convert heq using 1 <;> field_simp [(hb i hi).ne']
  · rintro ⟨c, hc⟩
    have hA : ∑ i ∈ s, a i = c * ∑ i ∈ s, b i := by
      rw [mul_sum]
      exact sum_congr rfl hc
    have hA2 : ∑ i ∈ s, a i ^ 2 / b i = c ^ 2 * ∑ i ∈ s, b i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [hc i hi]
      field_simp [(hb i hi).ne']
    rw [hA, hA2, mul_pow, sq (∑ i ∈ s, b i), mul_div_assoc, mul_self_div_self]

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

end TauCeti
