/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Sign.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.BigOperators.Ring.Multiset
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Data.Finset.Max

/-!
# Finite sums: squares, growth, poles, signs, weighted means, bipartition gaps, Bergström equality

`Finset.sum_sq_le_sum_mul` bounds the sum of squares of nonnegative elements by their sum
times a common upper bound, in a partially ordered semiring.
`Finset.sum_range_sq_sub_le` specializes this to successive differences `t (i + 1) - t i`
along a monotone prefix in a partially ordered ring, bounding the sum of their squares by
the endpoint difference `t n - t 0` times a common upper bound.
These bounds convert sums of squared partition increments into mesh bounds by telescoping.
`Finset.sum_sq_le_of_le_mul_sum` is the convex concentration inequality: nonnegative elements
that each make up at most the fraction `ε` of their sum `g` have sum of squares at most
`(ε ^ 2 + (1 - ε) ^ 2) * g ^ 2`.

`Finset.abs_sum_sum_mul_mul_le` bounds the absolute value of a bilinear sum by an entrywise
bound on its coefficients times the two sums of absolute values of its arguments.
`Finset.abs_sum_sum_mul_mul_le_card_mul_sum_sq` bounds a quadratic sum by the coefficient bound
times the cardinality and the sum of squares of the argument.

`Finset.one_add_sum_le_prod` and `Finset.one_sub_sum_le_prod` are the product inequalities
`1 + ∑ a i ≤ ∏ (1 + a i)` for nonnegative `a i` and `1 - ∑ a i ≤ ∏ (1 - a i)` for `a i ∈ [0, 1]`.

`Finset.sum_filter_one_le_le_sum_mul` is Markov's inequality for finite sums in a partially
ordered, not necessarily associative semiring: for nonnegative `c` and `g` on `s`, the indices
`i ∈ s` with `1 ≤ g i` have total weight `∑ c i` at most `∑ i ∈ s, c i * g i`. It bounds the cost
of a threshold rounding.

`Finset.prod_abs_eq_neg_one_pow_card_filter_neg_mul_prod` computes the sign of a finite product in
a linearly ordered commutative ring: the product of the absolute values is the product times `-1`
to the number of negative factors.

`Finset.mul_eq_zero_of_sum_mul_sq_eq_zero`: if a sum `∑ i ∈ s, w i * c i ^ 2` with nonnegative
weights vanishes, then every product `w i * c i` vanishes.

`TauCeti.eq_zero_of_sum_mul_self_le`: in a linearly ordered ring, a sum of squares that is at most
one of its terms has every other term zero, as all the other squares are nonnegative; this is how
a vector of integers of norm `1` is seen to be `±` a basis vector.

`TauCeti.mul_add_mul_sq_div_le` is the joint convexity of the quadratic-over-linear function
`(x, u) ↦ x ^ 2 / u` on `u > 0` in a linearly ordered field: the two-term case of Sedrakyan's lemma
`Finset.sq_sum_div_le_sum_sq_div`, with weights allowed to vanish. It shows that the square of an
affine function divided by a positive concave function is convex, as in the concavity of Hessian
quotients.

`Finset.abs_prod_lt_prod` is the strict comparison `|∏ f i| < ∏ g i` of finite products for
`|f i| ≤ g i` with one strict inequality and positive `g i`. It gives
`Finset.prod_add_add_prod_neg_add_pos`: if `p(x) = ∏ (x + c i)` with positive `c i`, then
`p(x) + p(-x)` is positive for every `x`. This is the denominator of Newman's rational
approximation of `|x|`.

`Finset.exists_pos_sign_eq_of_sum_mul_ne_zero`: in a linearly ordered ring, a nonzero sum
`∑ j ∈ s, c j * w j` with nonnegative weights has a term with positive weight whose coefficient
has the sign of the sum. It locates the coefficient that carries the sign of a B-spline expansion.

`Finset.sum_div_sub_lt_sum_div_sub` is the strict monotonicity of a sum of simple poles
`∑ i ∈ s, w i / (f i - t)` with nonnegative weights, not all zero, in `t` above every pole.

`Finset.sum_mul_sum_le_sum_mul_sum_of_nonneg_minors` is a `2 × 2` case of the Cauchy–Binet
formula: if the products of the `2 × 2` minors `u₁ i * u₂ j - u₁ j * u₂ i` and
`v₁ i * v₂ j - v₁ j * v₂ i` are nonnegative, then so is the minor
`(∑ u₁ v₁) (∑ u₂ v₂) - (∑ u₁ v₂) (∑ u₂ v₁)` of the sums. Applied to Toeplitz matrices of
coefficients, it is the step by which the coefficients of a product of normal polynomials
inherit log-concavity.

`Finset.mul_sum_range_pow_mul_succ_le` shifts a weighted sum `∑_{n < N} cⁿ a_n` by one term:
if the entering term `cᴺ a_N` is at most the leaving term `a_0`, then `c` times the shifted sum
`∑_{n < N} cⁿ a_{n+1}` is at most the original. This is the one-step contraction of the averaged
norms that build adapted metrics on hyperbolic sets.

`Finset.sum_mul_div_sum_nonneg` shows that a weighted mean of nonnegative values with
nonnegative weights is nonnegative, even when the weights sum to zero. The proof of the
weighted Hardy inequality uses this bound.

`Finset.sum_div_card_mem_Icc` shows that the mean of finitely many numbers in `[0, 1]` lies in
`[0, 1]`, even when there are none.

`TauCeti.pos_of_prod_range_nonneg_of_forall_ne_zero`: if the partial products of a sequence are
nonnegative up to length `m` and its first `m` terms do not vanish, then these terms are positive.

`TauCeti.forall_pos_or_exists_eq_zero_of_prod_range_nonneg`: if every partial product
`∏ k < n, f k` of a sequence is nonnegative, then either every term is
positive or some term vanishes. The first nonpositive term cannot be negative, since the partial
product before it is positive.

`TauCeti.sub_one_mul_sum_Ico_add_le_of_mul_le` derives the finite-horizon telescoping bound
`(c - 1) * ∑ j ∈ Finset.Ico M m, f j + f M ≤ f m` for a sequence `f : ℕ → R` in a preordered,
not necessarily associative ring with monotone addition satisfying `c * f k ≤ f (k + 1)` on
`Finset.Ico M m` (`M ≤ m`).

`TauCeti.map_sum_le_pow_mul_of_card_le_two_pow` bounds a function `f` with
`f (x + y) ≤ κ * max (f x) (f y)`, `κ ≥ 0`, at a finite sum: if `f` is at most `B` at `0` and at
each of at most `2 ^ j` terms, it is at most `κ ^ j * B` at their sum. The terms are added in pairs,
along a balanced binary tree of depth `j`.

`TauCeti.sum_mul_le_of_bipartition_gap` bounds `∑ k ∈ S, L k * u k` for a zero-sum family `L`,
nonnegative on `p` and nonpositive on `¬p`, when `u` jumps by at least `δ` from `p` to `¬p`.

`TauCeti.sq_sum_div_eq_sum_sq_div_iff` is the equality case of Bergström's inequality (also called
Sedrakyan's or Titu's lemma) `Finset.sq_sum_div_le_sum_sq_div`: in a linearly ordered semifield
with `ExistsAddOfLE`, if `b > 0` on `s`, then `(∑ a i) ^ 2 / ∑ b i = ∑ a i ^ 2 / b i` if and only
if `a i = c * b i` on `s` for some `c`. For nonempty `s` the constant is then necessarily
`c = (∑ a i) / ∑ b i`, since summing `a i = c * b i` gives `∑ a i = c * ∑ b i` with `∑ b i > 0`.
Over a field, `Finset.sum_sq_div_sub_sq_sum_div` measures how far the inequality is from equality:
the deficit is the weighted sum of squared residuals `∑ (a i - c * b i) ^ 2 / b i` for that `c`.

## References

* M. Lipnowski and J. Tsimerman, *How large is A_g(𝔽_q)?*, Duke Math. J. 167 (2018),
  3403–3453, arXiv:1511.02212, Lemma 5.9: the convex concentration inequality.

For the equality case of Bergström's inequality, the Cauchy-Schwarz equality case
`DLMF.AlgebraicAnalytic.sq_sum_mul_eq_iff` of lean-DLMF
(<https://github.com/bjbraams/lean-DLMF>, `DLMF/AlgebraicAnalytic/Calculus/Inequalities.lean`)
was consulted.
-/

public section

namespace Finset

/-- The absolute value of a bilinear sum is at most the entrywise coefficient bound
times upper bounds for the two sums of absolute values. -/
theorem abs_sum_sum_mul_mul_le {ι κ R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (s : Finset ι) (t : Finset κ) (B : ι → κ → R) (V : ι → R) (W : κ → R) {C a c : R}
    (hB : ∀ i ∈ s, ∀ j ∈ t, |B i j| ≤ C) (hC : 0 ≤ C)
    (hV : (∑ i ∈ s, |V i|) ≤ a) (hW : (∑ j ∈ t, |W j|) ≤ c) :
    |∑ i ∈ s, ∑ j ∈ t, B i j * V i * W j| ≤ C * a * c := by
  calc
    _ ≤ ∑ i ∈ s, |∑ j ∈ t, B i j * V i * W j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, |B i j * V i * W j| :=
      sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, C * |V i| * |W j| := by
      refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hB i hi j hj) (abs_nonneg _)) (abs_nonneg _)
    _ = C * (∑ i ∈ s, |V i|) * ∑ j ∈ t, |W j| := by
      simp only [← mul_sum, ← sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hV hC) hW
      (sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg hC ((sum_nonneg fun _ _ ↦ abs_nonneg _).trans hV))

/-- An entrywise coefficient bound controls the absolute value of a quadratic sum over `s` by
the coefficient bound times the cardinality of `s` times the sum of squared coordinates. -/
theorem abs_sum_sum_mul_mul_le_card_mul_sum_sq {ι R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) (A : ι → ι → R) (u : ι → R) {C : R}
    (hA : ∀ i ∈ s, ∀ j ∈ s, |A i j| ≤ C) :
    |∑ i ∈ s, ∑ j ∈ s, A i j * u i * u j| ≤ C * (s.card : R) * ∑ i ∈ s, u i ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hC : 0 ≤ C := (abs_nonneg _).trans (hA i hi i hi)
  have hs : (∑ j ∈ s, |u j|) ^ 2 ≤ (s.card : R) * ∑ j ∈ s, u j ^ 2 := by
    simpa only [sq_abs] using sq_sum_le_card_mul_sum_sq (s := s) (f := fun j ↦ |u j|)
  calc
    _ ≤ C * (∑ j ∈ s, |u j|) * ∑ j ∈ s, |u j| :=
      s.abs_sum_sum_mul_mul_le s A u u hA hC le_rfl le_rfl
    _ ≤ _ := by rw [mul_assoc, ← pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_left hs hC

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

/-- The product of `1 - a i` bounds one minus the sum of the terms `a i ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod {ι R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (t : Finset ι) (a : ι → R) (ha₀ : ∀ i ∈ t, 0 ≤ a i) (ha₁ : ∀ i ∈ t, a i ≤ 1) :
    1 - ∑ i ∈ t, a i ≤ ∏ i ∈ t, (1 - a i) := by
  have h := Multiset.one_sub_prod_map_one_sub_le_sum (s := t.val.map a)
    (Multiset.forall_mem_map_iff.2 ha₀) (Multiset.forall_mem_map_iff.2 ha₁)
  rw [Multiset.map_map] at h
  exact sub_le_comm.1 h

/-- If a sum `∑ i ∈ s, w i * c i ^ 2` with nonnegative weights vanishes, then every product
`w i * c i` vanishes. -/
theorem mul_eq_zero_of_sum_mul_sq_eq_zero {ι R : Type*} [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {s : Finset ι} {w c : ι → R}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∑ i ∈ s, w i * c i ^ 2 = 0) : ∀ i ∈ s, w i * c i = 0 := by
  intro i hi
  rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (hw j hj) (sq_nonneg _)).1 h i hi) with h0 | h0
  · rw [h0, zero_mul]
  · rw [pow_eq_zero_iff two_ne_zero |>.1 h0, mul_zero]

/-- The sum of squares of nonnegative elements is at most their sum times a common
upper bound. -/
theorem sum_sq_le_sum_mul {ι R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {s : Finset ι} {f : ι → R} {δ : R}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hδ : ∀ i ∈ s, f i ≤ δ) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) * δ := by
  rw [sum_mul]
  exact sum_le_sum fun i hi ↦ by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left (hδ i hi) (hf i hi)

/-- **Convex concentration inequality.** If nonnegative elements `f i` each make up at most the
fraction `ε` of their sum `g`, then the sum of their squares is at most
`(ε ^ 2 + (1 - ε) ^ 2) * g ^ 2`. For `1 / 2 ≤ ε ≤ 1` this is attained by two elements `ε * g`
and `(1 - ε) * g`. No bound on `ε` is needed: for `ε < 1 / 2` the constant exceeds `1 / 2`, and
for `ε > 1` it exceeds `1`.

This is Lemma 5.9 of Lipnowski and Tsimerman, *How large is A_g(𝔽_q)?*. -/
theorem sum_sq_le_of_le_mul_sum {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : Finset ι} {f : ι → R} {ε : R} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hε : ∀ i ∈ s, f i ≤ ε * ∑ j ∈ s, f j) :
    ∑ i ∈ s, f i ^ 2 ≤ (ε ^ 2 + (1 - ε) ^ 2) * (∑ i ∈ s, f i) ^ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  -- Compare with a largest element `M = f i₀`: the sum of squares is at most `M * g`, and also
  -- at most `M ^ 2 + (g - M) ^ 2`, as the other elements sum to `g - M`.
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hs
  have h₁ : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) * f i₀ := sum_sq_le_sum_mul hf hmax
  have h₂ : ∑ i ∈ s, f i ^ 2 ≤ f i₀ ^ 2 + (∑ i ∈ s, f i - f i₀) ^ 2 := by
    rw [← add_sum_erase s _ hi₀, ← add_sum_erase s _ hi₀, add_sub_cancel_left]
    gcongr
    exact sum_sq_le_sq_sum_of_nonneg fun i hi ↦ hf i (mem_of_mem_erase hi)
  have h₀ := hf i₀ hi₀
  have hε₀ := hε i₀ hi₀
  rcases le_or_gt (2 * f i₀) (∑ i ∈ s, f i) with h | h
  · -- A largest element of at most half the sum: the bound `M * g ≤ g ^ 2 / 2` suffices.
    nlinarith [mul_nonneg (sq_nonneg (2 * ε - 1)) (sq_nonneg (∑ i ∈ s, f i))]
  · -- Otherwise `M ^ 2 + (g - M) ^ 2` increases with `M` on `[g / 2, ε * g]`.
    nlinarith [mul_nonneg (sub_nonneg.2 hε₀) (by linarith : (0 : R) ≤ ε * ∑ i ∈ s, f i +
      f i₀ - ∑ i ∈ s, f i)]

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

/-- If `|f i| ≤ g i` and `0 < g i` for every `i ∈ s`, with `|f i| < g i` for some `i ∈ s`, then
`|∏ i ∈ s, f i| < ∏ i ∈ s, g i`. Unlike in `Finset.prod_lt_prod₀`, the smaller factors `|f i|` may
vanish. -/
theorem abs_prod_lt_prod {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {s : Finset ι} {f g : ι → R} (hg : ∀ i ∈ s, 0 < g i) (hle : ∀ i ∈ s, |f i| ≤ g i)
    (hlt : ∃ i ∈ s, |f i| < g i) : |∏ i ∈ s, f i| < ∏ i ∈ s, g i := by
  classical
  obtain ⟨i, hi, hilt⟩ := hlt
  rw [abs_prod, ← prod_erase_mul s _ hi, ← prod_erase_mul s g hi]
  exact mul_lt_mul'
    (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ hle j (mem_of_mem_erase hj)) hilt
    (abs_nonneg _) (prod_pos fun j hj ↦ hg j (mem_of_mem_erase hj))

/-- For positive `c i`, the polynomial `p(x) = ∏ i ∈ s, (x + c i)` satisfies `0 < p(x) + p(-x)` for
every `x`. -/
theorem prod_add_add_prod_neg_add_pos {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Finset ι} {c : ι → R} (hc : ∀ i ∈ s, 0 < c i) (x : R) :
    0 < ∏ i ∈ s, (x + c i) + ∏ i ∈ s, (-x + c i) := by
  wlog hx : 0 ≤ x generalizing x
  · simpa [add_comm] using this (-x) (by linarith)
  have hpos : ∀ i ∈ s, 0 < x + c i := fun i hi ↦ add_pos_of_nonneg_of_pos hx (hc i hi)
  rcases hx.eq_or_lt with rfl | hx
  · simpa using prod_pos hc
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  have hlt : ∀ i ∈ s, |-x + c i| < x + c i := fun i hi ↦
    abs_lt.2 ⟨by linarith [hc i hi], by linarith⟩
  linarith [(abs_lt.1 (abs_prod_lt_prod hpos (fun i hi ↦ (hlt i hi).le) ⟨i, hi, hlt i hi⟩)).1]

/-- A nonzero sum `∑ j ∈ s, c j * w j` with nonnegative weights `w` has a term with positive
weight whose coefficient has the sign of the sum. -/
theorem exists_pos_sign_eq_of_sum_mul_ne_zero {ι R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {s : Finset ι} {c w : ι → R}
    (hw : ∀ j ∈ s, 0 ≤ w j) (h : ∑ j ∈ s, c j * w j ≠ 0) :
    ∃ j ∈ s, 0 < w j ∧ SignType.sign (c j) = SignType.sign (∑ j ∈ s, c j * w j) := by
  wlog hpos : 0 < ∑ j ∈ s, c j * w j generalizing c
  · have hneg : 0 < ∑ j ∈ s, -c j * w j := by
      simpa [neg_mul, sum_neg_distrib] using h.lt_or_gt.resolve_right hpos
    obtain ⟨j, hj, hb, hs⟩ := this (by rw [← neg_ne_zero]; simpa using h) hneg
    refine ⟨j, hj, hb, neg_injective ?_⟩
    simpa only [neg_mul, sum_neg_distrib, Left.sign_neg] using hs
  obtain ⟨j, hj, hlt⟩ := exists_lt_of_sum_lt (f := 0) (g := fun j ↦ c j * w j) (by simpa using hpos)
  obtain ⟨hc, hb⟩ := (pos_and_pos_or_neg_and_neg_of_mul_pos hlt).resolve_right
    fun h' ↦ h'.2.not_ge (hw j hj)
  exact ⟨j, hj, hb, by rw [sign_pos hc, sign_pos hpos]⟩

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

/-- A weighted mean of nonnegative values with nonnegative weights is nonnegative,
including when the weights sum to zero. -/
theorem sum_mul_div_sum_nonneg {ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    [IsStrictOrderedRing K] {s : Finset ι} {w a : ι → K} (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 0 ≤ (∑ i ∈ s, w i * a i) / ∑ i ∈ s, w i :=
  div_nonneg (sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (ha i hi)) (sum_nonneg hw)

/-- The mean of finitely many numbers in `[0, 1]` lies in `[0, 1]`, including for the empty family,
whose mean is `0`. -/
theorem sum_div_card_mem_Icc {ι K : Type*} [DivisionSemiring K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) {a : ι → K} (ha : ∀ i ∈ s, a i ∈ Set.Icc 0 1) :
    (∑ i ∈ s, a i) / #s ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (sum_nonneg fun i hi ↦ (ha i hi).1) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (by simpa using sum_le_card_nsmul s a 1 fun i hi ↦ (ha i hi).2)
      (Nat.cast_nonneg _)⟩

/-- **A `2 × 2` Cauchy–Binet inequality.** If for all `i, j ∈ s` the `2 × 2` minors
`u₁ i * u₂ j - u₁ j * u₂ i` and `v₁ i * v₂ j - v₁ j * v₂ i` have a nonnegative product, then the
minor `(∑ u₁ v₁) (∑ u₂ v₂) - (∑ u₁ v₂) (∑ u₂ v₁)` of the sums is nonnegative. Twice that minor is
the sum of these products over all `i, j ∈ s`. -/
theorem sum_mul_sum_le_sum_mul_sum_of_nonneg_minors {ι R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) (u₁ u₂ v₁ v₂ : ι → R)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (u₁ i * u₂ j - u₁ j * u₂ i) * (v₁ i * v₂ j - v₁ j * v₂ i)) :
    (∑ i ∈ s, u₁ i * v₂ i) * (∑ i ∈ s, u₂ i * v₁ i) ≤
      (∑ i ∈ s, u₁ i * v₁ i) * (∑ i ∈ s, u₂ i * v₂ i) := by
  set G : ι → ι → R := fun i j ↦ u₁ i * v₁ i * (u₂ j * v₂ j) - u₁ i * v₂ i * (u₂ j * v₁ j)
  have hG : ∑ i ∈ s, ∑ j ∈ s, G i j =
      (∑ i ∈ s, u₁ i * v₁ i) * (∑ i ∈ s, u₂ i * v₂ i) -
        (∑ i ∈ s, u₁ i * v₂ i) * (∑ i ∈ s, u₂ i * v₁ i) := by
    simp only [G, sum_sub_distrib, sum_mul_sum]
  -- each product of minors is `G i j + G j i`
  have hsum : ∑ i ∈ s, ∑ j ∈ s, (u₁ i * u₂ j - u₁ j * u₂ i) * (v₁ i * v₂ j - v₁ j * v₂ i) =
      2 * ∑ i ∈ s, ∑ j ∈ s, G i j := by
    rw [two_mul]
    nth_rw 2 [sum_comm]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by simp only [G]; ring
  have h0 : 0 ≤ 2 * ∑ i ∈ s, ∑ j ∈ s, G i j :=
    hsum ▸ sum_nonneg fun i hi ↦ sum_nonneg fun j hj ↦ h i hi j hj
  exact sub_nonneg.1 (hG ▸ nonneg_of_mul_nonneg_right h0 two_pos)

/-- **Shifting a weighted sum by one term.** If the entering term is dominated by the leaving one,
`cᴺ a_N ≤ a_0`, then `c ∑_{n < N} cⁿ a_{n+1} ≤ ∑_{n < N} cⁿ a_n`. -/
theorem mul_sum_range_pow_mul_succ_le {K : Type*} [CommSemiring K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] (c : K) (a : ℕ → K) {N : ℕ} (h : c ^ N * a N ≤ a 0) :
    c * ∑ n ∈ range N, c ^ n * a (n + 1) ≤ ∑ n ∈ range N, c ^ n * a n := by
  refine le_of_add_le_add_right (a := a 0) ?_
  calc c * ∑ n ∈ range N, c ^ n * a (n + 1) + a 0
      = ∑ n ∈ range (N + 1), c ^ n * a n := by
        rw [sum_range_succ', mul_sum, pow_zero, one_mul]
        exact congrArg (· + a 0) (sum_congr rfl fun n _ ↦ by ring)
    _ = ∑ n ∈ range N, c ^ n * a n + c ^ N * a N := sum_range_succ _ _
    _ ≤ ∑ n ∈ range N, c ^ n * a n + a 0 := by gcongr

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

/-- If the partial products of a sequence are nonnegative up to length `m` and no term
of index less than `m` vanishes, then these terms are positive. -/
theorem pos_of_prod_range_nonneg_of_forall_ne_zero {R : Type*} [CommMonoidWithZero R]
    [PartialOrder R] [NoZeroDivisors R] [Nontrivial R] [PosMulReflectLE R]
    {f : ℕ → R} {m : ℕ} (h : ∀ n ≤ m, 0 ≤ ∏ k ∈ range n, f k)
    (h₀ : ∀ k < m, f k ≠ 0) {k : ℕ} (hk : k < m) : 0 < f k := by
  have hp : 0 < ∏ i ∈ range k, f i :=
    (h k hk.le).lt_of_ne' (prod_ne_zero_iff.2 fun i hi ↦ h₀ i ((mem_range.1 hi).trans hk))
  have hnext := h (k + 1) hk
  rw [prod_range_succ, ← mul_zero (∏ i ∈ range k, f i)] at hnext
  exact (le_of_mul_le_mul_left hnext hp).lt_of_ne' (h₀ k hk)

/-- If every partial product of a sequence is nonnegative, then either every term is positive
or some term vanishes. -/
theorem forall_pos_or_exists_eq_zero_of_prod_range_nonneg {R : Type*} [CommMonoidWithZero R]
    [PartialOrder R] [NoZeroDivisors R] [Nontrivial R] [PosMulReflectLE R]
    {f : ℕ → R} (h : ∀ n, 0 ≤ ∏ k ∈ range n, f k) :
    (∀ k, 0 < f k) ∨ ∃ k, f k = 0 := by
  by_cases hex : ∃ k, f k = 0
  · exact .inr hex
  · exact .inl fun k ↦ pos_of_prod_range_nonneg_of_forall_ne_zero (fun n _ ↦ h n)
      (fun j _ hj ↦ hex ⟨j, hj⟩) k.lt_succ_self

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

/-- Let `κ ≥ 0`. If `f (x + y) ≤ κ * max (f x) (f y)` for all `x` and `y`, and `f 0 ≤ B`, then `f`
is at most `κ ^ j * B` at a sum of at most `2 ^ j` terms on each of which it is at most `B`. -/
theorem map_sum_le_pow_mul_of_card_le_two_pow {α S T : Type*} [AddCommMonoid S] [Semiring T]
    [LinearOrder T] [IsOrderedRing T] {f : S → T} {κ B : T} (hκ : 0 ≤ κ)
    (hadd : ∀ x y, f (x + y) ≤ κ * max (f x) (f y)) (h0 : f 0 ≤ B) {j : ℕ} {s : Finset α}
    (hs : #s ≤ 2 ^ j) {z : α → S} (hz : ∀ i ∈ s, f (z i) ≤ B) :
    f (∑ i ∈ s, z i) ≤ κ ^ j * B := by
  classical
  induction j generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using h0
    · obtain ⟨a, rfl⟩ := card_eq_one.1 (le_antisymm (by simpa using hs) hne.card_pos)
      simpa using hz a (mem_singleton_self a)
  | succ j ih =>
    -- Split `s` into two halves `t` and `s \ t`.
    obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (Nat.div_le_self #s 2)
    have hst : #(s \ t) = #s - #s / 2 := by rw [card_sdiff_of_subset hts, ht]
    rw [← sum_sdiff hts, pow_succ', mul_assoc]
    refine (hadd _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hκ)
    · exact ih (by omega) fun i hi ↦ hz i (sdiff_subset hi)
    · exact ih (by omega) fun i hi ↦ hz i (hts hi)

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

end TauCeti
