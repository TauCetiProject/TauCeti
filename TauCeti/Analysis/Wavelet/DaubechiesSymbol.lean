/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Data.Nat.Choose.Sum

/-!
# Products of the second factor of a Daubechies symbol

The symbol of a Daubechies mask of order `N` factors as `m(ξ) = ((1 + e^{-2πiξ}) / 2)ᴺ L(ξ)` with
`|L(ξ)|² = P_N(sin² (πξ))`, where `P_N(y) = ∑_{k < N} C(N + k - 1, k) yᵏ`. The Fourier transform of
the scaling function is the infinite product `∏_{j ≥ 1} m(ξ / 2ʲ)`, up to a constant. In it the
first factors give the decay `|ξ|^{-N}`, and the growth of the products `L(ξ) L(2ξ) ⋯ L(2ʳ⁻¹ξ)`
measures how much of this decay is lost. This file bounds those products.

The supremum of `|L|` alone would leave an order of decay that grows only like `log N`, since
`|L(1/2)|² = P_N(1) = C(2N - 1, N)`. Doubling the angle maps `y = sin² (πξ)` to `4y(1 - y)`, whose
fixed point in `(0, 1]` is `3/4`. A value `y > 3/4`, where `P_N(y)` is large, is therefore followed
by a value below `3/4`, and the product of the two values of `P_N` is at most `(3^{N-1})²`. Hence
the geometric mean of `|L|` along blocks of a fixed length is at most `3^{(N-1)/2}`, which leaves
decay of order `N - (N - 1) log₂ 3 / 2`.

## Main results

* `TauCeti.sum_range_choose_mul_pow_le`: `P_N(y) ≤ (4y)^{N-1}` for `y ≥ 1/2`, with strict
  inequality for `y > 1/2` and `N ≥ 2` (`TauCeti.sum_range_choose_mul_pow_lt`).
* `TauCeti.prod_sin_two_pow_mul_sq_le`: a bound `b aʳ` for the products of `f(sin² (2ʲx))` over
  `j ≤ r`, for a function `f` bounded by `a` on `[0, 3/4]`, by `b` on `[0, 1]`, and with
  `f(y) f(4y(1 - y)) ≤ a²` on `[3/4, 1]`.
* `TauCeti.prod_sum_range_choose_mul_sin_sq_pow_le`: the products of `P_N(sin² (2ʲx))` over `j ≤ r`
  are at most `(4 · 3ʳ)^{N-1}`.
* `TauCeti.norm_prod_two_pow_mul_le`: the products of `L(2ʲξ)` over `j ≤ r` are at most
  `(2 · √3ʳ)^{N-1}` in norm.
* `TauCeti.exists_forall_norm_prod_two_pow_mul_le`: for some `r ≥ 1` the products of `r` consecutive
  factors `L(2ʲξ)` are at most `(√3^{N-1})ʳ` in norm, uniformly in `ξ`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.10, Theorem 2.10.1.
* I. Daubechies, *Ten Lectures on Wavelets*, CBMS-NSF Regional Conference Series in Applied
  Mathematics 61, SIAM, 1992, §7.1.
-/

public section

open Finset Real

namespace TauCeti

/-- The expansion of `(4y)ⁿ` whose terms dominate those of `P_{n+1}(y)` for `y ≥ 1/2`. -/
private theorem four_mul_pow_eq_sum {K : Type*} [CommSemiring K] (n : ℕ) (y : K) :
    (4 * y) ^ n =
      ∑ k ∈ range (n + 1), ((n + 1 + k - 1).choose k : K) * ((2 * y) ^ (n - k) * y ^ k) := by
  have h := (Commute.refl y).sum_range_add_choose_mul_pow_mul_add_pow n n
  have hchoose : ∑ i ∈ range (n + 1), ((n + n + 1).choose i : K) = 4 ^ n := by
    rw [← two_mul]
    simpa using congrArg (Nat.cast (R := K)) (Nat.sum_range_choose_halfway n)
  rw [mul_pow, ← hchoose, sum_mul]
  refine (sum_congr rfl fun i hi ↦ ?_).trans (h.symm.trans (sum_congr rfl fun k _ ↦ ?_))
  · rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.1 hi)]
  · rw [show n + 1 + k - 1 = n + k by omega, two_mul]
    ring

/-- The polynomial `P_N(y) = ∑_{k < N} C(N + k - 1, k) yᵏ` is at most `(4y)^{N-1}` for `y ≥ 1/2`.
There is equality at `y = 1/2` for `N ≥ 1`. -/
theorem sum_range_choose_mul_pow_le {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] (N : ℕ) {y : K} (hy : 1 / 2 ≤ y) :
    ∑ k ∈ range N, ((N + k - 1).choose k : K) * y ^ k ≤ (4 * y) ^ (N - 1) := by
  obtain _ | n := N
  · simp
  rw [Nat.add_sub_cancel, four_mul_pow_eq_sum]
  gcongr with k
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((div_le_iff₀' two_pos).1 hy))

/-- The polynomial `P_N(y) = ∑_{k < N} C(N + k - 1, k) yᵏ`, `N ≥ 2`, is less than `(4y)^{N-1}` for
`y > 1/2`. -/
theorem sum_range_choose_mul_pow_lt {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {N : ℕ} (hN : 2 ≤ N) {y : K} (hy : 1 / 2 < y) :
    ∑ k ∈ range N, ((N + k - 1).choose k : K) * y ^ k < (4 * y) ^ (N - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hy2 : 1 < 2 * y := (div_lt_iff₀' two_pos).1 hy
  rw [show n + 2 - 1 = n + 1 from rfl, four_mul_pow_eq_sum]
  refine sum_lt_sum (fun k _ ↦ ?_) ⟨0, by simp, ?_⟩
  · gcongr
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hy2.le)
  · simpa using one_lt_pow₀ hy2 n.succ_ne_zero

/-- `P_N` is monotone on `[0, ∞)`. -/
private theorem sum_range_choose_mul_pow_mono (N : ℕ) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * y ^ k ≤
      ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * z ^ k := by
  gcongr

/-- `P_N(4y(1 - y)) ≤ (9 / (4y))^{N-1}` for `y ∈ [3/4, 1]`. -/
private theorem sum_range_choose_mul_four_mul_pow_le (N : ℕ) {y : ℝ} (hy : 3 / 4 ≤ y)
    (hy1 : y ≤ 1) :
    ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (4 * y * (1 - y)) ^ k ≤
      (9 / (4 * y)) ^ (N - 1) := by
  have hy0 : 0 < 4 * y := by linarith
  -- `P_N(z) ≤ P_N(max z (1/2)) ≤ (4 max z (1/2))^{N-1}` for `z = 4y(1 - y)`
  refine (sum_range_choose_mul_pow_mono N (mul_nonneg hy0.le (by linarith))
    (le_max_left _ (1 / 2))).trans ((sum_range_choose_mul_pow_le N (le_max_right _ _)).trans ?_)
  gcongr
  rw [le_div_iff₀ hy0]
  obtain h | h := max_choice (4 * y * (1 - y)) (1 / 2)
  · -- `9 - 64 y² (1 - y) = (4y - 3) (16y² - 4y - 3)`
    rw [h]
    nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy)) (sub_nonneg.2 hy)]
  · rw [h]
    linarith

/-- `P_N(y) P_N(4y(1 - y)) < (3^{N-1})²` on `[3/4, 1]` for `N ≥ 2`. -/
private theorem sum_range_choose_mul_sum_range_choose_lt {N : ℕ} (hN : 2 ≤ N) {y : ℝ}
    (hy : 3 / 4 ≤ y) (hy1 : y ≤ 1) :
    (∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * y ^ k) *
      ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (4 * y * (1 - y)) ^ k < (3 ^ (N - 1)) ^ 2 := by
  have hy0 : 0 < 4 * y := by linarith
  calc _ < (4 * y) ^ (N - 1) * (9 / (4 * y)) ^ (N - 1) :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (sum_range_choose_mul_pow_lt hN (by linarith))
          (sum_range_choose_mul_four_mul_pow_le N hy hy1)
          (sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) k))
          (by positivity)
    _ = (3 ^ (N - 1)) ^ 2 := by
        rw [← mul_pow, mul_div_cancel₀ _ hy0.ne', pow_right_comm]
        norm_num

/-- `P_N(y) P_N(4y(1 - y)) ≤ (3^{N-1})²` on `[3/4, 1]`. -/
private theorem sum_range_choose_mul_sum_range_choose_le (N : ℕ) {y : ℝ} (hy : 3 / 4 ≤ y)
    (hy1 : y ≤ 1) :
    (∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * y ^ k) *
      ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (4 * y * (1 - y)) ^ k ≤ (3 ^ (N - 1)) ^ 2 := by
  obtain rfl | rfl | hN : N = 0 ∨ N = 1 ∨ 2 ≤ N := by omega
  · simp
  · simp
  · exact (sum_range_choose_mul_sum_range_choose_lt hN hy hy1).le

/-- **Products along the doubling map.** Let `f ≥ 0` be bounded by `b` on `[0, 1]` and by `a` on
`[0, 3/4]`, and let `f(y) f(4y(1 - y)) ≤ a²` on `[3/4, 1]`. Then the product of the values of `f` at
`sin² x, sin² (2x), …, sin² (2ʳx)` is at most `b aʳ`. Here `4y(1 - y) = sin² (2x)` for
`y = sin² x`, and `3/4` is the fixed point of this map in `(0, 1]`. -/
theorem prod_sin_two_pow_mul_sq_le {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ y ∈ Set.Icc 0 1, 0 ≤ f y)
    (hb : ∀ y ∈ Set.Icc 0 1, f y ≤ b) (ha : ∀ y ∈ Set.Icc 0 (3 / 4), f y ≤ a)
    (hfa : ∀ y ∈ Set.Icc (3 / 4) 1, f y * f (4 * y * (1 - y)) ≤ a ^ 2) (r : ℕ) (x : ℝ) :
    ∏ j ∈ range (r + 1), f (sin (2 ^ j * x) ^ 2) ≤ b * a ^ r := by
  have hmem (x : ℝ) : sin x ^ 2 ∈ Set.Icc 0 1 := ⟨sq_nonneg _, sin_sq_le_one x⟩
  have hdouble (x : ℝ) : sin (2 * x) ^ 2 = 4 * sin x ^ 2 * (1 - sin x ^ 2) := by
    rw [sin_two_mul, ← cos_sq']
    ring
  have ha0 : 0 ≤ a := (hf 0 (by simp)).trans (ha 0 (by norm_num))
  have hb0 : 0 ≤ b := (hf 0 (by simp)).trans (hb 0 (by simp))
  have hshift (n : ℕ) (x : ℝ) : ∏ j ∈ range (n + 1), f (sin (2 ^ j * x) ^ 2) =
      (∏ j ∈ range n, f (sin (2 ^ j * (2 * x)) ^ 2)) * f (sin x ^ 2) := by
    simp [prod_range_succ', pow_succ, mul_assoc]
  induction r using Nat.twoStepInduction generalizing x with
  | zero => simpa using hb _ (hmem x)
  | one =>
    rw [hshift 1, prod_range_one, pow_zero, one_mul, pow_one]
    obtain h | h := le_total (sin x ^ 2) (3 / 4)
    · exact mul_le_mul (hb _ (hmem _)) (ha _ ⟨sq_nonneg _, h⟩) (hf _ (hmem x)) hb0
    · rw [mul_comm b]
      refine mul_le_mul (ha _ ⟨sq_nonneg _, ?_⟩) (hb _ (hmem x)) (hf _ (hmem x)) ha0
      rw [hdouble]
      nlinarith
  | more r ih ih' =>
    rw [hshift]
    obtain h | h := le_total (sin x ^ 2) (3 / 4)
    · calc _ ≤ b * a ^ (r + 1) * a :=
            mul_le_mul (ih' _) (ha _ ⟨sq_nonneg _, h⟩) (hf _ (hmem x)) (by positivity)
        _ = b * a ^ (r + 2) := by ring
    · rw [hshift, mul_assoc]
      calc _ ≤ b * a ^ r * a ^ 2 := by
            refine mul_le_mul (ih _) ?_ (mul_nonneg (hf _ (hmem _)) (hf _ (hmem x))) (by positivity)
            rw [hdouble, mul_comm]
            exact hfa _ ⟨h, sin_sq_le_one x⟩
        _ = b * a ^ (r + 2) := by ring

/-- If `P_N(3/4) ≤ a` and `P_N(y) P_N(4y(1 - y)) ≤ a²` on `[3/4, 1]`, then the product of the values
of `P_N` at `sin² x, sin² (2x), …, sin² (2ʳx)` is at most `4^{N-1} aʳ`. -/
private theorem prod_sum_range_choose_mul_sin_sq_pow_le_of_le (N : ℕ) {a : ℝ}
    (ha : ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (3 / 4) ^ k ≤ a)
    (ha2 : ∀ y ∈ Set.Icc (3 / 4 : ℝ) 1, (∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * y ^ k) *
      ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (4 * y * (1 - y)) ^ k ≤ a ^ 2)
    (r : ℕ) (x : ℝ) :
    ∏ j ∈ range (r + 1), ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (sin (2 ^ j * x) ^ 2) ^ k ≤
      4 ^ (N - 1) * a ^ r := by
  refine prod_sin_two_pow_mul_sq_le
    (f := fun y ↦ ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * y ^ k)
    (fun y hy ↦ sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy.1 k))
    (fun y hy ↦ ?_) (fun y hy ↦ (sum_range_choose_mul_pow_mono N hy.1 hy.2).trans ha) ha2 r x
  simpa using (sum_range_choose_mul_pow_mono N hy.1 hy.2).trans
    (sum_range_choose_mul_pow_le N (y := 1) (by norm_num))

/-- The product of the values of `P_N(y) = ∑_{k < N} C(N + k - 1, k) yᵏ` at
`sin² x, sin² (2x), …, sin² (2ʳx)` is at most `(4 · 3ʳ)^{N-1}`. -/
theorem prod_sum_range_choose_mul_sin_sq_pow_le (N r : ℕ) (x : ℝ) :
    ∏ j ∈ range (r + 1), ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (sin (2 ^ j * x) ^ 2) ^ k ≤
      (4 * 3 ^ r) ^ (N - 1) := by
  rw [mul_pow, pow_right_comm]
  refine prod_sum_range_choose_mul_sin_sq_pow_le_of_le N ?_
    (fun y hy ↦ sum_range_choose_mul_sum_range_choose_le N hy.1 hy.2) r x
  refine (sum_range_choose_mul_pow_le N (by norm_num)).trans_eq ?_
  norm_num

/-- For some `r ≥ 1` the products of the values of `P_N(y) = ∑_{k < N} C(N + k - 1, k) yᵏ` at
`sin² x, sin² (2x), …, sin² (2ʳ⁻¹x)` are at most `(3^{N-1})ʳ`, for all `x`. -/
theorem exists_forall_prod_sum_range_choose_mul_sin_sq_pow_le (N : ℕ) :
    ∃ r ≠ 0, ∀ x : ℝ,
      ∏ j ∈ range r, ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (sin (2 ^ j * x) ^ 2) ^ k ≤
        (3 ^ (N - 1)) ^ r := by
  obtain hN | hN := lt_or_ge N 2
  · refine ⟨1, one_ne_zero, fun x ↦ ?_⟩
    simpa [show N - 1 = 0 by omega] using prod_sum_range_choose_mul_sin_sq_pow_le N 0 x
  -- By compactness the hypotheses of the previous bound hold with some `a < 3^{N-1}`.
  obtain ⟨a, ha3, ha, ha2⟩ : ∃ a < (3 : ℝ) ^ (N - 1),
      ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (3 / 4) ^ k ≤ a ∧
      ∀ y ∈ Set.Icc (3 / 4 : ℝ) 1, (∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * y ^ k) *
        ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (4 * y * (1 - y)) ^ k ≤ a ^ 2 := by
    obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 (by norm_num : (3 / 4 : ℝ) ≤ 1))
      (f := fun y : ℝ ↦ (∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * y ^ k) *
        ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (4 * y * (1 - y)) ^ k) (by fun_prop)
    refine ⟨max (∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (3 / 4) ^ k) √(_ * _),
      max_lt ?_ ((sqrt_lt' (by positivity)).2
        (sum_range_choose_mul_sum_range_choose_lt hN hz.1 hz.2)), le_max_left _ _,
      fun y hy ↦ (hmax hy).trans (sqrt_le_iff.1 (le_max_right _ _)).2⟩
    refine (sum_range_choose_mul_pow_lt hN (by norm_num)).trans_eq ?_
    norm_num
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 3 ^ (N - 1) / 4 ^ (N - 1) by positivity)
    ((div_lt_one (by positivity)).2 ha3)
  refine ⟨r + 1, r.succ_ne_zero, fun x ↦
    (prod_sum_range_choose_mul_sin_sq_pow_le_of_le N ha ha2 r x).trans ?_⟩
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hr
  rw [mul_comm, pow_succ']
  exact hr.le

variable {A : Type*} [SeminormedCommRing A] {N : ℕ} {L : ℝ → A}

private theorem norm_prod_two_pow_mul_sq_le
    (hL : ∀ ξ, ‖L ξ‖ ^ 2 ≤ ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (sin (π * ξ) ^ 2) ^ k)
    {r : ℕ} (hr : r ≠ 0) (ξ : ℝ) :
    ‖∏ j ∈ range r, L (2 ^ j * ξ)‖ ^ 2 ≤
      ∏ j ∈ range r,
        ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (sin (2 ^ j * (π * ξ)) ^ 2) ^ k := by
  grw [norm_prod_le' _ (nonempty_range_iff.2 hr), ← prod_pow]
  gcongr with j
  simpa only [mul_left_comm] using hL (2 ^ j * ξ)

/-- **Cohen's estimate** for the second factor `L` of a Daubechies symbol of order `N`, for which
`‖L ξ‖² = P_N(sin² (πξ))`: the products `L(ξ) L(2ξ) ⋯ L(2ʳξ)` are at most `(2 · √3ʳ)^{N-1}` in
norm. -/
theorem norm_prod_two_pow_mul_le
    (hL : ∀ ξ, ‖L ξ‖ ^ 2 ≤ ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (sin (π * ξ) ^ 2) ^ k)
    (r : ℕ) (ξ : ℝ) :
    ‖∏ j ∈ range (r + 1), L (2 ^ j * ξ)‖ ≤ (2 * √3 ^ r) ^ (N - 1) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ (4 * 3 ^ r) ^ (N - 1) := (norm_prod_two_pow_mul_sq_le hL r.succ_ne_zero ξ).trans
        (prod_sum_range_choose_mul_sin_sq_pow_le N r _)
    _ = ((2 * √3 ^ r) ^ (N - 1)) ^ 2 := by
        rw [pow_right_comm (2 * √3 ^ r), mul_pow 2, pow_right_comm √3, sq_sqrt zero_le_three]
        norm_num

/-- For the second factor `L` of a Daubechies symbol of order `N` there is a length `r ≥ 1` such
that all products `L(ξ) L(2ξ) ⋯ L(2ʳ⁻¹ξ)` are at most `(√3^{N-1})ʳ` in norm. -/
theorem exists_forall_norm_prod_two_pow_mul_le
    (hL : ∀ ξ, ‖L ξ‖ ^ 2 ≤ ∑ k ∈ range N, ((N + k - 1).choose k : ℝ) * (sin (π * ξ) ^ 2) ^ k) :
    ∃ r ≠ 0, ∀ ξ, ‖∏ j ∈ range r, L (2 ^ j * ξ)‖ ≤ (√3 ^ (N - 1)) ^ r := by
  obtain ⟨r, hr, h⟩ := exists_forall_prod_sum_range_choose_mul_sin_sq_pow_le N
  refine ⟨r, hr, fun ξ ↦ le_of_sq_le_sq ?_ (by positivity)⟩
  refine ((norm_prod_two_pow_mul_sq_le hL hr ξ).trans (h _)).trans_eq ?_
  rw [pow_right_comm _ r, pow_right_comm √3, sq_sqrt zero_le_three]

end TauCeti
