/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Sums and products over the antidiagonals of `ℕ × ℕ`

Identities for sums and products over `Finset.antidiagonal k`, the pairs `(i, j)` with `i + j = k`.

A product over the triples `(a, b, c)` with `a + b + c = n` can be computed by first splitting `n`
as `(a + b) + c` and then `a + b`, or by first splitting `n` as `a + (b + c)` and then `b + c`.
This associativity of the antidiagonal convolution is what makes a comultiplication
`xₙ ↦ ∑_{i + j = n} xᵢ ⊗ xⱼ` coassociative.

A sum over `i + j = n k` whose terms vanish unless `n` divides `i` (and hence `j`) is a sum over
`i + j = k`, by the substitution `(i, j) ↦ (n i, n j)`. A sum over `i + j = n` whose terms vanish
unless `j` is even is a sum over `k ≤ n / 2`, by the substitution `k ↦ (n - 2k, 2k)`. A sum over
`i + j = n` with `i` even of terms depending only on `j` is a sum over the `j ≤ n` congruent to `n`
modulo `2`.

A sum over `a < k < b`, where `b = a + m + 2`, whose terms depend on `k - a` and `b - k` is a sum
over `i + j = m`, by the substitution `i = k - a - 1`, `j = b - k - 1`.

A sum over `i + j = k + 1`, weighted by `k + 1 = i + j`, splits into the parts weighted by `i` and
by `j`, each reindexed over `i + j = k`. It is the step that turns a recursion
`(k + 1) T (k + 1) = D (T k)` for the degree-`k` terms of a formal product, in which the
derivation `D` acts on one factor at a time, into a recursion for the degree-`k` terms of a
double product, as in generating-function arguments.

A product over `i + j = k` splits into its two ends `i < m` and `j < n`, which are disjoint when
`m + n ≤ k + 1`, and the middle. For a convolution this separates the terms in which one of the
two indices is small.

A sum over the triples `(i, p, q)` with `2 i + p + q = k` is a sum over `a + b = k` and
`i ≤ min a b`, by the substitution `a = p + i`, `b = q + i`. It collects the coefficient of
`X ^ a Y ^ b` in the terms `(X Y) ^ i (X + Y) ^ (k - 2 i)`.

The sum over all antidiagonals `i + j = k` with `k < N` is the sum over the triangle `i < N`,
`j < N - i`, so that the inner sum can be evaluated for each fixed `i`. A sum over a rectangle
`i < N`, `j < K` is the sum over the antidiagonals below any `L ≤ min N K` plus the terms with
`i + j ≥ L`; when the antidiagonal sums are `e` at `0` and `0` beyond, as in the order-by-order
equations of a formal inverse, the first part is `e`.

Convolution commutes with shifts: convolving `u` with `q ↦ ∑_{j, r j ≤ q} v j (q - r j)` gives the
sum over `j` of the convolutions of `u` with `v j`, each shifted by `r j`. This computes the
Poincaré series of a sum of shifted pieces tensored with a fixed space.

## Main results

* `Finset.Nat.sum_antidiagonal_iterate_of_apply_eq_zero`: only the right exponent zero
  contributes when the first iterate vanishes.

* `Finset.Nat.prod_antidiagonal_prod_antidiagonal_fst`: associativity of the antidiagonal
  convolution.
* `Finset.Nat.prod_antidiagonal_prod_antidiagonal_cycle` and
  `Finset.Nat.prod_antidiagonal_prod_antidiagonal_swap`: permuting the indices of a product over
  `a + b + c = n`.
* `Finset.Nat.prod_antidiagonal_prod_antidiagonal_fst_swap`: commutativity of the last two indices
  of a product over the triples `(a + b) + c = n`.
* `Finset.Nat.prod_Ioo_eq_prod_antidiagonal`: a product over `a < k < b` of terms in `k - a` and
  `b - k` as a product over an antidiagonal.
* `Finset.Nat.sum_antidiagonal_mul`: a sum over `i + j = n k` supported on `n ∣ i` as a sum over
  `i + j = k`.
* `Finset.Nat.sum_antidiagonal_eq_sum_range_two_mul`: a sum over `i + j = n` supported on even `j`
  as a sum over `k ≤ n / 2`.
* `Finset.Nat.sum_antidiagonal_filter_even_eq_sum_range_filter_modEq`: a sum over `i + j = n` with
  `i` even of terms in `j` as a sum over the `j ≤ n` of the parity of `n`.
* `Finset.Nat.natCast_add_one_smul_sum_antidiagonal_succ`: the weighted split of a sum over
  `i + j = k + 1`.
* `Finset.Nat.prod_antidiagonal_eq_prod_range_mul_prod_Ico_mul_prod_range`: the split of a product
  over `i + j = k` into the ends `i < m` and `j < n` and the middle.
* `Finset.Nat.prod_range_prod_antidiagonal_sub_two_mul`: a product over `2 i + p + q = k` as a
  product over `a + b = k` and `i ≤ min a b`.
* `Finset.Nat.sum_range_sum_antidiagonal`: the sum over the antidiagonals below `N` as a sum over a
  triangle.
* `Finset.Nat.sum_range_sum_range_sub_eq`: the sum over a triangle when the antidiagonal sums
  vanish beyond the first.
* `Finset.Nat.sum_range_sum_range_eq_add`: the split of a sum over a rectangle into the
  antidiagonals below `L` and the remaining terms.
* `Finset.Nat.sum_range_sum_range_sub_sum_range_sub_eq`: the terms of a rectangle that the
  antidiagonals below `K + 1` miss, for families whose second index enters the degree shifted by
  one.
* `Finset.Nat.sum_antidiagonal_mul_sum_filter`: convolution with a sum of shifted families is the
  sum of the shifted convolutions.
-/

public section

namespace Finset.Nat

/-- If a zero-preserving self-map kills `a`, the antidiagonal sum of its iterates
evaluated by zero-preserving maps reduces to the term with right exponent zero. -/
theorem sum_antidiagonal_iterate_of_apply_eq_zero {X M : Type*} [Zero X] [AddCommMonoid M]
    (L : X → X) (hL : L 0 = 0) (a : X) (ha : L a = 0)
    (f : ℕ → X → M) (hf : ∀ i, f i 0 = 0) (n : ℕ) :
    ∑ ij ∈ antidiagonal n, f ij.1 (L^[ij.2] a) = f n a := by
  rw [sum_eq_single_of_mem (n, 0) (by simp)]
  · rfl
  · rintro ⟨i, _ | j⟩ hij hne
    · exact (hne (Prod.ext (by simpa using hij) rfl)).elim
    · simp only [Function.iterate_succ_apply, ha, Function.iterate_fixed hL, hf]

/-- **Associativity of the antidiagonal convolution**: the product over `a + b + c = n` taken as
`(a + b) + c` agrees with the product taken as `a + (b + c)`. -/
@[to_additive /-- **Associativity of the antidiagonal convolution**: the sum over `a + b + c = n`
taken as `(a + b) + c` agrees with the sum taken as `a + (b + c)`. -/]
theorem prod_antidiagonal_prod_antidiagonal_fst {M : Type*} [CommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    ∏ p ∈ antidiagonal n, ∏ q ∈ antidiagonal p.1, f q.1 q.2 p.2 =
      ∏ p ∈ antidiagonal n, ∏ q ∈ antidiagonal p.2, f p.1 q.1 q.2 := by
  rw [prod_sigma', prod_sigma']
  -- reindex the triples: `((a + b, c), (a, b)) ↦ ((a, b + c), (b, c))`
  apply prod_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) <;> aesop (add simp [add_assoc])

variable {M : Type*}

/-- Cyclically permuting the indices of a product over `a + b + c = n`, split as
`a + (b + c)`. -/
@[to_additive /-- Cyclically permuting the indices of a sum over `a + b + c = n`, split as
`a + (b + c)`. -/]
theorem prod_antidiagonal_prod_antidiagonal_cycle [CommMonoid M] (n : ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∏ p ∈ antidiagonal n, ∏ q ∈ antidiagonal p.2, f q.1 q.2 p.1 =
      ∏ p ∈ antidiagonal n, ∏ q ∈ antidiagonal p.2, f p.1 q.1 q.2 := by
  rw [← prod_antidiagonal_prod_antidiagonal_fst, ← prod_antidiagonal_swap]
  rfl

/-- Swapping the last two indices of a product over `a + b + c = n`, split as `a + (b + c)`. -/
@[to_additive /-- Swapping the last two indices of a sum over `a + b + c = n`, split as
`a + (b + c)`. -/]
theorem prod_antidiagonal_prod_antidiagonal_swap [CommMonoid M] (n : ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∏ p ∈ antidiagonal n, ∏ q ∈ antidiagonal p.2, f p.1 q.2 q.1 =
      ∏ p ∈ antidiagonal n, ∏ q ∈ antidiagonal p.2, f p.1 q.1 q.2 :=
  prod_congr rfl fun p _ ↦ prod_antidiagonal_swap (f := fun q ↦ f p.1 q.1 q.2)

/-- A product over the triples `a + b + c = n`, bracketed as `(a + b) + c`, is unchanged by
swapping the roles of `b` and `c`. -/
@[to_additive /-- A sum over the triples `a + b + c = n`, bracketed as `(a + b) + c`, is unchanged
by swapping the roles of `b` and `c`. -/]
theorem prod_antidiagonal_prod_antidiagonal_fst_swap [CommMonoid M] (n : ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∏ p ∈ antidiagonal n, ∏ q ∈ antidiagonal p.1, f q.1 q.2 p.2 =
      ∏ p ∈ antidiagonal n, ∏ q ∈ antidiagonal p.1, f q.1 p.2 q.2 := by
  rw [prod_antidiagonal_prod_antidiagonal_fst n f,
    prod_antidiagonal_prod_antidiagonal_fst n fun a b c ↦ f a c b]
  exact (prod_antidiagonal_prod_antidiagonal_swap n f).symm

/-- A product over the integers strictly between `a` and `b = a + m + 2`, of terms depending on the
distances to `a` and to `b`, is a product over `i + j = m`, the distances being `i + 1` and
`j + 1`. -/
@[to_additive /-- A sum over the integers strictly between `a` and `b = a + m + 2`, of terms
depending on the distances to `a` and to `b`, is a sum over `i + j = m`, the distances being `i + 1`
and `j + 1`. -/]
theorem prod_Ioo_eq_prod_antidiagonal [CommMonoid M] (f : ℕ → ℕ → M) {a b m : ℕ}
    (hab : b = a + m + 2) :
    ∏ k ∈ Ioo a b, f (k - a) (b - k) = ∏ p ∈ antidiagonal m, f (p.1 + 1) (p.2 + 1) := by
  subst hab
  rw [prod_antidiagonal_eq_prod_range_succ fun i j ↦ f (i + 1) (j + 1),
    ← Ico_add_one_left_eq_Ioo, prod_Ico_eq_prod_range]
  refine prod_congr (by congr 1; omega) fun i hi ↦ ?_
  rw [mem_range] at hi
  congr 1 <;> omega

/-- **The two ends and the middle of an antidiagonal.** If `m + n ≤ k + 1`, the ends `i < m` and
`j < n` of the antidiagonal `i + j = k` are disjoint, and a product over `i + j = k` splits into
the products over the two ends and over the middle `m ≤ i < k + 1 - n`. -/
@[to_additive /-- **The two ends and the middle of an antidiagonal.** If `m + n ≤ k + 1`, the ends
`i < m` and `j < n` of the antidiagonal `i + j = k` are disjoint, and a sum over `i + j = k` splits
into the sums over the two ends and over the middle `m ≤ i < k + 1 - n`. -/]
theorem prod_antidiagonal_eq_prod_range_mul_prod_Ico_mul_prod_range [CommMonoid M] {k m n : ℕ}
    (h : m + n ≤ k + 1) (f : ℕ × ℕ → M) :
    ∏ p ∈ antidiagonal k, f p =
      (∏ i ∈ range m, f (i, k - i)) * (∏ i ∈ Ico m (k + 1 - n), f (i, k - i)) *
        ∏ j ∈ range n, f (k - j, j) := by
  rw [prod_antidiagonal_eq_prod_range_succ_mk,
    ← prod_range_mul_prod_Ico (fun i ↦ f (i, k - i)) (by omega : k + 1 - n ≤ k + 1),
    ← prod_range_mul_prod_Ico (fun i ↦ f (i, k - i)) (by omega : m ≤ k + 1 - n)]
  congr 1
  -- The reflection `i = k - j` maps `range n` onto the last block `Ico (k + 1 - n) (k + 1)`.
  have hreflect := prod_Ico_reflect (fun i ↦ f (i, k - i)) 0 (by omega : n ≤ k + 1)
  rw [Nat.Ico_zero_eq_range, Nat.sub_zero] at hreflect
  rw [← hreflect]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Nat.sub_sub_self (by grind)]

/-- **A sum over `i + j = n k` whose terms vanish unless `n ∣ i`** is the sum over `i + j = k` of
the terms at `(n i, n j)`. -/
theorem sum_antidiagonal_mul [AddCommMonoid M] {n : ℕ} (hn : n ≠ 0) (k : ℕ) {f : ℕ × ℕ → M}
    (hf : ∀ p ∈ antidiagonal (n * k), ¬n ∣ p.1 → f p = 0) :
    ∑ p ∈ antidiagonal (n * k), f p = ∑ p ∈ antidiagonal k, f (n * p.1, n * p.2) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (n * p.1, n * p.2)) (antidiagonal k) :=
    fun p _ q _ h ↦ by simp_all [Prod.ext_iff, Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hn)]
  rw [← sum_image hinj]
  refine (sum_subset (fun p hp ↦ ?_) fun p hp hp' ↦ ?_).symm
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    rw [mem_antidiagonal] at hq ⊢
    rw [← mul_add, hq]
  · refine hf p hp fun ⟨c, hc⟩ ↦ hp' (mem_image.2 ⟨(c, k - c), ?_, ?_⟩) <;>
      rw [mem_antidiagonal] at hp
    · have hck : c ≤ k := Nat.le_of_mul_le_mul_left (hc ▸ hp ▸ Nat.le_add_right _ _)
        (Nat.pos_of_ne_zero hn)
      rw [mem_antidiagonal, Nat.add_sub_cancel' hck]
    · rw [Nat.mul_sub, ← hc, ← hp, Nat.add_sub_cancel_left]

/-- **A sum over `i + j = n` whose terms vanish unless `j` is even** is the sum over `k ≤ n / 2` of
the terms at `(n - 2k, 2k)`. -/
theorem sum_antidiagonal_eq_sum_range_two_mul [AddCommMonoid M] (n : ℕ) {f : ℕ × ℕ → M}
    (hf : ∀ p ∈ antidiagonal n, ¬2 ∣ p.2 → f p = 0) :
    ∑ p ∈ antidiagonal n, f p = ∑ k ∈ range (n / 2 + 1), f (n - 2 * k, 2 * k) := by
  rw [← sum_antidiagonal_swap, sum_antidiagonal_eq_sum_range_succ_mk]
  exact sum_range_succ_eq_sum_two_mul fun k hk ↦
    hf _ (mem_antidiagonal.2 (Nat.sub_add_cancel hk)) (by simp)

/-- **A sum over `i + j = n` restricted to even `i`** of terms depending only on `j` is the sum over
the `j ≤ n` congruent to `n` modulo `2`. -/
theorem sum_antidiagonal_filter_even_eq_sum_range_filter_modEq [AddCommMonoid M] (f : ℕ → M)
    (n : ℕ) :
    ∑ p ∈ antidiagonal n with Even p.1, f p.2 = ∑ j ∈ range (n + 1) with j ≡ n [MOD 2], f j := by
  refine sum_nbij' (fun p ↦ p.2) (fun j ↦ (n - j, j)) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_antidiagonal, mem_range] at h ⊢
    grind [Nat.ModEq]
  · intro j h
    simp only [mem_filter, mem_antidiagonal, mem_range] at h ⊢
    grind [Nat.ModEq]
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_antidiagonal] at h
    exact Prod.ext (by dsimp only; omega) rfl
  · simp

/-- Weighting the terms `f (i, j)` with `i + j = k + 1` by `k + 1 = i + j` splits their sum into
the parts weighted by `i` and by `j`, reindexed over `i + j = k`:
`(k + 1) ∑_{i + j = k + 1} f (i, j) = ∑_{i + j = k} ((i + 1) f (i + 1, j) + (j + 1) f (i, j + 1))`.
-/
theorem natCast_add_one_smul_sum_antidiagonal_succ {R : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (f : ℕ × ℕ → M) (k : ℕ) :
    ((k : R) + 1) • ∑ p ∈ antidiagonal (k + 1), f p =
      ∑ p ∈ antidiagonal k, ((p.1 : R) + 1) • f (p.1 + 1, p.2) +
        ∑ p ∈ antidiagonal k, ((p.2 : R) + 1) • f (p.1, p.2 + 1) := by
  have h : ((k : R) + 1) • ∑ p ∈ antidiagonal (k + 1), f p =
      ∑ p ∈ antidiagonal (k + 1), (p.1 : R) • f p +
        ∑ p ∈ antidiagonal (k + 1), (p.2 : R) • f p := by
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← add_smul, ← Nat.cast_add, mem_antidiagonal.1 hp, Nat.cast_add_one]
  rw [h, sum_antidiagonal_succ, sum_antidiagonal_succ']
  simp

/-- A product over the triples `2 i + p + q = k`, of terms in `p + i`, `q + i` and `i`, is a product
over `a + b = k` and `i ≤ min a b`. -/
@[to_additive sum_range_sum_antidiagonal_sub_two_mul
/-- A sum over the triples `2 i + p + q = k`, of terms in `p + i`, `q + i` and `i`, is a sum over
`a + b = k` and `i ≤ min a b`. -/]
theorem prod_range_prod_antidiagonal_sub_two_mul [CommMonoid M] (k : ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∏ i ∈ range (k / 2 + 1), ∏ p ∈ antidiagonal (k - 2 * i), f (p.1 + i) (p.2 + i) i =
      ∏ p ∈ antidiagonal k, ∏ i ∈ range (min p.1 p.2 + 1), f p.1 p.2 i := by
  rw [prod_sigma', prod_sigma']
  refine prod_nbij' (fun a ↦ ⟨(a.2.1 + a.1, a.2.2 + a.1), a.1⟩)
    (fun a ↦ ⟨a.2, (a.1.1 - a.2, a.1.2 - a.2)⟩) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨i, p, q⟩ h
    simp only [mem_sigma, mem_range, mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨⟨p, q⟩, i⟩ h
    simp only [mem_sigma, mem_range, mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨i, p, q⟩ -
    simp
  · rintro ⟨⟨p, q⟩, i⟩ h
    simp only [mem_sigma, mem_range, mem_antidiagonal] at h
    simp [Nat.sub_add_cancel (show i ≤ p by omega), Nat.sub_add_cancel (show i ≤ q by omega)]

/-- The sum over the antidiagonals `i + j = k` with `k < N` is the sum over the triangle
`i < N`, `j < N - i`. -/
theorem sum_range_sum_antidiagonal [AddCommMonoid M] (g : ℕ → ℕ → M) (N : ℕ) :
    ∑ k ∈ range N, ∑ p ∈ antidiagonal k, g p.1 p.2 =
      ∑ i ∈ range N, ∑ j ∈ range (N - i), g i j := by
  simp_rw [sum_antidiagonal_eq_sum_range_succ g]
  exact sum_range_diag_flip N g

/-- If the sum over the antidiagonal `i + j = k` is `e` for `k = 0` and `0` otherwise, then the sum
over the triangle `i < N`, `j < N - i` is `e` for every `N ≠ 0`. -/
theorem sum_range_sum_range_sub_eq [AddCommMonoid M] {g : ℕ → ℕ → M} {e : M}
    (hg : ∀ k, ∑ i ∈ range (k + 1), g i (k - i) = if k = 0 then e else 0) {N : ℕ} (hN : N ≠ 0) :
    ∑ i ∈ range N, ∑ j ∈ range (N - i), g i j = e := by
  rw [← sum_range_diag_flip, sum_congr rfl fun k _ ↦ hg k]
  simp [Nat.pos_of_ne_zero hN]

/-- A sum over the rectangle `i < N`, `j < K` splits into the sum over the antidiagonals below
`L ≤ min N K`, written as the triangle `i < L`, `j < L - i`, and the remaining terms, written as
`j = L - i + l` for `l < K - (L - i)`. -/
theorem sum_range_sum_range_eq_add [AddCommMonoid M] (g : ℕ → ℕ → M) {N K L : ℕ} (hN : L ≤ N)
    (hK : L ≤ K) :
    ∑ i ∈ range N, ∑ j ∈ range K, g i j =
      ∑ i ∈ range L, ∑ j ∈ range (L - i), g i j +
        ∑ i ∈ range N, ∑ l ∈ range (K - (L - i)), g i (L - i + l) := by
  have hsplit (i : ℕ) : ∑ j ∈ range K, g i j =
      ∑ j ∈ range (L - i), g i j + ∑ l ∈ range (K - (L - i)), g i (L - i + l) := by
    rw [← sum_range_add, Nat.add_sub_cancel' (by omega)]
  have hlow : ∑ i ∈ range N, ∑ j ∈ range (L - i), g i j =
      ∑ i ∈ range L, ∑ j ∈ range (L - i), g i j := by
    rw [← Nat.add_sub_cancel' hN, sum_range_add]
    simp
  rw [sum_congr rfl fun i _ ↦ hsplit i, sum_add_distrib, hlow]


/-- Let `f j l k` be indexed by `j < N` and by `l, k`, entering the degree `(l + 1) + k`. For each
`j`, the antidiagonal sums `∑_{l < k} f j l (k - 1 - l)` of the degrees `k ≤ K` contain the terms
with `l < K` and `k < K - l`; the rectangle `l < K`, `k ≤ K` contains in addition the terms with
`l < K` and `K - l ≤ k`, written `k = K - l + i`. Subtracting the rectangle and further terms
`E j k` from the antidiagonal sums leaves minus these additional terms and the `E j k`. -/
theorem sum_range_sum_range_sub_sum_range_sub_eq {M : Type*} [AddCommGroup M]
    (f : ℕ → ℕ → ℕ → M) (E : ℕ → ℕ → M) (N K : ℕ) :
    ∑ k ∈ range (K + 1), ∑ j ∈ range N,
        (∑ l ∈ range k, f j l (k - 1 - l) - ∑ l ∈ range K, f j l k - E j k) =
      -∑ j ∈ range N, ∑ l ∈ range K, ∑ i ∈ range (K + 1 - (K - l)), f j l (K - l + i) -
        ∑ j ∈ range N, ∑ k ∈ range (K + 1), E j k := by
  have h (j : ℕ) : ∑ k ∈ range (K + 1), ∑ l ∈ range k, f j l (k - 1 - l) =
      ∑ l ∈ range K, ∑ k ∈ range (K - l), f j l k := by
    rw [sum_range_succ', range_zero, sum_empty, add_zero, ← sum_range_diag_flip]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by
      rw [show k + 1 - 1 - l = k - l by omega]
  have h' (j : ℕ) : ∑ l ∈ range K, ∑ k ∈ range (K + 1), f j l k =
      ∑ l ∈ range K, ∑ k ∈ range (K - l), f j l k +
        ∑ l ∈ range K, ∑ i ∈ range (K + 1 - (K - l)), f j l (K - l + i) :=
    sum_range_sum_range_eq_add (f j) le_rfl K.le_succ
  rw [sum_comm]
  simp only [sum_sub_distrib, h, sum_comm (s := range (K + 1)) (t := range K), h',
    sub_add_cancel_left, sum_neg_distrib]

/-- **Convolution commutes with shifts.** If `w q` is the sum of the `v j (q - r j)` over the
`j ∈ s` with `r j ≤ q`, then `∑_{p + q = m} u p * w q` is the sum of the convolutions
`∑_{p + q = m - r j} u p * v j q` over the `j ∈ s` with `r j ≤ m`. -/
theorem sum_antidiagonal_mul_sum_filter {R α : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset α) (r : α → ℕ) (u : ℕ → R) (v : α → ℕ → R) (m : ℕ) :
    ∑ x ∈ antidiagonal m, u x.1 * ∑ j ∈ s with r j ≤ x.2, v j (x.2 - r j) =
      ∑ j ∈ s with r j ≤ m, ∑ x ∈ antidiagonal (m - r j), u x.1 * v j x.2 := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · simp only [mul_ite, mul_zero, ← sum_filter]
    rw [antidiagonal_filter_le_snd_of_le hj, sum_map]
    simp
  · refine sum_eq_zero fun x hx ↦ ?_
    rw [ite_eq_right (by have := mem_antidiagonal.1 hx; omega), mul_zero]

end Finset.Nat

namespace TauCeti

open Finset

/-- Omitting the endpoint `(n, 0)` from the antidiagonal gives a sum indexed by `i < n`. -/
theorem sum_antidiagonal_filter_fst_lt_eq_sum_range {M : Type*} [AddCommMonoid M]
    (f : ℕ × ℕ → M) (n : ℕ) :
    ∑ x ∈ antidiagonal n with x.1 < n, f x = ∑ i ∈ range n, f (i, n - i) := by
  rw [sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    ite_eq_right (lt_irrefl n), add_zero]
  exact sum_congr rfl fun i hi ↦ ite_eq_left (mem_range.mp hi)

end TauCeti
