/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Combinatorics.Enumerative.Descent.Class
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.Combinatorics.Enumerative.Eulerian
import TauCeti.GroupTheory.Perm.Parabolic.Poincare

/-!
# Permutations with a periodic descent set, counted by inversions

The **periodic descent polynomial** `f_(n,k)(q) = ∑_w q^inv(w)`
(`TauCeti.periodicDescentPoly`) counts by their number of inversions the permutations `w` of
`Fin n` whose descent positions, counted from `1`, are the multiples of `k` in `{1, …, n - 1}`. For
`k = 2` these are the reverse alternating permutations, `w_1 < w_2 > w_3 < ⋯`, and for `k = 1` only
the decreasing permutation is counted.

The main result is an identity in `ℤ[q]`, for `k, n ≥ 1`,

`∑_(j ≥ 0, k j < n) (-1)^⌊(n - k j - 1)/k⌋ [n kj]_q f_(n-kj,k)(q) = 1`,

where `[n m]_q` is the Gaussian binomial coefficient. It determines the polynomials `f_(n,k)`
recursively. Over a field in which no q-factorial vanishes it is equivalent to Stanley's identity of
power series

`∑_(n ≥ 1) (-1)^⌊(n-1)/k⌋ f_(n,k)(q) xⁿ/[n]_q! =
  (∑_(n ≥ 1) xⁿ/[n]_q!) (∑_(n ≥ 0) x^(kn)/[kn]_q!)⁻¹`,

where `[n]_q!` is the q-factorial. This applies to an indeterminate `q`, and to `q = 1` in
characteristic zero, where the left side is the exponential generating function of the numbers of
these permutations with the signs `(-1)^⌊(n-1)/k⌋`. For `q = 1` and lengths divisible by `k`,
`TauCeti.egf_betaDescent_mul_egf_neg_one_pow` gives the generating function in reciprocal form.

The product `[n kj]_q f_(n-kj,k)(q)` counts by inversions the permutations of `Fin n` that increase
on the first `k j` positions and whose descent positions beyond `k j` are the multiples of `k`
(`TauCeti.sum_pow_card_inversions_mul_standardize`). For `j ≥ 1` these form two classes: the
permutations with descents at exactly the multiples of `k` greater than `k j`, and those with
descents at exactly the multiples of `k` greater than `k (j - 1)`. The second class for `j` is the
first for `j - 1`, so the alternating sum telescopes, and only the identity permutation remains.

## Main definitions

* `TauCeti.periodicDescentPoly n k`: the polynomial `f_(n,k)` in `ℤ[X]`.

## Main results

* `TauCeti.periodicDescentPoly_eq_one_of_le`, `TauCeti.periodicDescentPoly_one_right`: the values
  for `n ≤ k` and for `k = 1`.
* `TauCeti.sum_gaussianBinomial_periodicDescentPoly`: the identity in `ℤ[X]`, with its values
  in any ring (`TauCeti.sum_gaussianBinomial_aeval_periodicDescentPoly`) and at `q = 1`
  (`TauCeti.sum_neg_one_pow_div_mul_choose_mul_betaDescent`).
* `TauCeti.mk_aeval_periodicDescentPoly_div_qFactorial`: Stanley's identity of power series, with
  the cases of an indeterminate (`TauCeti.mk_algebraMap_periodicDescentPoly_div_qFactorial`) and of
  `q = 1` (`TauCeti.egf_neg_one_pow_div_mul_betaDescent`), the latter also over every `ℚ`-algebra,
  as a product (`TauCeti.egf_neg_one_pow_div_mul_betaDescent_mul_egf`).

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, Cambridge Studies in
  Advanced Mathematics 49, Cambridge University Press, 2012, §3.19, Proposition 3.19.4.
* R. P. Stanley, *Binomial posets, Möbius inversion, and permutation enumeration*, J. Combin.
  Theory Ser. A 20 (1976), 336–356.
* AxiomMath/EnumerativeCombinatorics, commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Colin
  Defant, Apache-2.0): `TauCeti.periodicDescentPoly` and the form of the identity of power series
  follow `periodicDescentInvPoly` (`EnumerativeCombinatorics/Definitions.lean`) and
  `mk_periodicDescentInvPoly_eq_mul_inv`
  (`EnumerativeCombinatorics/IncidenceAlgebra/RankSelectedMoebius.lean`) there. The latter is the
  case of `q` the number of elements of a finite field, proved with the Möbius function of a
  binomial poset of subspaces; the proof here is different.
-/

public section

open Finset Polynomial

namespace TauCeti

variable {n k : ℕ}

/-- The **periodic descent polynomial** `f_(n,k)(q) = ∑_w q^inv(w)`: the generating function by the
number of inversions of the permutations `w` of `Fin n` whose descent positions, counted from `1`,
are the multiples of `k` in `{1, …, n - 1}`. -/
noncomputable def periodicDescentPoly (n k : ℕ) : ℤ[X] :=
  ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = {i ∈ Icc 1 (n - 1) | k ∣ i}},
    X ^ #(univ.inversions σ)

/-- `periodicDescentPoly n k` is the sum of `X ^ inv(σ)` over the permutations `σ` of `Fin n` whose
descent positions, counted from `1`, are the multiples of `k` in `{1, …, n - 1}`. -/
theorem periodicDescentPoly_def (n k : ℕ) :
    periodicDescentPoly n k =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = {i ∈ Icc 1 (n - 1) | k ∣ i}},
        X ^ #(univ.inversions σ) :=
  (rfl)

/-- The value of `periodicDescentPoly n k` at an element `q` of a ring is the generating function
`∑_w q^inv(w)`. -/
theorem aeval_periodicDescentPoly {A : Type*} [Ring A] (q : A) (n k : ℕ) :
    aeval q (periodicDescentPoly n k) =
      ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = {i ∈ Icc 1 (n - 1) | k ∣ i}},
        q ^ #(univ.inversions σ) := by
  simp [periodicDescentPoly_def]

/-- The value of `periodicDescentPoly n k` at `1` is the number of permutations of `Fin n` whose
descent positions, counted from `1`, are the multiples of `k` in `{1, …, n - 1}`. -/
@[simp]
theorem aeval_one_periodicDescentPoly {A : Type*} [Ring A] (n k : ℕ) :
    aeval (1 : A) (periodicDescentPoly n k) =
      betaDescent n {i ∈ Icc 1 (n - 1) | k ∣ i} := by
  simp [aeval_periodicDescentPoly, betaDescent_def]

/-- The generating function by inversions of the permutations of `Fin n` whose descent positions,
counted from `1`, are the multiples of `k` in `{m + 1, …, n - 1}`. -/
private noncomputable def tailDescentPoly (n k m : ℕ) : ℤ[X] :=
  ∑ σ ∈ {σ : Equiv.Perm (Fin n) | descentSubset σ = {i ∈ Icc 1 (n - 1) | k ∣ i ∧ m < i}},
    X ^ #(univ.inversions σ)

private theorem tailDescentPoly_zero (n k : ℕ) :
    tailDescentPoly n k 0 = periodicDescentPoly n k := by
  rw [tailDescentPoly, periodicDescentPoly_def]
  congr! 4 with σ - i hi
  have := (mem_Icc.1 hi).1
  simp only [and_iff_left_iff_imp]
  omega

/-- When no multiple of `k` lies in `{m + 1, …, n - 1}`, only the identity is counted. -/
private theorem tailDescentPoly_eq_one {m : ℕ} (h : ∀ i, k ∣ i → m < i → n ≤ i) :
    tailDescentPoly n k m = 1 := by
  have hempty : {i ∈ Icc 1 (n - 1) | k ∣ i ∧ m < i} = ∅ :=
    filter_eq_empty_iff.2 fun i hi hki ↦ by
      have := h i hki.1 hki.2
      have := mem_Icc.1 hi
      omega
  simp only [tailDescentPoly, hempty, descentSubset_eq_empty_iff, Equiv.Perm.monotone_iff]
  simp [filter_eq']

/-- Let `k` divide `a` and `a - k ≤ m ≤ a`. A set `D` of positions with `a - 1 ∈ D ↔ m < a`
consists, below `a + b - 1`, of the `i` with `m < i + 1` and `k ∣ i + 1` exactly when it has no
element below `a - 1` and its elements from `a` on are the `a + i` with `k ∣ i + 1`. -/
private theorem forall_mem_iff_dvd_and_lt {a b m : ℕ} {D : Finset ℕ} (hka : k ∣ a)
    (hm : a ≤ m + k) (hma : m ≤ a) (hD : a - 1 ∈ D ↔ m < a) :
    (∀ i, i + 1 < a + b → (i ∈ D ↔ k ∣ i + 1 ∧ m < i + 1)) ↔
      (∀ i, i + 1 < b → (a + i ∈ D ↔ k ∣ i + 1)) ∧ ∀ i, i + 1 < a → i ∉ D := by
  -- A multiple of `k` below `a` is at most `a - k`, hence at most `m`.
  have hle {i : ℕ} (hia : i < a) (hki : k ∣ i) : i ≤ m := by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hka hki)
    omega
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi hiD ↦ ?_⟩, fun ⟨hr, hl⟩ i hi ↦ ?_⟩
  · rw [h _ (by omega), add_assoc, Nat.dvd_add_right hka]
    exact and_iff_left (by omega)
  · obtain ⟨hki, hmi⟩ := (h i (by omega)).1 hiD
    exact (hle hi hki).not_gt hmi
  · rcases lt_trichotomy (i + 1) a with hia | rfl | hia
    · exact iff_of_false (hl i hia) fun ⟨hki, hmi⟩ ↦ (hle hia hki).not_gt hmi
    · simpa [hka] using hD
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hia)
      rw [hr c (by omega), add_assoc, Nat.dvd_add_right hka]
      exact (and_iff_left (by omega)).symm

/-- For the permutations of `a + b` letters that increase on the first `a` and whose descents
among the last `b` are periodic, the position `a` may or may not be a descent. -/
private theorem gaussianBinomial_mul_periodicDescentPoly {a b : ℕ} (hka : k ∣ a) (hk : 0 < k)
    (ha : k ≤ a) (hb : 0 < b) :
    gaussianBinomial (X : ℤ[X]) (a + b) a * periodicDescentPoly b k =
      tailDescentPoly (a + b) k a + tailDescentPoly (a + b) k (a - k) := by
  have h := sum_pow_card_inversions_mul_standardize (k := a) (l := b) (X : ℤ[X])
    (fun σ ↦ if σ = 1 then 1 else 0)
    fun τ ↦ if descentSubset ⇑τ = {i ∈ Icc 1 (b - 1) | k ∣ i} then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, ← sum_filter,
    ← periodicDescentPoly_def, Equiv.Perm.coe_one, inversions_id, card_empty, pow_zero,
    one_mul] at h
  rw [← h]
  simp only [tailDescentPoly, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  have hl : Tuple.standardize (w ∘ Fin.castAdd b) = 1 ↔ ∀ i, i + 1 < a → i ∉ descentSet w := by
    rw [Tuple.standardize_eq_one_iff, ← descentSet_eq_empty_iff, eq_empty_iff_forall_notMem]
    simp only [mem_descentSet_comp_castAdd, not_and]
  have hr : descentSubset (Tuple.standardize (w ∘ Fin.natAdd a)) =
      {i ∈ Icc 1 (b - 1) | k ∣ i} ↔ ∀ i, i + 1 < b → (a + i ∈ descentSet w ↔ k ∣ i + 1) := by
    rw [descentSubset_standardize, descentSubset_eq_filter_iff]
    simp only [mem_descentSet_comp_natAdd]
  -- The position `a` counted from `1`, which is `a - 1` in `descentSet w`, is a descent in the
  -- second class only.
  have hiff {m : ℕ} (hm : a ≤ m + k) (hma : m ≤ a) (hD : a - 1 ∈ descentSet w ↔ m < a) :
      descentSubset w = {i ∈ Icc 1 (a + b - 1) | k ∣ i ∧ m < i} ↔
        descentSubset (Tuple.standardize (w ∘ Fin.natAdd a)) = {i ∈ Icc 1 (b - 1) | k ∣ i} ∧
          Tuple.standardize (w ∘ Fin.castAdd b) = 1 := by
    rw [hl, hr, descentSubset_eq_filter_iff, forall_mem_iff_dvd_and_lt hka hm hma hD]
  have hmem {m : ℕ} (h : descentSubset w = {i ∈ Icc 1 (a + b - 1) | k ∣ i ∧ m < i}) :
      a - 1 ∈ descentSet w ↔ m < a := by
    simpa [Nat.sub_add_cancel (hk.trans_le ha), hka] using
      descentSubset_eq_filter_iff.1 h (a - 1) (by omega)
  by_cases hd : a - 1 ∈ descentSet w
  · rw [ite_eq_right fun h ↦ lt_irrefl a ((hmem (m := a) h).1 hd), zero_add, ← ite_and]
    exact if_congr (hiff (by omega) (by omega) (iff_of_true hd (by omega))).symm rfl rfl
  · rw [ite_eq_right fun h ↦ hd ((hmem (m := a - k) h).2 (by omega)), add_zero, ← ite_and]
    exact if_congr (hiff (by omega) le_rfl (iff_of_false hd (lt_irrefl a))).symm rfl rfl

/-- For `n ≤ k` there are no multiples of `k` in `{1, …, n - 1}`, and only the identity is
counted. -/
@[simp]
theorem periodicDescentPoly_eq_one_of_le (h : n ≤ k) : periodicDescentPoly n k = 1 := by
  rw [← tailDescentPoly_zero]
  exact tailDescentPoly_eq_one fun i hi hi₀ ↦ h.trans (Nat.le_of_dvd hi₀ hi)

/-- No positive integer is a multiple of `0`, so for `k = 0` only the identity is counted. -/
@[simp]
theorem periodicDescentPoly_zero_right (n : ℕ) : periodicDescentPoly n 0 = 1 := by
  rw [← tailDescentPoly_zero]
  exact tailDescentPoly_eq_one fun i hi hi₀ ↦ by simp_all

/-- For `k = 1` every position is a descent, and only the decreasing permutation is counted. -/
@[simp]
theorem periodicDescentPoly_one_right (n : ℕ) :
    periodicDescentPoly n 1 = X ^ n.choose 2 := by
  have hrev (σ : Equiv.Perm (Fin n)) :
      descentSubset σ = {i ∈ Icc 1 (n - 1) | 1 ∣ i} ↔ σ = Fin.revPerm := by
    rw [filter_true_of_mem fun i _ ↦ one_dvd i,
      ← eq_iff_card_le_of_subset (descentSubset_subset_Icc σ), card_descentSubset,
      Equiv.Perm.card_descentSet, Nat.card_Icc, ← Equiv.Perm.ascentCount_eq_zero_iff]
    have := σ.descentCount_add_ascentCount
    omega
  have hcoe : ⇑(Fin.revPerm : Equiv.Perm (Fin n)) = Fin.rev := funext Fin.revPerm_apply
  simp only [periodicDescentPoly_def, hrev, filter_eq', mem_univ, ite_true, sum_singleton, hcoe,
    card_univ_inversions_rev]

/-- **Periodic descent classes counted by inversions**: for `k, n ≥ 1`,
`∑_(j ≥ 0, k j < n) (-1)^⌊(n - k j - 1)/k⌋ [n kj]_q f_(n-kj,k)(q) = 1` in `ℤ[q]`, where `f_(n,k)` is
`TauCeti.periodicDescentPoly n k`. This is Proposition 3.19.4 of Stanley's *Enumerative
Combinatorics* 1, for an indeterminate `q`, with the denominators of the power series
(`TauCeti.mk_aeval_periodicDescentPoly_div_qFactorial`) cleared. -/
theorem sum_gaussianBinomial_periodicDescentPoly (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ j ∈ range n with k * j < n, (-1) ^ ((n - k * j - 1) / k) *
      gaussianBinomial (X : ℤ[X]) n (k * j) * periodicDescentPoly (n - k * j) k = 1 := by
  -- The multiples `k j < n` are those with `j ≤ (n - 1) / k`.
  have hrange : {j ∈ range n | k * j < n} = range ((n - 1) / k + 1) := by
    ext j
    have := Nat.le_mul_of_pos_left j hk
    rw [mem_filter, mem_range, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hk, mul_comm j]
    omega
  -- The partial sums telescope.
  have key (m : ℕ) (hm : m ≤ (n - 1) / k) :
      ∑ j ∈ range (m + 1), (-1) ^ ((n - k * j - 1) / k) *
        gaussianBinomial (X : ℤ[X]) n (k * j) * periodicDescentPoly (n - k * j) k =
      (-1) ^ ((n - 1) / k - m) * tailDescentPoly n k (k * m) := by
    induction m with
    | zero => simp [tailDescentPoly_zero]
    | succ m ih =>
      have hlt : k * (m + 1) < n := by
        rw [Nat.le_div_iff_mul_le hk, mul_comm] at hm
        omega
      have hexp : (n - k * (m + 1) - 1) / k = (n - 1) / k - (m + 1) := by
        rw [Nat.sub_right_comm, Nat.sub_mul_div]
      have hsplit := gaussianBinomial_mul_periodicDescentPoly (b := n - k * (m + 1))
        (dvd_mul_right k (m + 1)) hk (Nat.le_mul_of_pos_right k m.succ_pos) (by omega)
      rw [Nat.add_sub_cancel' hlt.le, show k * (m + 1) - k = k * m by simp [mul_add]] at hsplit
      rw [sum_range_succ, ih (by omega), hexp, mul_assoc, hsplit,
        show (n - 1) / k - m = (n - 1) / k - (m + 1) + 1 by omega, pow_succ]
      ring
  rw [hrange, key _ le_rfl, tailDescentPoly_eq_one fun i hi hlt ↦ ?_]
  · simp
  · obtain ⟨c, rfl⟩ := hi
    have hc := (Nat.div_lt_iff_lt_mul hk).1 (lt_of_mul_lt_mul_left hlt k.zero_le)
    rw [mul_comm] at hc
    omega

/-- The identity `TauCeti.sum_gaussianBinomial_periodicDescentPoly` at an element `q` of a
ring. -/
theorem sum_gaussianBinomial_aeval_periodicDescentPoly {A : Type*} [Ring A] (q : A)
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ j ∈ range n with k * j < n, (-1) ^ ((n - k * j - 1) / k) *
      gaussianBinomial q n (k * j) * aeval q (periodicDescentPoly (n - k * j) k) = 1 := by
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_gaussianBinomial, aeval_X] using
    congrArg (aeval q) (sum_gaussianBinomial_periodicDescentPoly hk hn)

/-- **Periodic descent classes counted by size**: for `k, n ≥ 1`,
`∑_(j ≥ 0, k j < n) (-1)^⌊(n - k j - 1)/k⌋ (n choose k j) β_(n-kj) = 1`, where `β_m` is the number
of permutations of `Fin m` whose descent positions, counted from `1`, are the multiples of `k` in
`{1, …, m - 1}`. -/
theorem sum_neg_one_pow_div_mul_choose_mul_betaDescent (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ j ∈ range n with k * j < n, (-1 : ℤ) ^ ((n - k * j - 1) / k) * n.choose (k * j) *
      betaDescent (n - k * j) {i ∈ Icc 1 (n - k * j - 1) | k ∣ i} = 1 := by
  simpa using sum_gaussianBinomial_aeval_periodicDescentPoly (1 : ℤ) hk hn

/-! ### Generating functions -/

/-- **The generating function of the periodic descent classes** (Stanley, *Enumerative
Combinatorics* 1, Proposition 3.19.4). Let `q` be an element of a field in which no q-factorial
`[n]_q!` vanishes. Then
`∑_(n ≥ 1) (-1)^⌊(n-1)/k⌋ f_(n,k)(q) xⁿ/[n]_q! =
  (∑_(n ≥ 1) xⁿ/[n]_q!) (∑_(n ≥ 0) x^(kn)/[kn]_q!)⁻¹`.
For `k = 0` the last series is `1`, since only its constant term is kept. -/
theorem mk_aeval_periodicDescentPoly_div_qFactorial {K : Type*} [Field K] {q : K}
    (hq : ∀ n, qFactorial q n ≠ 0) (k : ℕ) :
    (PowerSeries.mk fun n ↦ if n = 0 then 0 else
        (-1) ^ ((n - 1) / k) * aeval q (periodicDescentPoly n k) / qFactorial q n) =
      (PowerSeries.mk fun n ↦ if n = 0 then 0 else (qFactorial q n)⁻¹) *
        (PowerSeries.mk fun n ↦ if k ∣ n then (qFactorial q n)⁻¹ else 0)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hone : (PowerSeries.mk fun n ↦ if 0 ∣ n then (qFactorial q n)⁻¹ else 0) = 1 := by
      ext m
      rcases eq_or_ne m 0 with rfl | hm <;> simp [PowerSeries.coeff_one, *]
    rw [hone]
    simp
  rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  simp only [PowerSeries.coeff_mk, Nat.sub_self, ite_true, mul_zero, add_zero, hn.ne', ite_false,
    ite_mul, zero_mul, ← sum_filter]
  -- The multiples of `k` below `n` are the `k * j`, and `[n kj]_q [kj]_q! [n-kj]_q! = [n]_q!`.
  calc _ = ∑ j ∈ range n with k * j < n, (qFactorial q n)⁻¹ * ((-1) ^ ((n - k * j - 1) / k) *
        gaussianBinomial q n (k * j) * aeval q (periodicDescentPoly (n - k * j) k)) := by
        refine sum_nbij' (· / k) (k * ·) (fun i hi ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
          (fun j _ ↦ Nat.mul_div_cancel_left j hk) fun i hi ↦ ?_
        · obtain ⟨hin, hki⟩ := mem_filter.1 hi
          rw [mem_filter, Nat.mul_div_cancel' hki]
          exact ⟨mem_range.2 ((Nat.div_le_self i k).trans_lt (mem_range.1 hin)), mem_range.1 hin⟩
        · exact mem_filter.2 ⟨mem_range.2 (mem_filter.1 hj).2, dvd_mul_right k j⟩
        · exact Nat.mul_div_cancel' (mem_filter.1 hi).2
        · obtain ⟨hin, hki⟩ := mem_filter.1 hi
          rw [mem_range] at hin
          rw [Nat.mul_div_cancel' hki, ite_eq_right (Nat.sub_pos_of_lt hin).ne',
            ← gaussianBinomial_mul_qFactorial_mul_qFactorial q hin.le]
          have hne := gaussianBinomial_mul_qFactorial_mul_qFactorial q hin.le ▸ hq n
          have := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
          field_simp
    _ = (qFactorial q n)⁻¹ := by
        rw [← mul_sum, sum_gaussianBinomial_aeval_periodicDescentPoly q hk hn, mul_one]

/-- The generating function of the periodic descent classes over the field `K(q)` of rational
functions over a commutative domain `K`, where `q` is an indeterminate: the case `q = RatFunc.X` of
`TauCeti.mk_aeval_periodicDescentPoly_div_qFactorial`. -/
theorem mk_algebraMap_periodicDescentPoly_div_qFactorial (K : Type*) [CommRing K] [IsDomain K]
    (k : ℕ) :
    (PowerSeries.mk fun n ↦ if n = 0 then 0 else (-1) ^ ((n - 1) / k) *
        algebraMap K[X] (RatFunc K) ((periodicDescentPoly n k).map (Int.castRingHom K)) /
          qFactorial RatFunc.X n) =
      (PowerSeries.mk fun n ↦ if n = 0 then 0 else (qFactorial RatFunc.X n)⁻¹) *
        (PowerSeries.mk fun n ↦ if k ∣ n then (qFactorial RatFunc.X n)⁻¹ else 0)⁻¹ := by
  let : Algebra ℤ (RatFunc K) := Ring.toIntAlgebra _
  have haeval (p : ℤ[X]) :
      algebraMap K[X] (RatFunc K) (p.map (Int.castRingHom K)) = aeval RatFunc.X p := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, ← algebraMap_int_eq, aeval_map_algebraMap]
  simp only [haeval]
  refine mk_aeval_periodicDescentPoly_div_qFactorial (K := RatFunc K) (fun n ↦ ?_) k
  rw [← RatFunc.algebraMap_X, ← map_qFactorial (algebraMap K[X] (RatFunc K))]
  exact RatFunc.algebraMap_ne_zero (qFactorial_X_ne_zero n)

/-- **The signed exponential generating function of the periodic descent classes**: over every
`ℚ`-algebra,
`(∑_(n ≥ 1) (-1)^⌊(n-1)/k⌋ β_n xⁿ/n!) (∑_(n ≥ 0) x^(kn)/(kn)!) = e^x - 1`, where `β_n` is the
number of permutations of `Fin n` whose descent positions, counted from `1`, are the multiples of
`k` in `{1, …, n - 1}`. For `k = 0` the second series is `1`. -/
theorem egf_neg_one_pow_div_mul_betaDescent_mul_egf (A : Type*) [Ring A] [Algebra ℚ A] (k : ℕ) :
    egf (fun n ↦ if n = 0 then (0 : A) else (-1) ^ ((n - 1) / k) *
        betaDescent n {i ∈ Icc 1 (n - 1) | k ∣ i}) * egf (fun n ↦ if k ∣ n then (1 : A) else 0) =
      PowerSeries.exp A - 1 := by
  -- Over `ℚ` this is the case `q = 1` of the identity for a general `q`.
  have h : egf (fun n ↦ if n = 0 then (0 : ℚ) else (-1) ^ ((n - 1) / k) *
        betaDescent n {i ∈ Icc 1 (n - 1) | k ∣ i}) * egf (fun n ↦ if k ∣ n then (1 : ℚ) else 0) =
      PowerSeries.exp ℚ - 1 := by
    have h := mk_aeval_periodicDescentPoly_div_qFactorial (K := ℚ) (q := 1)
      (fun n ↦ by simpa using n.factorial_ne_zero) k
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)] at h
    simp only [qFactorial_base_one, aeval_one_periodicDescentPoly] at h
    have hexp : PowerSeries.exp ℚ - 1 =
        PowerSeries.mk fun n ↦ if n = 0 then (0 : ℚ) else (n.factorial : ℚ)⁻¹ := by
      ext n
      cases n <;> simp [PowerSeries.coeff_exp, PowerSeries.coeff_one]
    have hegf (a : ℕ → ℚ) : egf a = PowerSeries.mk fun n ↦ a n / n.factorial := by
      ext n
      simp [div_eq_inv_mul]
    simpa only [hexp, hegf, ite_div, zero_div, one_div] using h
  simpa [apply_ite (algebraMap ℚ A)] using
    congrArg (PowerSeries.map (algebraMap ℚ A)) h

/-- The identity `TauCeti.egf_neg_one_pow_div_mul_betaDescent_mul_egf` over a field, solved for the
signed generating function of the periodic descent classes:
`∑_(n ≥ 1) (-1)^⌊(n-1)/k⌋ β_n xⁿ/n! = (e^x - 1) (∑_(n ≥ 0) x^(kn)/(kn)!)⁻¹`. -/
theorem egf_neg_one_pow_div_mul_betaDescent {K : Type*} [Field K] [Algebra ℚ K] (k : ℕ) :
    egf (fun n ↦ if n = 0 then (0 : K) else (-1) ^ ((n - 1) / k) *
        betaDescent n {i ∈ Icc 1 (n - 1) | k ∣ i}) =
      (PowerSeries.exp K - 1) * (egf fun n ↦ if k ∣ n then (1 : K) else 0)⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  exact egf_neg_one_pow_div_mul_betaDescent_mul_egf K k

end TauCeti
