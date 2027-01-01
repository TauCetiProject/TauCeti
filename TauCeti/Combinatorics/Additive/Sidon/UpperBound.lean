/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.Sidon.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Data.ZMod.Basic

/-!
# The Erdős–Turán–Lindström bound

A Sidon set `A ⊆ {1, …, N}` of natural numbers has fewer than `√N + N^(1/4) + 1` elements
(`Finset.IsSidon.card_lt_sqrt_add_rpow_add_one`). Counting all differences only gives
`|A| (|A| - 1) ≤ 2 (N - 1)` (`Finset.IsSidon.card_mul_card_sub_one_le_two_mul`), that is about
`√(2N)` elements; the bound here is sharper by the factor `√2`, and Singer's perfect difference
sets show that its leading term `√N` is optimal.

The argument, due to Erdős and Turán and simplified by Lindström, counts only the differences of
nearby elements. List `A` as `a₀ < ⋯ < a_{r-1}` and fix `u ≤ r`. The differences
`a_{i+j} - a_i` with `1 ≤ j ≤ u` and `i + j < r` are `D = r u - u (u + 1) / 2` distinct positive
integers, because `A` is a Sidon set, so their sum is at least `D (D + 1) / 2`. For fixed `j` the
differences telescope to the sum of the `j` largest elements minus the sum of the `j` smallest,
at most `j (N - 1)`, so the sum is at most `(N - 1) u (u + 1) / 2`. Hence
`D (D + 1) ≤ (N - 1) u (u + 1)`, and the choice `u = ⌈N^(1/4)⌉` gives the bound.

## Main results

* `Finset.IsSidon.card_mul_card_sub_one_le_two_mul`: a Sidon set `A ⊆ {1, …, N}` has
  `|A| (|A| - 1) ≤ 2 (N - 1)`.
* `Finset.IsSidon.card_lt_sqrt_add_rpow_add_one`: a Sidon set `A ⊆ {1, …, N}` has
  `|A| < √N + N^(1/4) + 1`.

## References

* K. O'Bryant, *A complete annotated bibliography of work related to Sidon sequences*, Electron.
  J. Combin., Dynamic Survey DS11 (2004), Theorem 5 and the first part of its proof.
* P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related
  problems*, J. London Math. Soc. 16 (1941), 212–215.
* B. Lindström, *An inequality for B₂-sequences*, J. Combin. Theory 6 (1969), 211–212.
-/

public section

open Real

namespace Finset

/-- The counting bound in the integers: a Sidon set `A ⊆ {1, …, N}` of natural numbers satisfies
`|A| (|A| - 1) ≤ 2 (N - 1)`. Its residues modulo `2N - 1` form a Sidon set with as many elements,
since two sums of elements of `{1, …, N}` differ by at most `2N - 2`, so
`Finset.IsSidon.card_mul_card_sub_one_le` applies. -/
theorem IsSidon.card_mul_card_sub_one_le_two_mul {N : ℕ} {A : Finset ℕ} (hA : IsSidon A)
    (hAN : A ⊆ Icc 1 N) : #A * (#A - 1) ≤ 2 * (N - 1) := by
  have hcard : #A ≤ N := by simpa using card_le_card hAN
  rcases le_or_gt N 1 with hN | hN
  · rw [Nat.sub_eq_zero_of_le (by omega : #A ≤ 1), mul_zero]
    exact Nat.zero_le _
  have : NeZero (2 * N - 1) := ⟨by omega⟩
  have hmem {a} (ha : a ∈ A) : 1 ≤ a ∧ a ≤ N := mem_Icc.1 (hAN ha)
  have hB := hA.image (f := ((↑) : ℕ → ZMod (2 * N - 1))) fun a ha b hb c hc d hd h => by
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff] at h
    have := hmem ha; have := hmem hb; have := hmem hc; have := hmem hd
    exact h.eq_of_abs_lt (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
  have hinj : Set.InjOn ((↑) : ℕ → ZMod (2 * N - 1)) A := fun a ha b hb h => by
    rw [ZMod.natCast_eq_natCast_iff] at h
    have := hmem ha; have := hmem hb
    exact h.eq_of_lt_of_lt (by omega) (by omega)
  have := hB.card_mul_card_sub_one_le
  rw [card_image_of_injOn hinj, Nat.card_zmod] at this
  omega

/-- The lower half of the Erdős–Turán–Lindström argument. Let `a 0 < ⋯ < a (r - 1)` lie in a
Sidon set. The differences `a (j + 1 + i) - a i` of elements `j + 1 ≤ u` places apart are
distinct positive integers, so their sum is at least `1 + 2 + ⋯ + D`, where `D` is their
number. -/
private theorem IsSidon.sum_range_add_one_le_sum {A : Finset ℕ} (hA : IsSidon A) {r u : ℕ}
    {a : ℕ → ℕ} (ha_mem : ∀ i < r, a i ∈ A) (ha_lt : ∀ i j, i < j → j < r → a i < a j) :
    ∑ n ∈ range #((range u).sigma fun j => range (r - (j + 1))), ((n : ℤ) + 1) ≤
      ∑ p ∈ (range u).sigma fun j => range (r - (j + 1)), ((a (p.1 + 1 + p.2) : ℤ) - a p.2) := by
  set P := (range u).sigma fun j => range (r - (j + 1))
  set f : (Σ _ : ℕ, ℕ) → ℤ := fun p => (a (p.1 + 1 + p.2) : ℤ) - a p.2
  have hP : ∀ p ∈ P, p.1 + 1 + p.2 < r := fun p hp => by
    simp only [P, mem_sigma, mem_range] at hp
    omega
  have ha_inj : ∀ i j, i < r → j < r → a i = a j → i = j := fun i j hi hj h => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact absurd h (ha_lt i j hij hj).ne
    · rfl
    · exact absurd h (ha_lt j i hij hi).ne'
  -- The differences are distinct because `A` is a Sidon set.
  have hf_inj : Set.InjOn f P := by
    rintro ⟨j, i⟩ hp ⟨j', i'⟩ hq h
    have hp' := hP _ hp
    have hq' := hP _ hq
    simp only [f] at h hp' hq'
    rcases hA.eq_and_eq_or_eq_and_eq (ha_mem _ hp') (ha_mem i' (by omega)) (ha_mem _ hq')
        (ha_mem i (by omega)) (by omega) with ⟨h₁, h₂⟩ | ⟨h₁, -⟩
    · have hii' : i' = i := ha_inj _ _ (by omega) (by omega) h₂
      have hjj' : j + 1 + i = j' + 1 + i' := ha_inj _ _ hp' hq' h₁
      obtain rfl : j = j' := by omega
      rw [hii']
    · exact absurd h₁ (ha_lt i (j + 1 + i) (by omega) hp').ne'
  -- Distinct positive integers add up to at least `1 + 2 + ⋯ + D`.
  have h := sum_range_le_sum (s := P.image f) (c := 1) fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    have := ha_lt p.2 (p.1 + 1 + p.2) (by omega) (hP p hp)
    simp only [f]
    omega
  rw [sum_image hf_inj, card_image_of_injOn hf_inj] at h
  simpa only [add_comm (1 : ℤ)] using h

/-- The upper half of the Erdős–Turán–Lindström argument. If `a 0, …, a (r - 1)` lie in
`{1, …, N}` and `u ≤ r`, then for each `j < u` the differences `a (j + 1 + i) - a i` telescope to
the sum of `j + 1` values of `a` minus the sum of `j + 1` others, at most `(j + 1) (N - 1)`, so
their total is at most `(1 + 2 + ⋯ + u) (N - 1)`. -/
private theorem sum_le_sum_range_add_one_mul {N r u : ℕ} {a : ℕ → ℕ}
    (ha : ∀ i < r, 1 ≤ a i ∧ a i ≤ N) (hu : u ≤ r) :
    ∑ p ∈ (range u).sigma fun j => range (r - (j + 1)), ((a (p.1 + 1 + p.2) : ℤ) - a p.2) ≤
      ∑ j ∈ range u, ((j : ℤ) + 1) * ((N : ℤ) - 1) := by
  -- Telescoping: the differences `a (k + i) - a i` for `i < m` add up to the differences
  -- `a (m + i) - a i` for `i < k`, as both are the sum of `a` over `[0, m + k)` with the first
  -- `k` and the first `m` terms removed.
  have htel : ∀ m k : ℕ, ∑ i ∈ range m, ((a (k + i) : ℤ) - a i) =
      ∑ i ∈ range k, ((a (m + i) : ℤ) - a i) := fun m k => by
    have h₁ := sum_range_add (fun i => (a i : ℤ)) m k
    have h₂ := sum_range_add (fun i => (a i : ℤ)) k m
    rw [add_comm k m] at h₂
    simp only [sum_sub_distrib]
    linarith
  have hrow : ∀ j ∈ range u, ∑ i ∈ range (r - (j + 1)), ((a (j + 1 + i) : ℤ) - a i) ≤
      (j + 1) * ((N : ℤ) - 1) := by
    intro j hj
    rw [mem_range] at hj
    rw [htel (r - (j + 1)) (j + 1)]
    calc ∑ i ∈ range (j + 1), ((a (r - (j + 1) + i) : ℤ) - a i)
        ≤ ∑ _i ∈ range (j + 1), ((N : ℤ) - 1) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          have h₁ := (ha (r - (j + 1) + i) (by omega)).2
          have h₂ := (ha i (by omega)).1
          omega
      _ = (j + 1) * ((N : ℤ) - 1) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  rw [sum_sigma]
  exact sum_le_sum hrow

/-- The key inequality of the Erdős–Turán–Lindström argument: if `A ⊆ {1, …, N}` is a Sidon set
of `r` natural numbers and `u ≤ r`, then the number `D` of pairs of elements at most `u` places
apart in increasing order, which satisfies `2 D + u (u + 1) = 2 r u`, has
`D (D + 1) ≤ (N - 1) u (u + 1)`. -/
private theorem IsSidon.exists_mul_add_one_le {N : ℕ} {A : Finset ℕ} (hA : IsSidon A)
    (hAN : A ⊆ Icc 1 N) {u : ℕ} (hu : u ≤ #A) :
    ∃ D : ℕ, 2 * D + u * (u + 1) = 2 * #A * u ∧
      (D : ℤ) * (D + 1) ≤ ((N : ℤ) - 1) * u * (u + 1) := by
  -- List `A` increasingly as `a 0 < a 1 < ⋯ < a (#A - 1)`.
  set a : ℕ → ℕ := fun i => if h : i < #A then A.orderEmbOfFin rfl ⟨i, h⟩ else 0
  have ha_mem : ∀ i < #A, a i ∈ A := fun i hi => by simp [a, hi]
  have ha_lt : ∀ i j, i < j → j < #A → a i < a j := fun i j hij hj => by
    simpa [a, hj, hij.trans hj] using hij
  -- Twice `1 + 2 + ⋯ + n` is `n (n + 1)`.
  have hgauss : ∀ n : ℕ, 2 * ∑ k ∈ range n, ((k : ℤ) + 1) = n * (n + 1) := fun n => by
    have h := sum_range_id_mul_two (n + 1)
    rw [sum_range_succ', Nat.add_sub_cancel] at h
    rw [mul_comm]
    exact_mod_cast h.trans (mul_comm _ _)
  set P := (range u).sigma fun j => range (#A - (j + 1))
  refine ⟨#P, ?_, ?_⟩
  · -- `2 ((r - 1) + (r - 2) + ⋯ + (r - u)) + u (u + 1) = 2 r u` for `u ≤ r`.
    rw [card_sigma]
    simp only [card_range]
    clear ha_mem ha_lt hgauss P
    induction u with
    | zero => simp
    | succ u ih =>
      rw [sum_range_succ]
      have := ih (by omega)
      zify [show u + 1 ≤ #A by omega] at this ⊢
      linear_combination this
  · have h₁ := hA.sum_range_add_one_le_sum ha_mem ha_lt (u := u)
    have h₂ := sum_le_sum_range_add_one_mul (fun i hi => mem_Icc.1 (hAN (ha_mem i hi))) hu
    rw [← sum_mul] at h₂
    have := hgauss #P
    have := hgauss u
    nlinarith

/-- The Erdős–Turán–Lindström bound: a Sidon set `A ⊆ {1, …, N}` of natural numbers has fewer
than `√N + N^(1/4) + 1` elements. -/
theorem IsSidon.card_lt_sqrt_add_rpow_add_one {N : ℕ} {A : Finset ℕ} (hA : IsSidon A)
    (hAN : A ⊆ Icc 1 N) : (#A : ℝ) < √(N : ℝ) + (N : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  set t := (N : ℝ) ^ ((1 : ℝ) / 4) with ht_def
  have ht0 : 0 ≤ t := by positivity
  have hst : √(N : ℝ) = t ^ 2 := by
    rw [sqrt_eq_rpow, ht_def, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg N)]
    norm_num
  set u := ⌈t⌉₊
  have hu₁ : t ≤ u := Nat.le_ceil t
  have hu₂ : (u : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  rw [hst]
  rcases le_or_gt #A u with hAu | hAu
  · -- Few elements: `|A| ≤ u < N^(1/4) + 1`.
    have : (#A : ℝ) ≤ u := by exact_mod_cast hAu
    linarith [sq_nonneg t]
  -- Many elements: `A` is nonempty, so `N ≥ 1` and `u ≥ 1`.
  obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #A)
  have hN : 1 ≤ N := (mem_Icc.1 (hAN hx)).1.trans (mem_Icc.1 (hAN hx)).2
  have ht : 0 < t := by positivity
  have hu0 : (0 : ℝ) < u := ht.trans_le hu₁
  obtain ⟨D, hD, hDN⟩ := hA.exists_mul_add_one_le hAN hAu.le
  have hD' : 2 * (D : ℝ) + u * (u + 1) = 2 * #A * u := by exact_mod_cast hD
  have hDN' : (D : ℝ) * (D + 1) ≤ ((N : ℝ) - 1) * u * (u + 1) := by exact_mod_cast hDN
  have hN' : (N : ℝ) = (t ^ 2) ^ 2 := by
    rw [← hst, sq_sqrt (Nat.cast_nonneg N)]
  have hD0 : (0 : ℝ) ≤ D := D.cast_nonneg
  -- `D² < N (u + 1/2)²`, hence `D < √N (u + 1/2)`.
  have hDlt : (D : ℝ) < t ^ 2 * (u + 1 / 2) := by
    by_contra! h
    have h' := mul_self_le_mul_self (by positivity) h
    have hsq : t ^ 2 * (u + 1 / 2) * (t ^ 2 * (u + 1 / 2)) = (N : ℝ) * (u + 1 / 2) ^ 2 := by
      rw [hN']
      ring
    linarith [hDN', h', hsq, hD0, mul_pos hu0 hu0, (N.cast_nonneg : (0 : ℝ) ≤ N)]
  -- Then `2 u |A| = 2 D + u (u + 1) < 2 u (√N + N^(1/4) + 1)`, because `(u - t)² ≤ u`.
  have hut : (u - t) ^ 2 ≤ u := by
    have h₀ : 0 ≤ (u : ℝ) - t := sub_nonneg.2 hu₁
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (u : ℝ) - t ≤ 1) h₀]
  refine lt_of_mul_lt_mul_left ?_ hu0.le
  linarith [hD', hDlt, hut]

end Finset
