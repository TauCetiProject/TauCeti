/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Sum
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Tutte
import TauCeti.Combinatorics.Matroid.Flat.Sum
import TauCeti.Combinatorics.Matroid.Rank.ENat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ENat.BigOperators

/-!
# The characteristic polynomial of a direct sum

The characteristic polynomial is multiplicative over direct sums: if finitely many finite
matroids `M i` have pairwise disjoint ground sets, the characteristic polynomial of their direct
sum `Matroid.disjointSigma M h` is the product of the characteristic polynomials of the `M i`
(`Matroid.characteristicPolynomial_disjointSigma`). The same holds for the sum `M.sum N` of two
finite matroids on the disjoint union of their types (`Matroid.characteristicPolynomial_sum`).

In Whitney's subset form `χ_M = ∑_{A ⊆ E} (-1)^|A| X^(r(E) - r(A))`, a subset of the union of
the ground sets is the disjoint union of its traces on the summands, and its cardinality and rank
are the sums of those of the traces. Each term of the expansion for the direct sum therefore
factors as a product of terms of the expansions for the summands.

A matroid with nonempty ground set has characteristic polynomial divisible by `X - 1`, so the
characteristic polynomial of a direct sum of `k` matroids with nonempty ground sets is `(X - 1)^k`
times the product of their reduced characteristic polynomials
(`Matroid.characteristicPolynomial_disjointSigma_eq_X_sub_one_pow_mul`), and in particular it is
divisible by `(X - 1)^k` (`Matroid.X_sub_one_pow_dvd_characteristicPolynomial_disjointSigma`).
Cancelling one factor `X - 1`, the reduced characteristic polynomial of such a direct sum with
`k ≥ 1` summands is `(X - 1)^(k - 1)` times the product of the reduced characteristic polynomials
of the summands (`Matroid.reducedCharacteristicPolynomial_disjointSigma_eq_X_sub_one_pow_mul`).
This is how one obtains the divisibility of the characteristic polynomials of
flag initial matroids, which are such direct sums.

## References

* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, §7.7.1,
  for the matroid characteristic polynomial.
-/

public section

open Finset Polynomial
open scoped Function

namespace Matroid

variable {α ι : Type*} [Fintype ι] {M : ι → Matroid α} [∀ i, (M i).Finite]

/-- **The characteristic polynomial is multiplicative over direct sums.** For finitely many finite
matroids `M i` with pairwise disjoint ground sets, the characteristic polynomial of their direct
sum is the product of their characteristic polynomials. -/
@[simp]
theorem characteristicPolynomial_disjointSigma (h : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M h).characteristicPolynomial =
      ∏ i, (M i).characteristicPolynomial := by
  classical
  set S := Matroid.disjointSigma M h
  set s : ι → Finset α := fun i ↦ (M i).ground_finite.toFinset
  have hs : Pairwise (Disjoint on s) := fun i j hij ↦ by
    simpa [s, ← disjoint_coe] using h hij
  have hS : S.ground_finite.toFinset = univ.biUnion s := by
    ext x
    simp [S, s]
  -- The trace on the `i`-th ground set of a union of subsets `p j` of the ground sets is `p i`.
  have htrace {p : ι → Finset α} (hp : ∀ i, p i ⊆ s i) (i : ι) : univ.biUnion p ∩ s i = p i := by
    ext x
    simp only [mem_inter, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨⟨j, hj⟩, hi⟩ ↦ ?_, fun hx ↦ ⟨⟨i, hx⟩, hp i hx⟩⟩
    obtain rfl : j = i := by_contra fun hji ↦ disjoint_left.1 (hs hji) (hp j hj) hi
    exact hj
  -- The traces of a subset of the ground set of `S` on the summands recover it.
  have hcover {A : Finset α} (hA : A ⊆ S.ground_finite.toFinset) : univ.biUnion (A ∩ s ·) = A := by
    rw [← inter_biUnion, ← hS, inter_eq_left.2 hA]
  -- The rank of a union of subsets of the summands is the sum of their ranks.
  have hrk {p : ι → Finset α} (hp : ∀ i, p i ⊆ s i) (i : ι) :
      (M i).eRk ↑(univ.biUnion p) = (M i).eRk ↑(p i) := by
    rw [← eRk_inter_ground, ← (M i).ground_finite.coe_toFinset, ← coe_inter,
      htrace hp]
  simp only [characteristicPolynomial_eq_sum, prod_univ_sum]
  refine sum_nbij' (fun A i ↦ A ∩ s i) (fun p ↦ univ.biUnion p) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    simp only [Fintype.mem_piFinset, mem_powerset] at hA ⊢
    exact fun i ↦ inter_subset_right
  · intro p hp
    simp only [Fintype.mem_piFinset, mem_powerset, hS] at hp ⊢
    exact biUnion_mono fun i _ ↦ hp i
  · intro A hA
    exact hcover (mem_powerset.1 hA)
  · intro p hp
    simp only [Fintype.mem_piFinset, mem_powerset] at hp
    exact funext (htrace hp)
  · intro A hA
    conv_lhs => rw [← hcover (mem_powerset.1 hA)]
    have hp i : A ∩ s i ⊆ s i := inter_subset_right
    simp only [eRank_disjointSigma, eRk_disjointSigma, hrk hp]
    rw [card_biUnion fun i _ j _ hij ↦ hs hij |>.mono inter_subset_right inter_subset_right,
      ENat.toNat_sum fun i _ ↦ (M i).eRank_ne_top_iff.2 inferInstance,
      ENat.toNat_sum fun i _ ↦ ((M i).isRkFinite_set _).eRk_lt_top.ne,
      ← sum_tsub_distrib _ fun i _ ↦ (M i).toNat_eRk_le_toNat_eRank _, prod_mul_distrib,
      prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]

/-- For finitely many finite matroids `M i` with pairwise disjoint nonempty ground sets, the
characteristic polynomial of their direct sum is `(X - 1)^k` times the product of their reduced
characteristic polynomials, where `k` is the number of summands. -/
theorem characteristicPolynomial_disjointSigma_eq_X_sub_one_pow_mul
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) (hne : ∀ i, (M i).E.Nonempty) :
    (Matroid.disjointSigma M h).characteristicPolynomial =
      (X - 1) ^ Fintype.card ι * ∏ i, (M i).reducedCharacteristicPolynomial := by
  rw [characteristicPolynomial_disjointSigma, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ ((M i).X_sub_one_mul_reducedCharacteristicPolynomial (hne i)).symm

/-- For finitely many finite matroids `M i` with pairwise disjoint nonempty ground sets,
`(X - 1)^k` divides the characteristic polynomial of their direct sum, where `k` is the number of
summands. -/
theorem X_sub_one_pow_dvd_characteristicPolynomial_disjointSigma
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) (hne : ∀ i, (M i).E.Nonempty) :
    (X - 1) ^ Fintype.card ι ∣ (Matroid.disjointSigma M h).characteristicPolynomial :=
  Dvd.intro _ (characteristicPolynomial_disjointSigma_eq_X_sub_one_pow_mul h hne).symm

/-- For finitely many finite matroids `M i` with pairwise disjoint nonempty ground sets, indexed
by a nonempty type, the reduced characteristic polynomial of their direct sum is `(X - 1)^(k - 1)`
times the product of their reduced characteristic polynomials, where `k` is the number of
summands. -/
theorem reducedCharacteristicPolynomial_disjointSigma_eq_X_sub_one_pow_mul [Nonempty ι]
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) (hne : ∀ i, (M i).E.Nonempty) :
    (Matroid.disjointSigma M h).reducedCharacteristicPolynomial =
      (X - 1) ^ (Fintype.card ι - 1) * ∏ i, (M i).reducedCharacteristicPolynomial := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hS : (Matroid.disjointSigma M h).E.Nonempty := by
    obtain ⟨x, hx⟩ := hne i
    exact ⟨x, by simpa using ⟨i, hx⟩⟩
  have hfac := characteristicPolynomial_disjointSigma_eq_X_sub_one_pow_mul h hne
  rw [← X_sub_one_mul_reducedCharacteristicPolynomial _ hS,
    ← Nat.succ_pred_eq_of_pos Fintype.card_pos, pow_succ', mul_assoc] at hfac
  rw [← C_1] at hfac ⊢
  exact mul_left_cancel₀ (X_sub_C_ne_zero 1) hfac

/-- **The characteristic polynomial of a binary sum** of finite matroids is the product of the
characteristic polynomials. If one of the matroids has a loop, both sides are zero. -/
@[simp]
theorem characteristicPolynomial_sum {β : Type*} (M : Matroid α) (N : Matroid β) [M.Finite]
    [N.Finite] :
    (M.sum N).characteristicPolynomial =
      M.characteristicPolynomial * N.characteristicPolynomial := by
  by_cases h : (M.sum N).Loopless
  · obtain ⟨_, _⟩ := loopless_sum_iff.1 h
    have := Fintype.ofFinite M.Flat
    have := Fintype.ofFinite N.Flat
    have := Fintype.ofFinite (M.sum N).Flat
    classical
    let : LocallyFiniteOrder (M.Flat × N.Flat) := Fintype.toLocallyFiniteOrder
    rw [characteristicPolynomial_eq_charPoly_flat, characteristicPolynomial_eq_charPoly_flat,
      characteristicPolynomial_eq_charPoly_flat, (Flat.sumOrderIso M N).charPoly_eq,
      TauCeti.charPoly_prod]
  · rw [characteristicPolynomial_eq_zero_of_not_loopless _ h]
    obtain hM | hN := not_and_or.1 (mt loopless_sum_iff.2 h)
    · rw [characteristicPolynomial_eq_zero_of_not_loopless _ hM, zero_mul]
    · rw [characteristicPolynomial_eq_zero_of_not_loopless _ hN, mul_zero]

end Matroid
