/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.MultiplicativeSequence
public import TauCeti.Combinatorics.Enumerative.RiordanArray.Exponential
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
public import TauCeti.Order.Partition.Coarsen
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.SetPartitions

/-!
# Lower-interval sums of incidence functions on the partition lattices

Let `Π_n` be the lattice of set partitions of `Fin n`, ordered by refinement, and let `F = (F_n)` be
a sequence of incidence functions, one on each `Π_n`. Its *lower-interval sums* are the numbers
`L(F)_{n,k} = ∑_π F_n(⊥, π)`, with `π` running over the partitions of `Fin n` into `k` parts.

They form a lower triangular matrix, and convolution becomes the product of matrices, in the same
order: `L(F * G) = L(F) L(G)` for every `F` and every multiplicative `G`. The reason is that the
partitions coarser than `τ` are the partitions of the set of parts of `τ`, so that the sum of
`G_n(τ, π)` over the `π ≥ τ` with `k` parts depends only on the number `j` of parts of `τ`, and is
`L(G)_{j,k}`.

If `F` is multiplicative with `f`, then `L(F)_{n,k}` is the sum of `∏_{B ∈ π} f(#B)` over the
partitions `π` of `Fin n` into `k` parts, which is the value of the partial Bell polynomial
`B_{n,k}` at `f(1), f(2), …`. Over a `ℚ`-algebra this is the entry at `(n, k)` of the Bell matrix
`[1, E]`, for `E = ∑_{n ≥ 1} f(n) Xⁿ / n!`.

For the zeta functions the lower-interval sums are the Stirling numbers of the second kind, and for
the Möbius functions they are the signed Stirling numbers of the first kind. The second statement
follows from the first by the product rule for `μ * ζ = 1` and the orthogonality of the Stirling
numbers.

## Main definitions

* `TauCeti.PartitionIncidence.lowerIntervalSum F n k`: the sum of `F_n(⊥, π)` over the partitions
  `π` of `Fin n` into `k` parts.

## Main results

* `TauCeti.PartitionIncidence.lowerIntervalSum_mul`: the product rule `L(F * G) = L(F) L(G)` for
  multiplicative `G`.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith.lowerIntervalSum_eq_sum`: the lower-interval sums
  of a multiplicative sequence as sums of products over the parts.
* `TauCeti.PartitionIncidence.IsMultiplicativeWith.lowerIntervalSum_eq_expRiordanArray`: the
  lower-interval sums of a multiplicative sequence are the entries of a Bell matrix.
* `TauCeti.PartitionIncidence.lowerIntervalSum_one`,
  `TauCeti.PartitionIncidence.lowerIntervalSum_zeta` and
  `TauCeti.PartitionIncidence.lowerIntervalSum_mu`: the lower-interval sums of the identity, the
  zeta functions and the Möbius functions.

## References

* L. Comtet, *Advanced Combinatorics*, Reidel, 1974, [3a'], p. 133, and Theorem 3.3A, p. 134.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, (1.7), p. 16, and Exercise 1.2.4, p. 19.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.1.
-/

public section

open Finset PowerSeries

namespace TauCeti

namespace PartitionIncidence

variable {R : Type*}

section AddCommMonoid

variable [AddCommMonoid R]

/-- The *lower-interval sum* of `F` at `(n, k)`: the sum of `F_n(⊥, π)` over the partitions `π` of
`Fin n` into `k` parts. -/
def lowerIntervalSum (F : PartitionIncidence R) (n k : ℕ) : R :=
  ∑ π : Finpartition (univ : Finset (Fin n)) with #π.parts = k, F n ⊥ π

/-- The defining formula of the lower-interval sums. -/
theorem lowerIntervalSum_def (F : PartitionIncidence R) (n k : ℕ) :
    F.lowerIntervalSum n k =
      ∑ π : Finpartition (univ : Finset (Fin n)) with #π.parts = k, F n ⊥ π :=
  (rfl)

/-- The matrix of lower-interval sums is lower triangular. -/
theorem lowerIntervalSum_eq_zero_of_lt (F : PartitionIncidence R) {n k : ℕ} (h : n < k) :
    F.lowerIntervalSum n k = 0 := by
  rw [lowerIntervalSum_def, filter_eq_empty_iff.2, sum_empty]
  intro π _ hπ
  have := π.card_parts_le_card
  rw [card_fin] at this
  omega

/-- The diagonal lower-interval sums are the values at `(⊥, ⊥)`. -/
@[simp]
theorem lowerIntervalSum_self (F : PartitionIncidence R) (n : ℕ) :
    F.lowerIntervalSum n n = F n ⊥ ⊥ := by
  have h : ({π | #π.parts = n} : Finset (Finpartition (univ : Finset (Fin n)))) = {⊥} := by
    ext π
    rw [mem_filter_univ, mem_singleton]
    refine ⟨fun hπ ↦ (Finpartition.eq_of_le_of_card_parts_le bot_le ?_).symm, ?_⟩
    · rw [Finpartition.card_bot, card_fin, hπ]
    · rintro rfl
      rw [Finpartition.card_bot, card_fin]
  rw [lowerIntervalSum_def, h, sum_singleton]

/-- For `n ≠ 0`, no partition of `Fin n` has `0` parts, so column `0` vanishes. -/
theorem lowerIntervalSum_zero_right (F : PartitionIncidence R) {n : ℕ} (hn : n ≠ 0) :
    F.lowerIntervalSum n 0 = 0 := by
  have : NeZero n := ⟨hn⟩
  rw [lowerIntervalSum_def, filter_eq_empty_iff.2, sum_empty]
  exact fun π _ hπ ↦ univ_nonempty.ne_empty (Finpartition.parts_eq_empty_iff.1 (card_eq_zero.1 hπ))

/-- For `n ≠ 0`, column `1` consists of the values at `(⊥, ⊤)`. -/
theorem lowerIntervalSum_one_right (F : PartitionIncidence R) {n : ℕ} (hn : n ≠ 0) :
    F.lowerIntervalSum n 1 = F n ⊥ ⊤ := by
  have : NeZero n := ⟨hn⟩
  have huniv : (univ : Finset (Fin n)) ≠ ⊥ := univ_nonempty.ne_empty
  simp_rw [lowerIntervalSum_def, Finpartition.card_parts_eq_one_iff huniv]
  rw [filter_eq' univ, ite_eq_left (mem_univ _), sum_singleton]

/-- The lower-interval sums of `0` vanish. -/
@[simp]
theorem lowerIntervalSum_zero (n k : ℕ) :
    (0 : PartitionIncidence R).lowerIntervalSum n k = 0 := by
  simp [lowerIntervalSum_def]

/-- The lower-interval sums are additive. -/
@[simp]
theorem lowerIntervalSum_add (F G : PartitionIncidence R) (n k : ℕ) :
    (F + G).lowerIntervalSum n k = F.lowerIntervalSum n k + G.lowerIntervalSum n k := by
  simp [lowerIntervalSum_def, sum_add_distrib]

end AddCommMonoid

/-- The lower-interval sums of the identity form the identity matrix. -/
@[simp]
theorem lowerIntervalSum_one [NonAssocSemiring R] (n k : ℕ) :
    (1 : PartitionIncidence R).lowerIntervalSum n k = if n = k then 1 else 0 := by
  simp [lowerIntervalSum_def, IncidenceAlgebra.one_apply, sum_ite_eq]

/-- **Stirling numbers of the second kind.** The lower-interval sums of the zeta functions count the
partitions of `Fin n` into `k` parts. -/
@[simp]
theorem lowerIntervalSum_zeta [NonAssocSemiring R] (n k : ℕ) :
    lowerIntervalSum (fun _ ↦ IncidenceAlgebra.zeta R : PartitionIncidence R) n k =
      Nat.stirlingSecond n k := by
  simp [lowerIntervalSum_def, card_finpartition_filter_card_parts]

section CommSemiring

variable [CommSemiring R] {F G : PartitionIncidence R} {f : ℕ → R} {n : ℕ}

namespace IsMultiplicativeWith

/-- The lower-interval sums of a sequence that is multiplicative with `f` are the sums, over the
partitions of `Fin n` into `k` parts, of the products of the values of `f` at the sizes of the
parts. This is the value of the partial Bell polynomial `B_{n,k}` at `f`. -/
theorem lowerIntervalSum_eq_sum (hF : F.IsMultiplicativeWith f) (n k : ℕ) :
    F.lowerIntervalSum n k =
      ∑ π : Finpartition (univ : Finset (Fin n)) with #π.parts = k, ∏ B ∈ π.parts, f #B := by
  simp_rw [lowerIntervalSum_def, hF.apply_bot]

/-- For a sequence that is multiplicative with `f`, the sum of the products of the values of `f` at
the sizes of the parts, over the partitions of any finite set `s` into `k` parts, is the
lower-interval sum at `(#s, k)`. -/
theorem sum_finpartition_prod_eq_lowerIntervalSum {α : Type*} [DecidableEq α]
    (hF : F.IsMultiplicativeWith f) (s : Finset α) (k : ℕ) :
    ∑ P : Finpartition s with #P.parts = k, ∏ B ∈ P.parts, f #B = F.lowerIntervalSum #s k := by
  -- Both sides are sums of one function of the multiset of part sizes.
  have h := sum_finpartition_eq_of_card_eq (s := s) (t := (univ : Finset (Fin #s))) (by simp)
    fun m ↦ if Multiset.card m = k then (m.map f).prod else 0
  simpa only [hF.lowerIntervalSum_eq_sum, Multiset.card_map, card_val, Multiset.map_map,
    Function.comp_def, ← prod_eq_multiset_prod, ← sum_filter] using h

/-- On an upper interval, a multiplicative sequence is a product over the sizes of the parts of the
partition of the set of parts of `τ` that defines the coarser partition. -/
theorem apply_coarsen (hF : F.IsMultiplicativeWith f) (τ : Finpartition (univ : Finset (Fin n)))
    (ρ : Finpartition τ.parts) : F n τ (τ.coarsen ρ) = ∏ u ∈ ρ.parts, f #u := by
  rw [hF.apply_of_le (τ.le_coarsen ρ), τ.prod_parts_coarsen]
  exact prod_congr rfl fun u hu ↦ by rw [τ.filter_le_sup_id_eq (ρ.le hu)]

end IsMultiplicativeWith

/-- For a multiplicative sequence `G`, the sum of `G_n(τ, π)` over the partitions `π ≥ τ` with `k`
parts depends only on the number of parts of `τ`: it is the lower-interval sum at `(#τ, k)`. -/
theorem IsMultiplicative.sum_apply_eq_lowerIntervalSum (hG : G.IsMultiplicative)
    (τ : Finpartition (univ : Finset (Fin n))) (k : ℕ) :
    ∑ π with τ ≤ π ∧ #π.parts = k, G n τ π = G.lowerIntervalSum #τ.parts k := by
  have hg := hG.isMultiplicativeWith
  rw [← hg.sum_finpartition_prod_eq_lowerIntervalSum, ← filter_filter, sum_filter,
    τ.sum_filter_le_eq_sum_coarsen, sum_filter]
  simp_rw [Finpartition.card_parts_coarsen, hg.apply_coarsen]

/-- **The product rule for lower-interval sums.** If `G` is multiplicative, then the matrix of
lower-interval sums of `F * G` is the product of those of `F` and of `G`, in this order. There is no
hypothesis on `F`. -/
theorem lowerIntervalSum_mul (F : PartitionIncidence R) {G : PartitionIncidence R}
    (hG : G.IsMultiplicative) (n k : ℕ) :
    (F * G).lowerIntervalSum n k =
      ∑ j ∈ range (n + 1), F.lowerIntervalSum n j * G.lowerIntervalSum j k := by
  calc (F * G).lowerIntervalSum n k
      = ∑ π : Finpartition (univ : Finset (Fin n)) with #π.parts = k,
          ∑ τ with τ ≤ π, F n ⊥ τ * G n τ π := by
        rw [lowerIntervalSum_def]
        refine sum_congr rfl fun π _ ↦ ?_
        rw [Pi.mul_apply, IncidenceAlgebra.mul_apply, Icc_bot]
        exact sum_congr (by ext; simp) fun _ _ ↦ rfl
    _ = ∑ τ, ∑ π with τ ≤ π ∧ #π.parts = k, F n ⊥ τ * G n τ π :=
        sum_comm' fun π τ ↦ by simp [and_comm]
    _ = ∑ τ, F n ⊥ τ * G.lowerIntervalSum #τ.parts k := by
        simp_rw [← mul_sum, hG.sum_apply_eq_lowerIntervalSum]
    _ = ∑ j ∈ range (n + 1), F.lowerIntervalSum n j * G.lowerIntervalSum j k := by
        rw [sum_finpartition_eq_sum_range_card_parts, card_fin]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [lowerIntervalSum_def F, sum_mul]
        exact sum_congr rfl fun τ hτ ↦ by rw [(mem_filter.1 hτ).2]

/-- **Lower-interval sums are the entries of Bell matrices.** Over a `ℚ`-algebra, the lower-interval
sums of a sequence that is multiplicative with `f` are the entries of the exponential Riordan array
`[1, E]`, where `E = ∑_{n ≥ 1} f(n) Xⁿ / n!`. -/
theorem IsMultiplicativeWith.lowerIntervalSum_eq_expRiordanArray [Algebra ℚ R]
    (hF : F.IsMultiplicativeWith f) (n k : ℕ) :
    F.lowerIntervalSum n k = expRiordanArray 1 (egf fun m ↦ if m = 0 then 0 else f m) n k := by
  -- The value `f 0` plays no role, so it may be replaced by `0`.
  have hF' : F.IsMultiplicativeWith fun m ↦ if m = 0 then 0 else f m :=
    hF.isMultiplicativeWith_iff.2 fun m hm ↦ (ite_eq_right hm).symm
  refine (expRiordanArray_eq_of_factorial_smul_egf_eq
    (c := fun m ↦ F.lowerIntervalSum m k) ?_ n).symm
  rw [one_mul, ← egf_factorial_mul_coeff (egf _ ^ k), ← egf_smul, egf_inj]
  funext m
  rw [factorial_mul_coeff_egf_pow (fun m ↦ if m = 0 then 0 else f m) (by simp),
    ← hF'.lowerIntervalSum_eq_sum, Pi.smul_apply, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

end CommSemiring

/-- **Signed Stirling numbers of the first kind.** The sum of the Möbius function values `μ(⊥, π)`
over the partitions `π` of `Fin n` into `k` parts is `s(n, k)`. -/
@[simp]
theorem lowerIntervalSum_mu [CommRing R] (n k : ℕ) :
    lowerIntervalSum (fun _ ↦ IncidenceAlgebra.mu R : PartitionIncidence R) n k =
      signedStirlingFirst n k := by
  set M : PartitionIncidence R := fun _ ↦ IncidenceAlgebra.mu R
  -- The product rule for `μ * ζ = 1`.
  have hmul (m : ℕ) : ∑ j ∈ range (n + 1), M.lowerIntervalSum n j * (Nat.stirlingSecond j m : R) =
      if n = m then 1 else 0 := by
    have h : M * (fun _ ↦ IncidenceAlgebra.zeta R) = 1 :=
      funext fun _ ↦ IncidenceAlgebra.mu_mul_zeta R _
    simpa [h] using (M.lowerIntervalSum_mul isMultiplicativeWith_zeta.isMultiplicative n m).symm
  -- Orthogonality of the Stirling numbers, over `R` and with a common range of summation.
  have horth {j : ℕ} (hj : j ∈ range (n + 1)) :
      ∑ m ∈ range (n + 1), (Nat.stirlingSecond j m : R) * signedStirlingFirst m k =
        if j = k then 1 else 0 := by
    have h := congrArg (Int.cast (R := R)) (sum_stirlingSecond_mul_signedStirlingFirst j k)
    push_cast at h
    rw [← h]
    refine (sum_subset (range_subset_range.2 (by grind)) fun m _ hm ↦ ?_).symm
    rw [Nat.stirlingSecond_eq_zero_of_lt (by grind), Nat.cast_zero, zero_mul]
  calc M.lowerIntervalSum n k
      = ∑ j ∈ range (n + 1), M.lowerIntervalSum n j * if j = k then 1 else 0 := by
        rcases le_or_gt k n with h | h
        · simp [Nat.lt_succ_of_le h]
        · simp [h.not_ge, M.lowerIntervalSum_eq_zero_of_lt h]
    _ = ∑ m ∈ range (n + 1), (∑ j ∈ range (n + 1),
          M.lowerIntervalSum n j * (Nat.stirlingSecond j m : R)) * signedStirlingFirst m k := by
        simp_rw [sum_mul, mul_assoc]
        rw [sum_comm]
        exact sum_congr rfl fun j hj ↦ by rw [← mul_sum, horth hj]
    _ = signedStirlingFirst n k := by simp [hmul]

end PartitionIncidence

end TauCeti
