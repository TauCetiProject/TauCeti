/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.Enumerative.Rook.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Data.Finite.Equiv
import TauCeti.Data.Finset.Card
import TauCeti.Data.Finset.Powerset

/-!
# Hit numbers of boards and permutations with restricted positions

Let `α` be a finite type with `n` elements and let `B : Finset (α × α)` be a board. A permutation
`w` of `α` *hits* `B` in the cells `(a, w a)` of its graph that belong to `B`, and the hit number
`N_j(B)` is the number of permutations with exactly `j` hits. In particular `N_0(B)` counts the
permutations `w` all of whose positions `(a, w a)` avoid `B`.

Hit numbers are computed from rook numbers. Counting the permutations with `k` marked hits in two
ways gives `∑_j C(j, k) N_j(B) = r_k(B) (n - k)!`, because `k` nonattacking cells lie in the graphs
of `(n - k)!` permutations and other sets of cells in none. As an identity of polynomials this is
`∑_j N_j(B) x^j = ∑_k r_k(B) (n - k)! (x - 1)^k`, and its value at `x = 0` is a formula for the
number of permutations avoiding `B`. The polynomial identity can also be read as inclusion–exclusion
for the permutations, the properties of `w` being the cells of `B` that it hits.

## Main definitions

* `Finset.hitNumber B j`: the number of permutations whose graph meets `B` in exactly `j` cells.
* `Finset.hitPolynomial R B`: the polynomial over `R` whose `j`-th coefficient is `N_j(B)`.

## Main results

* `Finset.IsNonattacking.card_perm_forall_apply_eq`: a nonattacking set of `k` cells lies in the
  graphs of `(n - k)!` permutations.
* `Finset.sum_choose_mul_hitNumber`: the count of permutations with `k` marked hits.
* `Finset.sum_hitNumber_mul_add_one_pow`: `∑_j N_j(B) (y + 1)^j = ∑_k r_k(B) (n - k)! y^k` for `y`
  in any semiring.
* `Finset.hitPolynomial_eq_sum_rookNumber`: the hit polynomial in terms of the rook numbers.
* `Finset.hitNumber_zero_eq_sum_rookNumber`: the number of permutations avoiding `B`.
* `Finset.hitNumber_eq_of_rookNumber_eq`: the rook numbers of a board determine its hit numbers.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.3, Theorem 2.3.1, equations (2.22) and (2.23).
* I. Kaplansky and J. Riordan, *The problem of the rooks and its applications*, Duke Math. J. 13
  (1946), 259–268.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0). The following statements, and some of
  their proofs, are adapted from it, for boards on any finite type: in
  `EnumerativeCombinatorics/Definitions.lean`, `hitNumber` and `hitPolynomial`; and in
  `EnumerativeCombinatorics/InclusionExclusion/RookPolynomial.lean`, `card_perm_extending` (here
  `Finset.IsNonattacking.card_perm_forall_apply_eq`), `hitPolynomial_eq_sum_pow_card` (here
  `Finset.hitPolynomial_eq_sum_X_pow`), `hitPolynomial_eq_sum_rookNumber` and
  `hitNumber_zero_eq_sum_rookNumber`.
-/

public section

open Polynomial

namespace Finset

variable {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']

/-! ### Permutations through a set of cells -/

/-- A nonattacking set `C` of cells lies in the graphs of `(n - #C)!` permutations of a type with
`n` elements. -/
theorem IsNonattacking.card_perm_forall_apply_eq {C : Finset (α × α)} (hC : C.IsNonattacking) :
    #{w : Equiv.Perm α | ∀ c ∈ C, w c.1 = c.2} = (Fintype.card α - #C).factorial := by
  rw [← Fintype.card_subtype]
  simpa using Nat.card_subtype_equiv_forall_apply_eq rfl
    (Set.injOn_iff_injective.1 hC.injOn_fst) (Set.injOn_iff_injective.1 hC.injOn_snd)

/-! ### Hit numbers -/

/-- The hit number `N_j(B)`: the number of permutations whose graph meets the board `B` in exactly
`j` cells. -/
def hitNumber (B : Finset (α × α)) (j : ℕ) : ℕ :=
  #{w : Equiv.Perm α | #{c ∈ B | w c.1 = c.2} = j}

theorem hitNumber_def (B : Finset (α × α)) (j : ℕ) :
    B.hitNumber j = #{w : Equiv.Perm α | #{c ∈ B | w c.1 = c.2} = j} :=
  (rfl)

/-- The permutations with no hits are those avoiding every cell of the board. -/
theorem hitNumber_zero (B : Finset (α × α)) :
    B.hitNumber 0 = #{w : Equiv.Perm α | ∀ c ∈ B, w c.1 ≠ c.2} := by
  simp [hitNumber_def, filter_eq_empty_iff]

/-- No permutation of a type with `n` elements has more than `n` hits. -/
theorem hitNumber_eq_zero_of_card_lt (B : Finset (α × α)) {j : ℕ} (hj : Fintype.card α < j) :
    B.hitNumber j = 0 := by
  rw [hitNumber_def, card_eq_zero, filter_eq_empty_iff]
  exact fun w _ h ↦ (h ▸ hj).not_ge (B.card_filter_apply_eq_le w)

/-- No permutation has a hit on the empty board, so `N_0 = n!` and the other hit numbers vanish. -/
@[simp]
theorem hitNumber_empty (j : ℕ) :
    (∅ : Finset (α × α)).hitNumber j = if j = 0 then (Fintype.card α).factorial else 0 := by
  split_ifs with hj <;> simp [hitNumber_def, hj, Ne.symm, Fintype.card_perm]

/-- On the board of all cells of a type with `n` elements every permutation has `n` hits. -/
@[simp]
theorem hitNumber_univ (j : ℕ) :
    (univ : Finset (α × α)).hitNumber j =
      if j = Fintype.card α then (Fintype.card α).factorial else 0 := by
  have h (w : Equiv.Perm α) : #{c : α × α | w c.1 = c.2} = Fintype.card α := by
    simp only [card_filter, ← univ_product_univ, sum_product]
    simp
  split_ifs with hj <;> simp [hitNumber_def, h, hj, Ne.symm, Fintype.card_perm]

/-- Summing a function of the number of hits over all permutations. -/
theorem sum_hitNumber_nsmul {M : Type*} [AddCommMonoid M] (B : Finset (α × α)) (f : ℕ → M) :
    ∑ j ∈ range (Fintype.card α + 1), B.hitNumber j • f j =
      ∑ w : Equiv.Perm α, f #{c ∈ B | w c.1 = c.2} := by
  simpa only [hitNumber_def, sum_const] using sum_fiberwise_of_maps_to'
    (s := (univ : Finset (Equiv.Perm α)))
    (fun w _ ↦ mem_range.2 (Order.lt_add_one_iff.2 (B.card_filter_apply_eq_le w))) f

/-- Every permutation has some number of hits. -/
theorem sum_hitNumber (B : Finset (α × α)) :
    ∑ j ∈ range (Fintype.card α + 1), B.hitNumber j = (Fintype.card α).factorial := by
  simpa [Fintype.card_perm] using B.sum_hitNumber_nsmul fun _ ↦ (1 : ℕ)

/-- **Marked hits.** Counting in two ways the permutations with a marked set of `k` hits: choosing
the permutation first gives `∑_j C(j, k) N_j(B)`, and choosing the marked cells first gives
`r_k(B) (n - k)!`. -/
theorem sum_choose_mul_hitNumber (B : Finset (α × α)) (k : ℕ) :
    ∑ j ∈ range (Fintype.card α + 1), j.choose k * B.hitNumber j =
      B.rookNumber k * (Fintype.card α - k).factorial := by
  have hcard (C : Finset (α × α)) (hC : C ∈ B.powersetCard k) :
      #{w : Equiv.Perm α | ∀ c ∈ C, w c.1 = c.2} =
        if C.IsNonattacking then (Fintype.card α - k).factorial else 0 := by
    split_ifs with h
    · rw [h.card_perm_forall_apply_eq, (mem_powersetCard.1 hC).2]
    · exact card_eq_zero.2 <| filter_eq_empty_iff.2 fun w _ hw ↦
        h (isNonattacking_of_forall_apply_eq w.injective hw)
  calc
    _ = ∑ w : Equiv.Perm α, (#{c ∈ B | w c.1 = c.2}).choose k := by
      simpa [mul_comm] using B.sum_hitNumber_nsmul (·.choose k)
    _ = ∑ w : Equiv.Perm α, #{C ∈ B.powersetCard k | ∀ c ∈ C, w c.1 = c.2} := by
      refine sum_congr rfl fun w _ ↦ ?_
      -- The two sides decide `∀ c ∈ C, w c.1 = c.2` by different instances.
      rw [← card_powersetCard, powersetCard_filter, filter_congr_decidable]
    _ = ∑ C ∈ B.powersetCard k, #{w : Equiv.Perm α | ∀ c ∈ C, w c.1 = c.2} :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = _ := by
      rw [sum_congr rfl hcard, ← sum_filter, sum_const, smul_eq_mul, rookNumber_eq_card_filter]

/-- For `y` in any semiring, `∑_j N_j(B) (y + 1)^j = ∑_k r_k(B) (n - k)! y^k`. -/
theorem sum_hitNumber_mul_add_one_pow {R : Type*} [Semiring R] (B : Finset (α × α)) (y : R) :
    ∑ j ∈ range (Fintype.card α + 1), (B.hitNumber j : R) * (y + 1) ^ j =
      ∑ k ∈ range (Fintype.card α + 1),
        ((B.rookNumber k * (Fintype.card α - k).factorial : ℕ) : R) * y ^ k := by
  have hpow (j : ℕ) (hj : j ∈ range (Fintype.card α + 1)) :
      (y + 1) ^ j = ∑ k ∈ range (Fintype.card α + 1), j.choose k • y ^ k := by
    rw [(Commute.one_right y).add_pow]
    simp only [one_pow, mul_one, ← nsmul_eq_mul']
    refine sum_subset (range_subset_range.2 (mem_range.1 hj)) fun k _ hk ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), zero_nsmul]
  simp only [← nsmul_eq_mul, ← sum_choose_mul_hitNumber, Finset.sum_smul, mul_nsmul]
  rw [sum_congr rfl fun j hj ↦ by rw [hpow j hj, smul_sum], sum_comm]

/-- **The number of permutations avoiding a board** (Stanley, (2.23)): it is
`∑_k (-1)^k r_k(B) (n - k)!`. -/
theorem hitNumber_zero_eq_sum_rookNumber (B : Finset (α × α)) :
    (B.hitNumber 0 : ℤ) = ∑ k ∈ range (Fintype.card α + 1),
      (-1) ^ k * ((B.rookNumber k * (Fintype.card α - k).factorial : ℕ) : ℤ) := by
  simpa [sum_range_succ', mul_comm] using B.sum_hitNumber_mul_add_one_pow (-1 : ℤ)

/-! ### Hit polynomials -/

section Polynomial

variable (R : Type*)

section Semiring

variable [Semiring R]

/-- The hit polynomial `∑_j N_j(B) x^j` of a board `B`, over a semiring `R`. -/
noncomputable def hitPolynomial (B : Finset (α × α)) : R[X] :=
  ∑ j ∈ range (Fintype.card α + 1), (B.hitNumber j : R[X]) * X ^ j

theorem hitPolynomial_def (B : Finset (α × α)) :
    B.hitPolynomial R = ∑ j ∈ range (Fintype.card α + 1), (B.hitNumber j : R[X]) * X ^ j :=
  (rfl)

/-- The coefficients of the hit polynomial are the hit numbers. -/
@[simp]
theorem coeff_hitPolynomial (B : Finset (α × α)) (j : ℕ) :
    (B.hitPolynomial R).coeff j = B.hitNumber j := by
  simp only [hitPolynomial_def, finsetSum_coeff, ← C_eq_natCast, coeff_C_mul_X_pow, sum_ite_eq,
    mem_range, Order.lt_add_one_iff, ite_eq_left_iff, not_le]
  intro hj
  rw [hitNumber_eq_zero_of_card_lt B hj, Nat.cast_zero]

/-- The hit polynomial is the sum of `x^h` over all permutations, where `h` is the number of
hits. -/
theorem hitPolynomial_eq_sum_X_pow (B : Finset (α × α)) :
    B.hitPolynomial R = ∑ w : Equiv.Perm α, X ^ #{c ∈ B | w c.1 = c.2} := by
  simp only [hitPolynomial_def, ← nsmul_eq_mul, sum_hitNumber_nsmul]

@[simp]
theorem hitPolynomial_empty :
    (∅ : Finset (α × α)).hitPolynomial R = ((Fintype.card α).factorial : R[X]) := by
  simp [hitPolynomial_eq_sum_X_pow, Fintype.card_perm]

variable {R} in
/-- Hit polynomials over different semirings correspond under change of coefficients. -/
@[simp]
theorem map_hitPolynomial {S : Type*} [Semiring S] (f : R →+* S) (B : Finset (α × α)) :
    (B.hitPolynomial R).map f = B.hitPolynomial S := by
  ext j
  simp

end Semiring

/-- **The hit polynomial in terms of rook numbers** (Stanley, Theorem 2.3.1, (2.22)):
`∑_j N_j(B) x^j = ∑_k r_k(B) (n - k)! (x - 1)^k`. -/
theorem hitPolynomial_eq_sum_rookNumber [Ring R] (B : Finset (α × α)) :
    B.hitPolynomial R = ∑ k ∈ range (Fintype.card α + 1),
      ((B.rookNumber k * (Fintype.card α - k).factorial : ℕ) : R[X]) * (X - 1) ^ k := by
  rw [← sum_hitNumber_mul_add_one_pow, sub_add_cancel, hitPolynomial_def]

end Polynomial

/-! ### Dependence on the rook numbers -/

/-- The hit numbers of a board are determined by its rook numbers and by the number of rows. -/
theorem hitNumber_eq_of_rookNumber_eq {B : Finset (α × α)} {B' : Finset (α' × α')}
    (hcard : Fintype.card α = Fintype.card α') (h : ∀ k, B.rookNumber k = B'.rookNumber k)
    (j : ℕ) : B.hitNumber j = B'.hitNumber j := by
  have hpoly : B.hitPolynomial ℤ = B'.hitPolynomial ℤ := by
    simp only [hitPolynomial_eq_sum_rookNumber, h, hcard]
  simpa using congrArg (fun p : ℤ[X] ↦ p.coeff j) hpoly

/-- Relabelling the rows and the columns does not change the hit numbers. -/
@[simp]
theorem hitNumber_map_prodMap (e f : α ≃ α') (B : Finset (α × α)) (j : ℕ) :
    (B.map (e.toEmbedding.prodMap f.toEmbedding)).hitNumber j = B.hitNumber j :=
  hitNumber_eq_of_rookNumber_eq (Fintype.card_congr e).symm (by simp) j

/-- Exchanging rows and columns does not change the hit numbers. -/
@[simp]
theorem hitNumber_map_prodComm (B : Finset (α × α)) (j : ℕ) :
    (B.map (Equiv.prodComm α α).toEmbedding).hitNumber j = B.hitNumber j :=
  hitNumber_eq_of_rookNumber_eq rfl (by simp) j

/-- Relabelling the rows and the columns does not change the hit polynomial. -/
@[simp]
theorem hitPolynomial_map_prodMap (R : Type*) [Semiring R] (e f : α ≃ α') (B : Finset (α × α)) :
    (B.map (e.toEmbedding.prodMap f.toEmbedding)).hitPolynomial R = B.hitPolynomial R := by
  ext j
  simp

/-- Exchanging rows and columns does not change the hit polynomial. -/
@[simp]
theorem hitPolynomial_map_prodComm (R : Type*) [Semiring R] (B : Finset (α × α)) :
    (B.map (Equiv.prodComm α α).toEmbedding).hitPolynomial R = B.hitPolynomial R := by
  ext j
  simp

end Finset
