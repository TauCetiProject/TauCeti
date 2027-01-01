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
# Hit numbers of boards

For a board `B : Finset (α × α)` inside the square of a finite type `α` with `n` elements, the
*hits* of a permutation `w` of `α` are the cells of `B` on its graph, the cells `c ∈ B` with
`w c.1 = c.2`. The hit number `N_j(B)` is the number of permutations with exactly `j` hits, and the
hit polynomial of `B` is `∑_j N_j(B) x^j`. The hit numbers are determined by the rook numbers
`r_k(B)`: counting the permutations with a marked set of `k` hits in two ways gives
`∑_j C(j, k) N_j(B) = r_k(B) (n - k)!`, and hence the hit polynomial is
`∑_k r_k(B) (n - k)! (x - 1)^k`. In particular the number of permutations avoiding `B` is
`∑_k (-1)^k r_k(B) (n - k)!`, the classical solution to the problem of permutations with
restricted positions; for the diagonal board this counts derangements, and for the ménage board it
is Touchard's formula.

## Main definitions

* `Finset.hitNumber B j`: the number of permutations whose graph meets `B` in exactly `j` cells.
* `Finset.hitPolynomial R B`: the polynomial over `R` whose `j`-th coefficient is `N_j(B)`.

## Main results

* `Finset.IsNonattacking.card_filter_forall_apply_eq`: a nonattacking set `C` of cells lies on the
  graph of exactly `(n - #C)!` permutations.
* `Finset.sum_choose_mul_hitNumber`: the marked-hit count `∑_j C(j, k) N_j = r_k (n - k)!`.
* `Finset.sum_hitNumber_mul_add_one_pow`, `Finset.hitPolynomial_eq_sum_rookNumber_mul_factorial`:
  the hit polynomial in terms of the rook numbers (Stanley, Theorem 2.3.1, (2.22)).
* `Finset.hitNumber_zero_eq_sum`: the number of permutations avoiding `B` (Stanley, (2.23)).
* `Finset.hitNumber_eq_of_rookNumber_eq`: the rook numbers of a board determine its hit numbers. In
  particular the hit numbers do not change when rows and columns are relabelled or exchanged.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., Cambridge University Press, 2012,
  §2.3, Theorem 2.3.1.
* I. Kaplansky and J. Riordan, *The problem of the rooks and its applications*, Duke Math. J. 13
  (1946), 259–268.
* J. Riordan, *An Introduction to Combinatorial Analysis*, Wiley, New York, 1958, Chapters 7–8.
-/

public section

open Equiv

namespace Finset

variable {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']

/-- A nonattacking set `C` of cells of `α × α` lies on the graph of exactly `(n - #C)!`
permutations of `α`, where `n` is the number of elements of `α`. -/
theorem IsNonattacking.card_filter_forall_apply_eq {C : Finset (α × α)} (hC : C.IsNonattacking) :
    #{w : Perm α | ∀ c ∈ C, w c.1 = c.2} = (Fintype.card α - #C).factorial := by
  rw [← Fintype.card_subtype]
  simpa using Nat.card_subtype_equiv_forall_apply_eq rfl
    (Set.injOn_iff_injective.1 hC.injOn_fst) (Set.injOn_iff_injective.1 hC.injOn_snd)

omit [Fintype α] in
/-- The hits of a permutation on a board are nonattacking. -/
theorem isNonattacking_filter_apply_eq (B : Finset (α × α)) (w : Perm α) :
    {c ∈ B | w c.1 = c.2}.IsNonattacking :=
  isNonattacking_of_forall_apply_eq w.injective fun _ hc ↦ (mem_filter.1 hc).2

/-! ### Hit numbers -/

/-- The hit number `N_j(B)`: the number of permutations of `α` whose graph meets the board `B` in
exactly `j` cells. -/
def hitNumber (B : Finset (α × α)) (j : ℕ) : ℕ :=
  #{w : Perm α | #{c ∈ B | w c.1 = c.2} = j}

theorem hitNumber_def (B : Finset (α × α)) (j : ℕ) :
    B.hitNumber j = #{w : Perm α | #{c ∈ B | w c.1 = c.2} = j} :=
  (rfl)

/-- The hit number `N_0(B)` counts the permutations whose graph avoids `B`. -/
theorem hitNumber_zero (B : Finset (α × α)) :
    B.hitNumber 0 = #{w : Perm α | ∀ c ∈ B, w c.1 ≠ c.2} := by
  simp [hitNumber_def, filter_eq_empty_iff]

/-- No permutation of a type with `n` elements has more than `n` hits. -/
theorem hitNumber_eq_zero_of_card_lt (B : Finset (α × α)) {j : ℕ} (hj : Fintype.card α < j) :
    B.hitNumber j = 0 := by
  rw [hitNumber_def, card_eq_zero, filter_eq_empty_iff]
  exact fun w _ h ↦ (card_filter_apply_eq_le B w).not_gt (h ▸ hj)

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
  have h (w : Perm α) : #{c : α × α | w c.1 = c.2} = Fintype.card α := by
    simp only [card_filter, ← univ_product_univ, sum_product]
    simp
  split_ifs with hj <;> simp [hitNumber_def, h, hj, Ne.symm, Fintype.card_perm]

/-- Summing a function of the number of hits over all permutations, grouped by the number of
hits. -/
private theorem sum_hitNumber_smul {M : Type*} [AddCommMonoid M] (B : Finset (α × α))
    (f : ℕ → M) :
    ∑ j ∈ range (Fintype.card α + 1), B.hitNumber j • f j =
      ∑ w : Perm α, f #{c ∈ B | w c.1 = c.2} := by
  rw [← sum_fiberwise_of_maps_to (g := fun w : Perm α ↦ #{c ∈ B | w c.1 = c.2})
    (t := range (Fintype.card α + 1)) fun w _ ↦ mem_range_succ_iff.2 (card_filter_apply_eq_le B w)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hitNumber_def, ← sum_const]
  exact sum_congr rfl fun w hw ↦ by rw [(mem_filter.1 hw).2]

/-- **The marked-hit count.** Counting the permutations together with a set of `k` of their hits
in two ways: `∑_j C(j, k) N_j(B) = r_k(B) (n - k)!`. -/
theorem sum_choose_mul_hitNumber (B : Finset (α × α)) (k : ℕ) :
    ∑ j ∈ range (Fintype.card α + 1), j.choose k * B.hitNumber j =
      B.rookNumber k * (Fintype.card α - k).factorial := by
  simp_rw [mul_comm _ (B.hitNumber _), ← smul_eq_mul, sum_hitNumber_smul, smul_eq_mul,
    ← card_powersetCard]
  -- Exchange the permutation and the marked set of `k` hits.
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Perm α)))
    (t := B.powersetCard k) (r := fun w C ↦ ∀ c ∈ C, w c.1 = c.2)
  have habove (w : Perm α) : (B.powersetCard k).bipartiteAbove (fun w C ↦ ∀ c ∈ C, w c.1 = c.2) w =
      {c ∈ B | w c.1 = c.2}.powersetCard k := by
    -- The two sides decide `∀ c ∈ C, w c.1 = c.2` by different instances.
    rw [bipartiteAbove, powersetCard_filter]
    congr!
  simp only [habove] at hdc
  rw [hdc, rookNumber_eq_card_filter, card_eq_sum_ones, sum_filter, sum_mul]
  refine sum_congr rfl fun C hC ↦ ?_
  obtain ⟨-, rfl⟩ := mem_powersetCard.1 hC
  split_ifs with hna
  · rw [one_mul, bipartiteBelow, hna.card_filter_forall_apply_eq]
  · rw [zero_mul, card_eq_zero, bipartiteBelow, filter_eq_empty_iff]
    exact fun w _ h ↦ hna (isNonattacking_of_forall_apply_eq w.injective h)

/-- The hit numbers add up to the number `n!` of permutations. -/
@[simp]
theorem sum_hitNumber (B : Finset (α × α)) :
    ∑ j ∈ range (Fintype.card α + 1), B.hitNumber j = (Fintype.card α).factorial := by
  simpa using sum_choose_mul_hitNumber B 0

/-- **Theorem 2.3.1**, evaluated at `y + 1`: `∑_j N_j(B) (y + 1)^j = ∑_k r_k(B) (n - k)! y^k` in
any semiring. -/
theorem sum_hitNumber_mul_add_one_pow {R : Type*} [Semiring R] (B : Finset (α × α)) (y : R) :
    ∑ j ∈ range (Fintype.card α + 1), (B.hitNumber j : R) * (y + 1) ^ j =
      ∑ k ∈ range (Fintype.card α + 1),
        ((B.rookNumber k * (Fintype.card α - k).factorial : ℕ) : R) * y ^ k := by
  -- Expand `(y + 1) ^ j` over the binomial coefficients `C(j, k)` with `k ≤ n`.
  have hexp {j : ℕ} (hj : j ∈ range (Fintype.card α + 1)) :
      (y + 1) ^ j = ∑ k ∈ range (Fintype.card α + 1), (j.choose k : R) * y ^ k := by
    rw [(Commute.one_right y).add_pow, ← sum_subset (f := fun k ↦ (j.choose k : R) * y ^ k)
      (range_subset_range.2 (show j + 1 ≤ Fintype.card α + 1 by simp at hj; omega))]
    · exact sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, Nat.cast_comm]
    · intro k _ hk
      rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), Nat.cast_zero, zero_mul]
  calc ∑ j ∈ range (Fintype.card α + 1), (B.hitNumber j : R) * (y + 1) ^ j
      = ∑ j ∈ range (Fintype.card α + 1), ∑ k ∈ range (Fintype.card α + 1),
          ((j.choose k * B.hitNumber j : ℕ) : R) * y ^ k := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [hexp hj, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, Nat.cast_comm (B.hitNumber j), Nat.cast_mul]
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← sum_mul, ← Nat.cast_sum, sum_choose_mul_hitNumber]

/-- **Theorem 2.3.1** for hit numbers, at an arbitrary element of a ring:
`∑_j N_j(B) x^j = ∑_k r_k(B) (n - k)! (x - 1)^k`. -/
theorem sum_hitNumber_mul_pow {R : Type*} [Ring R] (B : Finset (α × α)) (x : R) :
    ∑ j ∈ range (Fintype.card α + 1), (B.hitNumber j : R) * x ^ j =
      ∑ k ∈ range (Fintype.card α + 1),
        ((B.rookNumber k * (Fintype.card α - k).factorial : ℕ) : R) * (x - 1) ^ k := by
  rw [← sum_hitNumber_mul_add_one_pow, sub_add_cancel]

/-- **Stanley, (2.23).** The number of permutations whose graph avoids the board `B` is
`∑_k (-1)^k r_k(B) (n - k)!`. -/
theorem hitNumber_zero_eq_sum (B : Finset (α × α)) :
    (B.hitNumber 0 : ℤ) = ∑ k ∈ range (Fintype.card α + 1),
      (-1) ^ k * (B.rookNumber k : ℤ) * (Fintype.card α - k).factorial := by
  have h := sum_hitNumber_mul_add_one_pow B (-1 : ℤ)
  rw [neg_add_cancel, sum_range_succ', sum_eq_zero fun j _ ↦ by simp, zero_add, pow_zero,
    mul_one] at h
  rw [h]
  exact sum_congr rfl fun k _ ↦ by push_cast; ring

/-! ### Hit polynomials -/

section Polynomial

open Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The hit polynomial `∑_j N_j(B) x^j` of a board `B` in `α × α`, over a semiring `R`. -/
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

/-- The hit polynomial is the sum over all permutations of `x` to the number of their hits. -/
theorem hitPolynomial_eq_sum_perm (B : Finset (α × α)) :
    B.hitPolynomial R = ∑ w : Perm α, X ^ #{c ∈ B | w c.1 = c.2} := by
  rw [hitPolynomial_def, ← sum_hitNumber_smul]
  simp_rw [nsmul_eq_mul]

@[simp]
theorem hitPolynomial_empty :
    (∅ : Finset (α × α)).hitPolynomial R = ((Fintype.card α).factorial : R[X]) := by
  simp [hitPolynomial_eq_sum_perm, Fintype.card_perm]

/-- Hit polynomials over different semirings correspond under change of coefficients. -/
@[simp]
theorem map_hitPolynomial {S : Type*} [Semiring S] (f : R →+* S) (B : Finset (α × α)) :
    (B.hitPolynomial R).map f = B.hitPolynomial S := by
  ext j
  simp

end Semiring

/-- **Theorem 2.3.1, (2.22).** The hit polynomial of a board in terms of its rook numbers:
`∑_j N_j(B) x^j = ∑_k r_k(B) (n - k)! (x - 1)^k`. -/
theorem hitPolynomial_eq_sum_rookNumber_mul_factorial (R : Type*) [Ring R]
    (B : Finset (α × α)) :
    B.hitPolynomial R = ∑ k ∈ range (Fintype.card α + 1),
      ((B.rookNumber k * (Fintype.card α - k).factorial : ℕ) : R[X]) * (X - 1) ^ k :=
  sum_hitNumber_mul_pow B X

end Polynomial

/-! ### Dependence on the rook numbers -/

/-- The hit numbers of a board are determined by its rook numbers and by the number of rows. -/
theorem hitNumber_eq_of_rookNumber_eq {B : Finset (α × α)} {B' : Finset (α' × α')}
    (hcard : Fintype.card α = Fintype.card α') (h : ∀ k, B.rookNumber k = B'.rookNumber k)
    (j : ℕ) : B.hitNumber j = B'.hitNumber j := by
  have hpoly : B.hitPolynomial ℤ = B'.hitPolynomial ℤ := by
    simp only [hitPolynomial_eq_sum_rookNumber_mul_factorial, h, hcard]
  simpa using congrArg (fun p : Polynomial ℤ ↦ p.coeff j) hpoly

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
