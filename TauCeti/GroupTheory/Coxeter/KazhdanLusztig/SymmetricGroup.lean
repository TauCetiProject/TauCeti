/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Path
public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.QPolynomial
public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.RtPolynomial
public import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.Recurrence
import TauCeti.GroupTheory.Perm.LongestElement

/-!
# R- and Kazhdan–Lusztig polynomials in small symmetric groups

The full Bruhat interval on three letters gives a tilde-R polynomial with two terms.
`TauCeti.rtPolynomial_one_revPerm_three` specializes the reduced word calculation
`CoxeterSystem.rtPolynomial_one_simple_mul_simple_mul_simple` to the adjacent transpositions
of `TauCeti.permCoxeterSystem`. In lexicographic order on the transpositions,
`TauCeti.sublistBruhatPaths_one_revPerm_three` identifies the paths of lengths one and three
that give the two terms. The length formula
`TauCeti.permCoxeterSystem_length_revPerm` verifies that the word for `Fin.revPerm` is reduced.

`TauCeti.rPolynomial_one_revPerm_three` gives the ordinary R-polynomial.
`TauCeti.pPolynomial_eq_one_of_bruhatLE_three` and
`TauCeti.qPolynomial_eq_one_of_bruhatLE_three` give the three-letter P- and Q-values.
On four letters, `TauCeti.pPolynomial_2134_4231` and `TauCeti.pPolynomial_1324_3412`
prove $P_{2134,4231}=P_{1324,3412}=1+q$, examples different from one on comparable pairs.
The KL computations use
the right-descent recurrence and the subword criterion for the correction terms.
On three letters, the comparable P-polynomials are one, so the Eulerian identity
also makes the inverse polynomials one on the same intervals.

The normalization and recurrence are those of A. Björner and F. Brenti,
*Combinatorics of Coxeter Groups*, Springer GTM 231 (2005), Theorem 5.1.7 and
Propositions 5.3.1–5.3.2.
-/

public section

open Polynomial

namespace TauCeti

private theorem simple_zero_mul_simple_one_mul_simple_zero :
    (permCoxeterSystem 3).simple 0 * (permCoxeterSystem 3).simple 1 *
      (permCoxeterSystem 3).simple 0 = Fin.revPerm := by
  simp only [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]
  decide

private theorem length_revPerm_three : (permCoxeterSystem 3).length Fin.revPerm = 3 := by
  rw [permCoxeterSystem_length_revPerm]
  decide

/-- In lexicographic order on the three transpositions, the increasing paths from
the identity to the longest permutation are the direct reflection and the path
using all three labels. -/
theorem sublistBruhatPaths_one_revPerm_three :
    (permCoxeterSystem 3).sublistBruhatPaths 1 Fin.revPerm
        [Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2] =
      {[Equiv.swap 0 2], [Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2]} := by
  let cs := permCoxeterSystem 3
  have hw : cs.wordProd [0, 1, 0] = Fin.revPerm := by
    rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
      ← mul_assoc]
    exact simple_zero_mul_simple_one_mul_simple_zero
  have hr : cs.IsReduced [0, 1, 0] := by
    rw [CoxeterSystem.IsReduced, hw, length_revPerm_three]
    rfl
  have ht : cs.IsReflection (cs.wordProd [0, 1, 0]) := by
    rw [hw, ← simple_zero_mul_simple_one_mul_simple_zero]
    simpa using (cs.isReflection_simple 1).conj (cs.simple 0)
  have hs : (cs.rightInvSeq [0, 1, 0]).reverse =
      [Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2] := by
    simp only [cs, CoxeterSystem.rightInvSeq, permCoxeterSystem_simple,
      BraidGroup.transposition_eq_swap_castSucc_succ, permCoxeterSystem_wordProd_eq_prod_swap]
    decide
  have h := cs.sublistBruhatPaths_one_of_isReflection_of_length_eq_three hr ht rfl
  rw [hs, hw] at h
  have he : (Fin.revPerm : Equiv.Perm (Fin 3)) = Equiv.swap 0 2 := by decide
  rw [h, he]

/-- In the symmetric group on three letters, the tilde-R polynomial from the identity
to the reverse permutation is `q³ + q`. -/
@[simp↓] theorem rtPolynomial_one_revPerm_three :
    (permCoxeterSystem 3).rtPolynomial 1 Fin.revPerm = X ^ 3 + X := by
  rw [← simple_zero_mul_simple_one_mul_simple_zero]
  apply CoxeterSystem.rtPolynomial_one_simple_mul_simple_mul_simple
  rw [simple_zero_mul_simple_one_mul_simple_zero, length_revPerm_three]

/-- In the symmetric group on three letters, the R-polynomial from the identity
to the reverse permutation is `q³ - 2q² + 2q - 1`. -/
@[simp↓] theorem rPolynomial_one_revPerm_three :
    (permCoxeterSystem 3).rPolynomial 1 Fin.revPerm = X ^ 3 - 2 * X ^ 2 + 2 * X - 1 := by
  rw [← simple_zero_mul_simple_one_mul_simple_zero]
  apply CoxeterSystem.rPolynomial_one_simple_mul_simple_mul_simple
  rw [simple_zero_mul_simple_one_mul_simple_zero, length_revPerm_three]

local notation "π₄" => CoxeterSystem.wordProd (permCoxeterSystem 4)

open BraidGroup

-- The subword criterion reduces the descending elements below a reduced word
-- to a computable list of products of adjacent transpositions.
private def descendingSubwords {m : ℕ} (ω : List (Fin m)) (i : Fin m) :
    List (Equiv.Perm (Fin (m + 1))) :=
  (ω.sublists.map fun σ => (σ.map fun j : Fin m => Equiv.swap j.castSucc j.succ).prod).filter
    fun z => decide (z i.succ < z i.castSucc)

private theorem mem_descendingSubwords_iff {m : ℕ} {ω : List (Fin m)}
    (hω : (permCoxeterSystem (m + 1)).IsReduced ω) (i : Fin m)
    (z : Equiv.Perm (Fin (m + 1))) :
    z ∈ descendingSubwords ω i ↔
      (permCoxeterSystem (m + 1)).BruhatLE z ((permCoxeterSystem (m + 1)).wordProd ω) ∧
        (permCoxeterSystem (m + 1)).IsRightDescent z i := by
  rw [CoxeterSystem.bruhatLE_wordProd_iff_mem _ hω, isRightDescent_permCoxeterSystem_succ_iff,
    permCoxeterSystem_wordProd_eq_prod_swap]
  simp only [descendingSubwords, List.mem_filter, decide_eq_true_eq]
  -- Nat.sub reduces `m + 1 - 1` to `m`; reflexivity closes the remaining index conversion.
  rfl

-- Normalize closed permutation computations to products of adjacent swaps and inversion counts.
local macro "decide_perm_word" : tactic =>
  `(tactic| (simp (config := { zetaDelta := true, failIfUnchanged := false }) only
    [CoxeterSystem.IsReduced, permCoxeterSystem_simple, transposition_eq_swap_castSucc_succ,
      permCoxeterSystem_wordProd_eq_prod_swap, permCoxeterSystem_length_eq_card_inversion,
      isRightDescent_permCoxeterSystem_succ_iff,
      descendingSubwords] <;> decide))

/-- Every permutation of three letters has Coxeter length at most three. -/
private theorem length_le_three (v : Equiv.Perm (Fin 3)) : (permCoxeterSystem 3).length v ≤ 3 :=
  ((isLongest_permCoxeterSystem_revPerm 3).length_le v).trans_eq length_revPerm_three

/-- All Kazhdan–Lusztig polynomials on comparable pairs in the symmetric group on three
letters are one. -/
theorem pPolynomial_eq_one_of_bruhatLE_three {u v : Equiv.Perm (Fin 3)}
    (h : (permCoxeterSystem 3).BruhatLE u v) : (permCoxeterSystem 3).pPolynomial u v = 1 :=
  h.pPolynomial_eq_one_of_length_le_three (length_le_three v)

/-- All inverse Kazhdan–Lusztig polynomials on comparable pairs in the symmetric group on
three letters are one. -/
theorem qPolynomial_eq_one_of_bruhatLE_three {u v : Equiv.Perm (Fin 3)}
    (h : (permCoxeterSystem 3).BruhatLE u v) : (permCoxeterSystem 3).qPolynomial u v = 1 :=
  h.qPolynomial_eq_one_of_length_le_three (length_le_three v)

local notation "cs₄" => permCoxeterSystem 4

open scoped Classical in
private theorem descentSum_eq_zero {ω : List (Fin 3)} (hω : (cs₄).IsReduced ω)
    (u v : Equiv.Perm (Fin 4)) (i : Fin 3)
    (h : ∀ z ∈ descendingSubwords ω i,
      ¬(cs₄).BruhatLE u z ∨ Even ((cs₄).length (π₄ ω) - (cs₄).length z)) :
    ∑ z ∈ ((cs₄).interval_finite u (π₄ ω)).toFinset with (cs₄).IsRightDescent z i,
      (cs₄).kazhdanLusztigMu z (π₄ ω) •
        (X ^ (((cs₄).length v - (cs₄).length z) / 2) * (cs₄).pPolynomial u z) = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
  rcases h z ((mem_descendingSubwords_iff hω i z).mpr ⟨hz.1.2, hz.2⟩) with hnot | heven
  · exact (hnot hz.1.1).elim
  · rw [CoxeterSystem.kazhdanLusztigMu_of_even heven, zero_smul]

-- Removing the right descent at index 1 takes 4213 to 4123.
private theorem pPolynomial_2134_4213 :
    (cs₄).pPolynomial (π₄ [0]) (π₄ [2, 1, 0, 1]) = 1 := by
  classical
  have hred : (cs₄).IsReduced [2, 1, 0] := by decide_perm_word
  have hv : (cs₄).IsRightDescent (π₄ [2, 1, 0, 1]) 1 := by decide_perm_word
  have hu : ¬(cs₄).IsRightDescent (π₄ [0]) 1 := by decide_perm_word
  have hw : π₄ [2, 1, 0, 1] * (cs₄).simple 1 = π₄ [2, 1, 0] := by decide_perm_word
  have hu' : π₄ [0] * (cs₄).simple 1 = π₄ [0, 1] := by decide_perm_word
  have hs : descendingSubwords [2, 1, 0] 1 = [π₄ [1], π₄ [2, 1]] := by decide_perm_word
  have hnot : ¬(cs₄).BruhatLE (π₄ [0]) (π₄ [2, 1]) := by
    rw [CoxeterSystem.bruhatLE_wordProd_iff_mem _ (ω := [2, 1]) (by decide_perm_word)]
    decide_perm_word
  have hle : (cs₄).BruhatLE (π₄ [0]) (π₄ [2, 1, 0]) := by
    exact (cs₄).bruhatLE_wordProd_of_sublist hred (by decide)
  have hzero : (cs₄).pPolynomial (π₄ [0, 1]) (π₄ [2, 1, 0]) = 0 := by
    rw [CoxeterSystem.pPolynomial_eq_zero_iff, CoxeterSystem.bruhatLE_wordProd_iff_mem _ hred]
    decide_perm_word
  have hsum := descentSum_eq_zero hred (π₄ [0]) (π₄ [2, 1, 0, 1]) 1 (by
    rw [hs]
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · right
      rw [Nat.even_iff]
      decide_perm_word
    · exact Or.inl hnot)
  rw [(cs₄).pPolynomial_eq_of_isRightDescent hv, hw, hu', ite_eq_right hu, hsum, hzero,
    hle.pPolynomial_eq_one_of_length_sub_le_two (by decide_perm_word)]
  simp

/-- The Kazhdan–Lusztig polynomial from `2134` to `4231` in one-line notation is `1 + q`. -/
@[simp] theorem pPolynomial_2134_4231 :
    (cs₄).pPolynomial (Equiv.swap 0 1) (Equiv.swap 0 3) = 1 + X := by
  have huword : π₄ [0] = Equiv.swap 0 1 := by decide_perm_word
  have hvword : π₄ [2, 1, 0, 1, 2] = Equiv.swap 0 3 := by decide_perm_word
  rw [← huword, ← hvword]
  classical
  have hred : (cs₄).IsReduced [2, 1, 0, 1] := by decide_perm_word
  have hv : (cs₄).IsRightDescent (π₄ [2, 1, 0, 1, 2]) 2 := by decide_perm_word
  have hu : ¬(cs₄).IsRightDescent (π₄ [0]) 2 := by decide_perm_word
  have hw : π₄ [2, 1, 0, 1, 2] * (cs₄).simple 2 = π₄ [2, 1, 0, 1] := by decide_perm_word
  have hu' : π₄ [0] * (cs₄).simple 2 = π₄ [0, 2] := by decide_perm_word
  have hs : descendingSubwords [2, 1, 0, 1] 2 = [π₄ [2], π₄ [2, 0], π₄ [2]] := by
    decide_perm_word
  have hnot : ¬(cs₄).BruhatLE (π₄ [0]) (π₄ [2]) := by
    rw [CoxeterSystem.bruhatLE_wordProd_iff_mem _ (ω := [2]) (by decide_perm_word)]
    decide_perm_word
  have hle : (cs₄).BruhatLE (π₄ [0, 2]) (π₄ [2, 1, 0, 1]) := by
    rw [CoxeterSystem.bruhatLE_wordProd_iff_mem _ hred]
    decide_perm_word
  have hsum := descentSum_eq_zero hred (π₄ [0]) (π₄ [2, 1, 0, 1, 2]) 2 (by
    rw [hs]
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl hnot
    · right
      rw [Nat.even_iff]
      decide_perm_word
    · exact Or.inl hnot)
  rw [(cs₄).pPolynomial_eq_of_isRightDescent hv, hw, hu', ite_eq_right hu, hsum,
    pPolynomial_2134_4213, hle.pPolynomial_eq_one_of_length_sub_le_two (by decide_perm_word)]
  simp [add_comm]

/-- The Kazhdan–Lusztig polynomial from `1324` to `3412` in one-line notation is `1 + q`. -/
@[simp] theorem pPolynomial_1324_3412 :
    (cs₄).pPolynomial (Equiv.swap 1 2) (Equiv.swap 0 2 * Equiv.swap 1 3) = 1 + X := by
  have huword : π₄ [1] = Equiv.swap 1 2 := by decide_perm_word
  have hvword : π₄ [1, 2, 0, 1] = Equiv.swap 0 2 * Equiv.swap 1 3 := by decide_perm_word
  rw [← huword, ← hvword]
  classical
  have hred : (cs₄).IsReduced [1, 2, 0] := by decide_perm_word
  have hv : (cs₄).IsRightDescent (π₄ [1, 2, 0, 1]) 1 := by decide_perm_word
  have hu : (cs₄).IsRightDescent (π₄ [1]) 1 := by decide_perm_word
  have hw : π₄ [1, 2, 0, 1] * (cs₄).simple 1 = π₄ [1, 2, 0] := by decide_perm_word
  have hu' : π₄ [1] * (cs₄).simple 1 = 1 := by decide_perm_word
  have hs : descendingSubwords [1, 2, 0] 1 = [π₄ [1]] := by decide_perm_word
  have hle : (cs₄).BruhatLE (π₄ [1]) (π₄ [1, 2, 0]) := by
    exact (cs₄).bruhatLE_wordProd_of_sublist hred (by decide)
  have hsum := descentSum_eq_zero hred (π₄ [1]) (π₄ [1, 2, 0, 1]) 1 (by
    rw [hs]
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    right
    rw [Nat.even_iff]
    decide_perm_word)
  rw [(cs₄).pPolynomial_eq_of_isRightDescent hv, hw, hu', ite_eq_left hu, hsum,
    hle.pPolynomial_eq_one_of_length_sub_le_two (by decide_perm_word),
    ((cs₄).one_bruhatLE _).pPolynomial_eq_one_of_length_le_three (by decide_perm_word)]
  simp

end TauCeti
