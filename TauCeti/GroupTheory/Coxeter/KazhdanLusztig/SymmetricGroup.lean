/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
of `TauCeti.permCoxeterSystem`. The length formula
`TauCeti.permCoxeterSystem_length_revPerm` verifies that the word for `Fin.revPerm` is reduced.

The ordinary R-polynomial follows by Laurent normalization. The KL computations use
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

/-- In the symmetric group on three letters, the tilde-R polynomial from the identity
to the reverse permutation is `q³ + q`. -/
@[simp↓] theorem rtPolynomial_one_revPerm_three :
    (permCoxeterSystem 3).rtPolynomial 1 Fin.revPerm = X ^ 3 + X := by
  have hw : (permCoxeterSystem 3).simple 0 * (permCoxeterSystem 3).simple 1 *
      (permCoxeterSystem 3).simple 0 = Fin.revPerm := by
    simp only [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap_castSucc_succ]
    decide
  rw [← hw]
  apply CoxeterSystem.rtPolynomial_one_simple_mul_simple_mul_simple
  rw [hw, permCoxeterSystem_length_revPerm]
  decide

open LaurentPolynomial in
/-- In the symmetric group on three letters, the R-polynomial from the identity
to the reverse permutation is `q³ - 2q² + 2q - 1`. -/
theorem rPolynomial_one_revPerm_three :
    (permCoxeterSystem 3).rPolynomial 1 Fin.revPerm = X ^ 3 - 2 * X ^ 2 + 2 * X - 1 := by
  rw [CoxeterSystem.rPolynomial_eq_iff_toLaurent_expand, rtPolynomial_one_revPerm_three,
    permCoxeterSystem_length_revPerm, CoxeterSystem.length_one]
  norm_num [expand_X, toLaurent_X_pow, toLaurent_X, eval₂_X_pow, map_ofNat]
  ring_nf
  norm_num only [T_pow, ← T_add, Int.reduceAdd, Int.reduceMul, Int.reduceNeg, T_zero]
  ring

local notation "π₃" => CoxeterSystem.wordProd (permCoxeterSystem 3)
local notation "π₄" => CoxeterSystem.wordProd (permCoxeterSystem 4)

private theorem bruhatLE_wordProd_iff_mem {n : ℕ} {w : Equiv.Perm (Fin n)}
    {ω : List (Fin (n - 1))} (hω : (permCoxeterSystem n).IsReduced ω) :
    (permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).wordProd ω) ↔
      w ∈ ω.sublists.map (permCoxeterSystem n).wordProd := by
  rw [(permCoxeterSystem n).bruhatLE_iff_exists_sublist_wordProd_eq hω]
  simp only [List.mem_map, List.mem_sublists]

open BraidGroup

private theorem permWord_eq_swapWord (m : ℕ) :
    (permCoxeterSystem (m + 1)).wordProd =
      fun ω => (ω.map fun i : Fin m => Equiv.swap i.castSucc i.succ).prod := by
  funext ω
  rw [permCoxeterSystem_wordProd,
    show transposition (n := m + 1) = _ from funext transposition_eq_swap_castSucc_succ]
  rfl

private theorem permRightDescent_iff {m : ℕ} {z : Equiv.Perm (Fin (m + 1))} {i : Fin m} :
    (permCoxeterSystem (m + 1)).IsRightDescent z i ↔ z i.succ < z i.castSucc := by
  have h₁ : strand (n := m + 1) i = i.castSucc := Fin.ext (by simp)
  have h₂ : strandSucc (n := m + 1) i = i.succ := Fin.ext (by simp)
  rw [isRightDescent_permCoxeterSystem_iff, h₁, h₂]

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
  rw [bruhatLE_wordProd_iff_mem hω, permRightDescent_iff, permWord_eq_swapWord]
  simp only [descendingSubwords, List.mem_filter, decide_eq_true_eq]
  rfl

-- Normalize closed permutation computations to products of adjacent swaps and inversion counts.
local macro "decide_perm_word" : tactic =>
  `(tactic| (simp (config := { zetaDelta := true, failIfUnchanged := false }) only
    [CoxeterSystem.IsReduced, permCoxeterSystem_simple, transposition_eq_swap_castSucc_succ,
      permWord_eq_swapWord, permCoxeterSystem_length_eq_card_inversion, permRightDescent_iff,
      descendingSubwords] <;> decide))

private theorem pPolynomial_one_revPerm_three :
    (permCoxeterSystem 3).pPolynomial 1 Fin.revPerm = 1 := by
  let cs := permCoxeterSystem 3
  have hv : cs.IsRightDescent Fin.revPerm 0 := by decide_perm_word
  have hw : Fin.revPerm * cs.simple 0 = π₃ [0, 1] := by decide_perm_word
  have hred : cs.IsReduced [0, 1] := by decide_perm_word
  have hsub : descendingSubwords [0, 1] 0 = [π₃ [0]] := by decide_perm_word
  have hs : cs.simple 0 = π₃ [0] := (cs.wordProd_singleton 0).symm
  have hsw : cs.BruhatLE (π₃ [0]) (π₃ [0, 1]) := by
    rw [bruhatLE_wordProd_iff_mem hred]
    decide_perm_word
  classical
  have hfilter : ((cs.interval_finite 1 (π₃ [0, 1])).toFinset.filter
      (fun z => cs.IsRightDescent z 0)) = {π₃ [0]} := by
    ext z
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      cs.one_bruhatLE, true_and, Finset.mem_singleton]
    rw [← mem_descendingSubwords_iff hred, hsub, List.mem_singleton]
  have hP₁ := hsw.pPolynomial_eq_one_of_length_sub_le_two (by decide_perm_word)
  have hP₂ := (cs.one_bruhatLE (π₃ [0, 1])).pPolynomial_eq_one_of_length_sub_le_two
    (by decide_perm_word)
  have hP₃ := (cs.one_bruhatLE (π₃ [0])).pPolynomial_eq_one_of_length_sub_le_two
    (by decide_perm_word)
  have hμ := CoxeterSystem.kazhdanLusztigMu_eq_one hsw (by decide_perm_word)
  have hexp : (cs.length Fin.revPerm - cs.length (π₃ [0])) / 2 = 1 := by decide_perm_word
  rw [cs.pPolynomial_eq_of_isRightDescent hv, hw, ite_eq_right (cs.not_isRightDescent_one 0),
    one_mul, hfilter, Finset.sum_singleton, hs, hP₁, hP₂, hP₃, hμ, hexp]
  simp

/-- All Kazhdan–Lusztig polynomials on comparable pairs in the symmetric group on three
letters are one. -/
theorem pPolynomial_eq_one_of_bruhatLE_three {u v : Equiv.Perm (Fin 3)}
    (h : (permCoxeterSystem 3).BruhatLE u v) : (permCoxeterSystem 3).pPolynomial u v = 1 := by
  let cs := permCoxeterSystem 3
  by_cases hlen : cs.length v - cs.length u ≤ 2
  · exact h.pPolynomial_eq_one_of_length_sub_le_two hlen
  have hlong := isLongest_permCoxeterSystem_revPerm 3
  have hv : cs.length v ≤ cs.length Fin.revPerm := hlong.length_le v
  have hrev : cs.length Fin.revPerm = 3 := by
    rw [permCoxeterSystem_length_revPerm]
    decide
  rw [hrev] at hv
  have hu : u = 1 := cs.length_eq_zero_iff.mp (by omega)
  have heq : v = Fin.revPerm := by
    by_contra hne
    have hlt : cs.length v < cs.length Fin.revPerm := (hlong.bruhatLE v).length_lt_of_ne hne
    omega
  rw [hu, heq, pPolynomial_one_revPerm_three]

/-- All inverse Kazhdan–Lusztig polynomials on comparable pairs in the symmetric group on
three letters are one. -/
theorem qPolynomial_eq_one_of_bruhatLE_three {u v : Equiv.Perm (Fin 3)}
    (h : (permCoxeterSystem 3).BruhatLE u v) : (permCoxeterSystem 3).qPolynomial u v = 1 := by
  classical
  let cs := permCoxeterSystem 3
  let Q : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → ℤ[X] :=
    fun a b => if cs.BruhatLE a b then 1 else 0
  have hQ : Q = cs.qPolynomial := by
    apply cs.eq_qPolynomial_of_right_inverse (fun a b hab => ite_eq_right hab)
    intro a b hab
    by_cases heq : a = b
    · subst b
      have hs : (cs.interval_finite a a).toFinset = {a} := by
        let _ := cs.bruhatPartialOrder
        let _ := cs.bruhatLocallyFiniteOrder
        rw [← cs.bruhatLocallyFiniteOrder_Icc, Finset.Icc_self]
      rw [hs, Finset.sum_singleton]
      simp [hab]
    · rw [ite_eq_right heq]
      calc
        _ = ∑ x ∈ (cs.interval_finite a b).toFinset,
            (-1 : ℤ[X]) ^ (cs.length x - cs.length a) := by
          apply Finset.sum_congr rfl
          intro x hx
          obtain ⟨hax, hxb⟩ := (Set.Finite.mem_toFinset _).mp hx
          rw [show cs.pPolynomial a x = 1 from pPolynomial_eq_one_of_bruhatLE_three hax]
          simp [hxb]
        _ = 0 := by
          simpa only [map_sum, map_pow, map_neg, map_one, map_zero] using
            congrArg (C : ℤ →+* ℤ[X]) (cs.sum_neg_one_pow_length_sub_eq_zero heq)
  rw [← hQ]
  exact ite_eq_left h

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
    rw [bruhatLE_wordProd_iff_mem (ω := [2, 1]) (by decide_perm_word)]
    decide_perm_word
  have hle : (cs₄).BruhatLE (π₄ [0]) (π₄ [2, 1, 0]) := by
    rw [bruhatLE_wordProd_iff_mem hred]
    decide_perm_word
  have hzero : (cs₄).pPolynomial (π₄ [0, 1]) (π₄ [2, 1, 0]) = 0 := by
    rw [CoxeterSystem.pPolynomial_eq_zero_iff, bruhatLE_wordProd_iff_mem hred]
    decide_perm_word
  have hsum := descentSum_eq_zero hred (π₄ [0]) (π₄ [2, 1, 0, 1]) 1 (by
    rw [hs]
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · right
      rw [← Nat.not_odd_iff_even, Nat.not_odd_iff]
      decide_perm_word
    · exact Or.inl hnot)
  rw [(cs₄).pPolynomial_eq_of_isRightDescent hv, hw, hu', ite_eq_right hu, hsum, hzero,
    hle.pPolynomial_eq_one_of_length_sub_le_two (by decide_perm_word)]
  simp

/-- The Kazhdan–Lusztig polynomial from `2134` to `4231` in one-line notation is `1 + q`. -/
theorem pPolynomial_2134_4231 :
    (cs₄).pPolynomial (π₄ [0]) (π₄ [2, 1, 0, 1, 2]) = 1 + X := by
  classical
  have hred : (cs₄).IsReduced [2, 1, 0, 1] := by decide_perm_word
  have hv : (cs₄).IsRightDescent (π₄ [2, 1, 0, 1, 2]) 2 := by decide_perm_word
  have hu : ¬(cs₄).IsRightDescent (π₄ [0]) 2 := by decide_perm_word
  have hw : π₄ [2, 1, 0, 1, 2] * (cs₄).simple 2 = π₄ [2, 1, 0, 1] := by decide_perm_word
  have hu' : π₄ [0] * (cs₄).simple 2 = π₄ [0, 2] := by decide_perm_word
  have hs : descendingSubwords [2, 1, 0, 1] 2 = [π₄ [2], π₄ [2, 0], π₄ [2]] := by
    decide_perm_word
  have hnot : ¬(cs₄).BruhatLE (π₄ [0]) (π₄ [2]) := by
    rw [bruhatLE_wordProd_iff_mem (ω := [2]) (by decide_perm_word)]
    decide_perm_word
  have hle : (cs₄).BruhatLE (π₄ [0, 2]) (π₄ [2, 1, 0, 1]) := by
    rw [bruhatLE_wordProd_iff_mem hred]
    decide_perm_word
  have hsum := descentSum_eq_zero hred (π₄ [0]) (π₄ [2, 1, 0, 1, 2]) 2 (by
    rw [hs]
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl hnot
    · right
      rw [← Nat.not_odd_iff_even, Nat.not_odd_iff]
      decide_perm_word
    · exact Or.inl hnot)
  rw [(cs₄).pPolynomial_eq_of_isRightDescent hv, hw, hu', ite_eq_right hu, hsum,
    pPolynomial_2134_4213, hle.pPolynomial_eq_one_of_length_sub_le_two (by decide_perm_word)]
  simp [add_comm]

/-- The Kazhdan–Lusztig polynomial from `1324` to `3412` in one-line notation is `1 + q`. -/
theorem pPolynomial_1324_3412 : (cs₄).pPolynomial (π₄ [1]) (π₄ [1, 2, 0, 1]) = 1 + X := by
  classical
  have hred : (cs₄).IsReduced [1, 2, 0] := by decide_perm_word
  have hv : (cs₄).IsRightDescent (π₄ [1, 2, 0, 1]) 1 := by decide_perm_word
  have hu : (cs₄).IsRightDescent (π₄ [1]) 1 := by decide_perm_word
  have hw : π₄ [1, 2, 0, 1] * (cs₄).simple 1 = π₄ [1, 2, 0] := by decide_perm_word
  have hu' : π₄ [1] * (cs₄).simple 1 = 1 := by decide_perm_word
  have hs : descendingSubwords [1, 2, 0] 1 = [π₄ [1]] := by decide_perm_word
  have hle : (cs₄).BruhatLE (π₄ [1]) (π₄ [1, 2, 0]) := by
    rw [bruhatLE_wordProd_iff_mem hred]
    decide_perm_word
  have hsum := descentSum_eq_zero hred (π₄ [1]) (π₄ [1, 2, 0, 1]) 1 (by
    rw [hs]
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    right
    rw [← Nat.not_odd_iff_even, Nat.not_odd_iff]
    decide_perm_word)
  -- Use the recurrence once more for the length-three Coxeter element 3142.
  rw [(cs₄).pPolynomial_eq_of_isRightDescent hv, hw, hu', ite_eq_left hu, hsum,
    hle.pPolynomial_eq_one_of_length_sub_le_two (by decide_perm_word)]
  have hv' : (cs₄).IsRightDescent (π₄ [1, 2, 0]) 0 := by decide_perm_word
  have hw' : π₄ [1, 2, 0] * (cs₄).simple 0 = π₄ [1, 2] := by decide_perm_word
  have hred' : (cs₄).IsReduced [1, 2] := by decide_perm_word
  have hzero : (cs₄).pPolynomial ((cs₄).simple 0) (π₄ [1, 2]) = 0 := by
    rw [CoxeterSystem.pPolynomial_eq_zero_iff, bruhatLE_wordProd_iff_mem hred']
    decide_perm_word
  have hs' : descendingSubwords (m := 3) [1, 2] 0 = [] := by decide_perm_word
  have hsum' := descentSum_eq_zero hred' 1 (π₄ [1, 2, 0]) 0 (by simp [hs'])
  have hsmall := ((cs₄).one_bruhatLE (π₄ [1, 2])).pPolynomial_eq_one_of_length_sub_le_two
    (by decide_perm_word)
  rw [(cs₄).pPolynomial_eq_of_isRightDescent hv', hw',
    ite_eq_right ((cs₄).not_isRightDescent_one 0), one_mul, hzero, hsum', hsmall]
  simp

end TauCeti
