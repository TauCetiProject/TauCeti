/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Symmetry
public import TauCeti.Combinatorics.Young.TwoLineArray

/-!
# Involutions, symmetric matrices and columns of odd length

Transposing a matrix of natural numbers exchanges its two tableaux under the
Robinson--Schensted--Knuth correspondence, so a symmetric matrix corresponds to a single tableau
(`TauCeti.robinsonSchenstedKnuthSymmetricEquiv`). This file describes the row sums and the trace of
the matrix in terms of that tableau, and gives the case of permutation matrices, which are symmetric
for the permutations `σ` with `σ * σ = 1`.

## Main definitions

* `TauCeti.rskInvolutionEquiv`: the bijection from the involutions of `n` letters, the identity
  included, onto the standard Young tableaux with `n` cells.

## Main statements

* `Multiset.bijOn_robinsonSchenstedKnuth_symmetric`: symmetric matrices with given row sums,
  written as two-line arrays, correspond to the tableaux of that content.
* `Matrix.IsSymm.trace_eq_card_odd_colLen`: the trace of a symmetric matrix is the number of columns
  of odd length of its tableau; `TauCeti.countP_fst_eq_snd_eq_card_odd_colLen` is the form for
  two-line arrays.
* `Equiv.Perm.rsk_snd_fst_eq_snd_snd_iff`: `σ * σ = 1` exactly when the insertion and recording
  tableaux of `σ` are equal.
* `Equiv.Perm.card_fixedPoints_eq_card_odd_colLen`: the fixed points of an involution are as many
  as the columns of odd length of its tableau.
* `TauCeti.sum_standardCount_eq_card_involutions`: the numbers of standard Young tableaux of the
  shapes with `n` cells add up to the number of involutions of `n` letters.

## Implementation notes

The number of columns of odd length is the alternating sum of the row lengths
(`YoungDiagram.card_filter_odd_colLen_eq_sum`). So it grows by one with a cell added to the first
row and does not change when a cell is added to each of two consecutive rows. These are the two
ways in which the tableau of a symmetric two-line array changes when its last pair is added,
together with the transpose of that pair if the pair is off the diagonal.

## References

* D. E. Knuth, *Permutations, matrices, and generalized Young tableaux*, Pacific J. Math. 34
  (1970), 709--727.
* M.-P. Schützenberger, *Quelques remarques sur une construction de Schensted*, Math. Scand. 12
  (1963), 117--128; p. 127 for the fixed points of an involution.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press (1999),
  Section 7.13, Corollaries 7.13.6, 7.13.7 and 7.13.9, and Exercise 7.28(a) for the columns of odd
  length.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. `TauCeti.rskInvolutionEquiv` and
  `TauCeti.sum_standardCount_eq_card_involutions` follow
  `EnumerativeCombinatorics.involutionOfSYT`, its theorem `involutionOfSYT_bijective` and
  `EnumerativeCombinatorics.sum_numSYT_eq_card_involutions`, and
  `Multiset.bijOn_robinsonSchenstedKnuth_symmetric` states
  `EnumerativeCombinatorics.rsk_symmetric_rowSums_bijective` for two-line arrays; all are in
  `EnumerativeCombinatorics/YoungTableau/RSK/Symmetry.lean`.
-/

public section

open scoped Finset

namespace TauCeti

open List

/-! ### Symmetric matrices with given row sums -/

/-- **Symmetric matrices with row sums `a` correspond to tableaux of content `a`**, of any shape:
the insertion tableau is a bijection from the symmetric two-line arrays whose multiset of top
letters is `a` onto the tableaux whose multiset of entries is `a`. -/
theorem _root_.Multiset.bijOn_robinsonSchenstedKnuth_symmetric {α : Type*} [LinearOrder α]
    (a : Multiset α) :
    Set.BijOn (fun ws : List (α × α) => (robinsonSchenstedKnuth ws).1)
      {ws | (ws.map toLex).SortedLE ∧ ws.Perm (ws.map Prod.swap) ∧
        (ws.map Prod.fst : Multiset α) = a}
      {rows | rows.IsTableauRows ∧ (rows.flatten : Multiset α) = a} := by
  -- The insertion tableau contains the bottom letters, which by symmetry are the top letters.
  have hcontent {ws : List (α × α)} (hsymm : ws.Perm (ws.map Prod.swap)) :
      ((robinsonSchenstedKnuth ws).1.flatten : Multiset α) = ws.map Prod.fst :=
    Multiset.coe_eq_coe.mpr <| (flatten_robinsonSchenstedKnuth_fst_perm ws).trans <| by
      simpa [Function.comp_def] using hsymm.map Prod.snd
  refine ⟨fun ws ⟨_, hsymm, ha⟩ => ⟨isTableauRows_robinsonSchenstedKnuth_fst ws,
    (hcontent hsymm).trans ha⟩, fun ws ⟨hws, hsymm, _⟩ vs ⟨hvs, hvsymm, _⟩ h => ?_,
    fun rows ⟨hrows, ha⟩ => ?_⟩
  · exact congrArg Subtype.val <| robinsonSchenstedKnuthSymmetricEquiv.injective
      (a₁ := ⟨ws, hws, hsymm⟩) (a₂ := ⟨vs, hvs, hvsymm⟩) (Subtype.ext <| by simpa using h)
  · obtain ⟨⟨ws, hws, hsymm⟩, h⟩ := robinsonSchenstedKnuthSymmetricEquiv.surjective ⟨rows, hrows⟩
    have hP : (robinsonSchenstedKnuth ws).1 = rows := by simpa using congrArg Subtype.val h
    exact ⟨ws, ⟨hws, hsymm, by rw [← hcontent hsymm, hP, ha]⟩, hP⟩

/-! ### The trace of a symmetric matrix -/

section Trace

variable {α : Type*} [LinearOrder α]

/-- **Removing a pair and its transpose from a symmetric two-line array.** If the last pair `(a, b)`
of a symmetric two-line array has `b < a`, then removing `(a, b)` and one copy of `(b, a)` leaves a
symmetric two-line array `vs`, and the insertion tableau of the whole array has one cell more than
that of `vs` in each of two consecutive rows `r` and `r + 1`. -/
private theorem exists_length_getD_eq_of_perm_swap {ws : List (α × α)} {a b : α} (hba : b < a)
    (hws : ((ws ++ [(a, b)]).map toLex).SortedLE)
    (hsymm : (ws ++ [(a, b)]).Perm ((ws ++ [(a, b)]).map Prod.swap)) :
    ∃ vs : List (α × α), (vs.map toLex).SortedLE ∧ vs.Perm (vs.map Prod.swap) ∧
      (ws ++ [(a, b)]).Perm ((a, b) :: (b, a) :: vs) ∧
      ∃ r, r + 1 < (robinsonSchenstedKnuth (ws ++ [(a, b)])).1.length ∧
        (robinsonSchenstedKnuth vs).1.length ≤
          (robinsonSchenstedKnuth (ws ++ [(a, b)])).1.length ∧
        ∀ i, ((robinsonSchenstedKnuth (ws ++ [(a, b)])).1.getD i []).length =
          ((robinsonSchenstedKnuth vs).1.getD i []).length + (if i = r then 1 else 0) +
            if i = r + 1 then 1 else 0 := by
  have hmem : (b, a) ∈ ws := by
    have h : (b, a) ∈ ws ++ [(a, b)] := hsymm.symm.subset (mem_map.mpr ⟨(a, b), by simp, rfl⟩)
    simpa [hba.ne] using h
  set vs := ws.erase (b, a)
  have hwsvs : ws.Perm ((b, a) :: vs) := perm_cons_erase hmem
  have hperm : (ws ++ [(a, b)]).Perm ((a, b) :: (b, a) :: vs) :=
    (perm_append_singleton _ _).trans (hwsvs.cons _)
  have hvsymm : vs.Perm (vs.map Prod.swap) := by
    have h := hperm.symm.trans (hsymm.trans (hperm.map Prod.swap))
    simpa using h.trans (Perm.swap _ _ _)
  have hvsa : ((vs ++ [(a, b)]).map toLex).SortedLE :=
    hws.sublist ((erase_sublist.append_right _).map _)
  have hvs := hvsa.of_map_append_left
  have hws' := hws.of_map_append_left
  refine ⟨vs, hvs, hvsymm, hperm, ?_⟩
  -- The transpose of `ws` is `vs` followed by `(a, b)`, whose recording tableau is that of `vs`
  -- with `a` appended to the row `r` in which `b` ends.
  have hPQ := (robinsonSchenstedKnuth_fst_eq_snd_iff hvs).mpr hvsymm
  set T := (robinsonSchenstedKnuth vs).1
  set r := rowInsertIndex b T
  have hle : r ≤ T.length := rowInsertIndex_le_length b T
  have hins : (robinsonSchenstedKnuth ws).1 = appendToRow a r T := by
    have h : ws.Perm ((vs ++ [(a, b)]).map Prod.swap) := by
      rw [map_append]
      exact hwsvs.trans ((hvsymm.cons _).trans (perm_append_singleton _ _).symm)
    rw [robinsonSchenstedKnuth_eq_swap_of_perm hvsa hws' h, Prod.fst_swap,
      robinsonSchenstedKnuth_append_singleton, ← hPQ]
  have hTle {i : ℕ} : ∀ z ∈ T.getD i [], z ≤ a := fun z hz =>
    le_of_mem_flatten_robinsonSchenstedKnuth_snd hvsa (hPQ ▸ mem_flatten_of_mem_getD hz)
  have hTlt : ∀ i < r, ∀ z ∈ T.getD i [], z < a := fun i hi z hz =>
    (hTle z hz).lt_of_ne fun hza =>
      notMem_getD_robinsonSchenstedKnuth_snd_of_lt hvsa hi (hPQ ▸ hza ▸ hz)
  have hidx : rowInsertIndex b (appendToRow a r T) = r + 1 := by
    rw [rowInsertIndex_appendToRow hba hTlt hTle hle, ite_eq_left rfl]
  have hlen : (robinsonSchenstedKnuth (ws ++ [(a, b)])).1.length =
      max (appendToRow a r T).length (r + 2) := by
    rw [robinsonSchenstedKnuth_append_singleton, hins, length_rowInsert, hidx]
  refine ⟨r, by omega, by rw [hlen, length_appendToRow a hle]; omega, fun i => ?_⟩
  rw [robinsonSchenstedKnuth_append_singleton, hins, length_getD_rowInsert, hidx,
    getD_appendToRow a hle]
  split_ifs <;> simp_all

/-- The alternating sum of the row lengths of the insertion tableau of a symmetric two-line array
is its number of diagonal pairs. -/
private theorem sum_neg_one_pow_mul_length_getD_robinsonSchenstedKnuth_fst {ws : List (α × α)}
    (hws : (ws.map toLex).SortedLE) (hsymm : ws.Perm (ws.map Prod.swap)) {N : ℕ}
    (hN : (robinsonSchenstedKnuth ws).1.length ≤ N) :
    ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i * (((robinsonSchenstedKnuth ws).1.getD i []).length : ℤ) =
      ws.countP fun w => w.1 = w.2 := by
  induction hn : ws.length using Nat.strong_induction_on generalizing ws with | _ n ih
  obtain rfl | ⟨ws, ⟨a, b⟩, rfl⟩ := ws.eq_nil_or_concat'
  · simp
  -- The transpose `(b, a)` of the last pair is at most the last pair, so `b ≤ a`.
  have hle : b ≤ a := by
    have hmem : (b, a) ∈ ws ++ [(a, b)] := hsymm.symm.subset (mem_map.mpr ⟨(a, b), by simp, rfl⟩)
    rcases mem_append.mp hmem with h | h
    · exact le_of_mem_flatten_robinsonSchenstedKnuth_snd hws <|
        (flatten_robinsonSchenstedKnuth_snd_perm ws).symm.subset (mem_map_of_mem (f := Prod.fst) h)
    · exact (Prod.ext_iff.mp (mem_singleton.mp h)).1.le
  obtain rfl | hba := hle.eq_or_lt
  · -- The last pair is diagonal and adds a cell to the first row.
    have hsymm' : ws.Perm (ws.map Prod.swap) :=
      (perm_append_right_iff [(b, b)]).mp (by simpa using hsymm)
    have hws' := hws.of_map_append_left
    have hidx : rowInsertIndex b (robinsonSchenstedKnuth ws).1 = 0 :=
      rowInsertIndex_of_forall_le fun z hz =>
        le_of_mem_flatten_robinsonSchenstedKnuth_snd hws <|
          (robinsonSchenstedKnuth_fst_eq_snd_iff hws').mpr hsymm' ▸
            mem_flatten_of_mem_getD (headD_eq_getD ▸ hz)
    rw [robinsonSchenstedKnuth_append_singleton, length_rowInsert, hidx] at hN
    simp only [robinsonSchenstedKnuth_append_singleton, length_getD_rowInsert, hidx, Nat.cast_add,
      mul_add, Finset.sum_add_distrib, ih ws.length (by simp [← hn]) hws' hsymm' (by omega) rfl]
    simp [show N ≠ 0 by omega]
  · obtain ⟨vs, hvs, hvsymm, hperm, r, hr, hle, hlen⟩ :=
      exists_length_getD_eq_of_perm_swap hba hws hsymm
    have hcount : (ws ++ [(a, b)]).countP (fun w => w.1 = w.2) = vs.countP fun w => w.1 = w.2 := by
      rw [hperm.countP_eq]
      simp [hba.ne, hba.ne']
    rw [hcount, ← ih vs.length (by rw [← hn, hperm.length_eq]; simp) hvs hvsymm (hle.trans hN) rfl]
    have hrN : r + 1 < N := hr.trans_le hN
    simp only [hlen]
    simp [mul_add, Finset.sum_add_distrib, hrN, r.lt_succ_self.trans hrN, pow_succ]

/-- **A symmetric two-line array has as many pairs of equal letters as its insertion tableau has
columns of odd length.** `Matrix.IsSymm.trace_eq_card_odd_colLen` is the form for matrices. -/
theorem countP_fst_eq_snd_eq_card_odd_colLen {ws : List (α × α)}
    (hws : (ws.map toLex).SortedLE) (hsymm : ws.Perm (ws.map Prod.swap)) :
    ws.countP (fun w => w.1 = w.2) =
      #{j ∈ Finset.range (((robinsonSchenstedKnuth ws).1.tableauShape
          (isTableauRows_robinsonSchenstedKnuth_fst ws)).rowLen 0) |
        Odd (((robinsonSchenstedKnuth ws).1.tableauShape
          (isTableauRows_robinsonSchenstedKnuth_fst ws)).colLen j)} := by
  rw [← Nat.cast_inj (R := ℤ), YoungDiagram.card_filter_odd_colLen_eq_sum _ le_rfl le_rfl,
    ← sum_neg_one_pow_mul_length_getD_robinsonSchenstedKnuth_fst hws hsymm le_rfl]
  simp only [colLen_zero_tableauShape, rowLen_tableauShape]

/-- **The trace of a symmetric matrix of natural numbers is the number of columns of odd length of
its tableau**, the insertion tableau of its two-line array. -/
theorem _root_.Matrix.IsSymm.trace_eq_card_odd_colLen [Fintype α] {A : Matrix α α ℕ}
    (hA : A.IsSymm) :
    letI μ := (robinsonSchenstedKnuth (twoLineArrayEquivMatrix.symm A).val).1.tableauShape
      (isTableauRows_robinsonSchenstedKnuth_fst _)
    A.trace = #{j ∈ Finset.range (μ.rowLen 0) | Odd (μ.colLen j)} := by
  rw [← countP_fst_eq_snd_eq_card_odd_colLen (twoLineArrayEquivMatrix.symm A).property
      ((perm_map_swap_iff_isSymm_twoLineArrayEquivMatrix _).mpr (by simpa using hA)),
    countP_fst_eq_snd_eq_trace_twoLineArrayEquivMatrix, Equiv.apply_symm_apply]

end Trace

end TauCeti

/-! ### Involutions -/

namespace Equiv.Perm

open List TauCeti

variable {n : ℕ} {σ : Equiv.Perm (Fin n)}

/-- **A permutation is an involution exactly when its insertion and recording tableaux are equal.**
Here `σ * σ = 1` allows the identity. -/
theorem rsk_snd_fst_eq_snd_snd_iff : (rsk n σ).2.1 = (rsk n σ).2.2 ↔ σ * σ = 1 := by
  rw [mul_eq_one_iff_inv_eq, ← (rsk n).injective.eq_iff, rsk_inv]
  generalize rsk n σ = x
  obtain ⟨μ, P, Q⟩ := x
  simp [eq_comm]

/-- **The fixed points of an involution are as many as the columns of odd length of its
tableau.** -/
theorem card_fixedPoints_eq_card_odd_colLen (hσ : σ * σ = 1) :
    #{i | σ i = i} =
      #{j ∈ Finset.range ((YoungDiagram.ofPartition (rsk n σ).1).rowLen 0) |
        Odd ((YoungDiagram.ofPartition (rsk n σ).1).colLen j)} := by
  -- Apply the statement for matrices to the two-line array `(k, σ k)` of the permutation matrix.
  have hsymm : (ofFn fun k => (k, σ k)).Perm ((ofFn fun k => (k, σ k)).map Prod.swap) := by
    have h := Equiv.Perm.ofFn_comp_perm σ fun k => (k, σ k)
    simpa [map_ofFn, Function.comp_def, ← mul_apply, hσ] using h.symm
  have h := countP_fst_eq_snd_eq_card_odd_colLen (sortedLE_map_toLex_ofFn_prodMk σ) hsymm
  simp only [robinsonSchenstedKnuth_fst, map_ofFn, Function.comp_def] at h
  rw [ofPartition_rsk_apply, wordShape_def, ← h, countP_ofFn]
  simp [eq_comm]

end Equiv.Perm

namespace TauCeti

/-- **Involutions correspond to standard tableaux**: the Robinson--Schensted correspondence
restricts to a bijection from the permutations `σ` of `Fin n` with `σ * σ = 1` onto the standard
Young tableaux with `n` cells, sending `σ` to its insertion tableau, which is also its recording
tableau. -/
noncomputable def rskInvolutionEquiv (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // σ * σ = 1} ≃
      Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ) where
  toFun σ := ⟨(rsk n σ).1, (rsk n σ).2.1⟩
  invFun T := ⟨(rsk n).symm ⟨T.1, T.2, T.2⟩,
    Equiv.Perm.rsk_snd_fst_eq_snd_snd_iff.mp (by rw [Equiv.apply_symm_apply])⟩
  left_inv σ := Subtype.ext <| (rsk n).symm_apply_eq.mpr <|
    Sigma.ext rfl <| heq_of_eq <| Prod.ext rfl <|
      Equiv.Perm.rsk_snd_fst_eq_snd_snd_iff.mpr σ.property
  right_inv T := by
    dsimp only
    rw [Equiv.apply_symm_apply]

/-- `TauCeti.rskInvolutionEquiv` sends an involution to its insertion tableau. This is not a `simp`
lemma, because it would keep `Equiv.symm_apply_apply` from firing. -/
theorem rskInvolutionEquiv_apply {n : ℕ} (σ : {σ : Equiv.Perm (Fin n) // σ * σ = 1}) :
    rskInvolutionEquiv n σ = ⟨(rsk n σ).1, (rsk n σ).2.1⟩ := (rfl)

/-- The involution that `TauCeti.rskInvolutionEquiv` assigns to a standard tableau `T` is the
permutation whose insertion and recording tableaux are both `T`. -/
@[simp]
theorem rskInvolutionEquiv_symm_apply_coe {n : ℕ}
    (T : Σ μ : n.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ((rskInvolutionEquiv n).symm T : Equiv.Perm (Fin n)) = (rsk n).symm ⟨T.1, T.2, T.2⟩ := (rfl)

/-- **The numbers `f^μ` of standard Young tableaux of the shapes `μ` with `n` cells add up to the
number of involutions of `n` letters**, the identity included. -/
theorem sum_standardCount_eq_card_involutions (n : ℕ) :
    ∑ μ : n.Partition, standardCount (YoungDiagram.ofPartition μ) =
      Fintype.card {σ : Equiv.Perm (Fin n) // σ * σ = 1} := by
  simp only [Fintype.card_congr (rskInvolutionEquiv n), Fintype.card_sigma, standardCount_def]

end TauCeti
