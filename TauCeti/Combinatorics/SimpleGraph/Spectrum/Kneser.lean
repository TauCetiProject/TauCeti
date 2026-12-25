/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Johnson
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.IndepNum
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado.Basic
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Data.Nat.Choose.Monotone

/-!
# The spectrum of the Kneser graph

For `k ≥ 1`, the adjacency matrix of the Kneser graph `KG(α, k)` is the matrix of class `k` of the
Johnson scheme on the `k`-subsets of `α`. So its eigenvalues are among the Eberlein values
`eberlein n k k j = (-1)^j C(n - k - j, k - j)` with `j ≤ k`, where `n` is the number of elements of
`α`. For `2k ≤ n` the smallest of them is that of index `1`, and it is an eigenvalue, because the
stars attain Hoffman's ratio bound for it.

## Main definitions

* `TauCeti.kneserVertexEquiv`: the vertices of `KG(α, k)` as vertices of the Johnson scheme.

## Main results

* `TauCeti.adjMatrix_kneserGraph_eq_submatrix`: for `k ≥ 1`, the adjacency matrix of `KG(α, k)` is
  the matrix of class `k` of the Johnson scheme.
* `TauCeti.adjMat_johnsonRel_mulVec_eq_smul_of_kneserGraph`: eigenvectors of `KG(α, k)` are
  eigenvectors of that matrix.
* `TauCeti.smallestEigenvalue_kneserGraph`: for `1 ≤ k` and `2k ≤ n`, the smallest eigenvalue of
  `KG(α, k)` is `-C(n - k - 1, k - 1)`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
-/

public section

open Finset Matrix SimpleGraph

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- The identification of the vertices of the Kneser graph `KG(α, k)` with those of the Johnson
scheme; it does not change the underlying finset. Vectors and matrices are carried from one index
type to the other along this bijection. -/
def kneserVertexEquiv (α : Type*) (k : ℕ) :
    {s : Finset α | s.card = k} ≃ Set.powersetCard α k :=
  Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_iff.symm

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem coe_kneserVertexEquiv (A : {s : Finset α | s.card = k}) :
    (kneserVertexEquiv α k A : Finset α) = A := (rfl)

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem coe_kneserVertexEquiv_symm (A : Set.powersetCard α k) :
    ((kneserVertexEquiv α k).symm A : Finset α) = A := (rfl)

omit [Fintype α] in
/-- For `k ≥ 1` the adjacency matrix of the Kneser graph is the matrix of class `k` of the Johnson
scheme. -/
theorem adjMatrix_kneserGraph_eq_submatrix (hk : 0 < k) :
    (kneserGraph α k).adjMatrix ℝ = (adjMat (johnsonRel (α := α) (k := k)) (Fin.last k)).submatrix
      (kneserVertexEquiv α k) (kneserVertexEquiv α k) := by
  ext A B
  rw [adjMatrix_apply, submatrix_apply, adjMat_apply]
  refine if_congr ?_ rfl rfl
  rw [johnsonRel_eq_iff_card_inter, kneserGraph_adj_iff_disjoint hk, Fin.val_last, Nat.sub_self,
    card_eq_zero, disjoint_iff_inter_eq_empty]
  simp

/-- For `k ≥ 1`, an eigenvector of the Kneser graph, carried to the vertices of the Johnson scheme,
is an eigenvector of the matrix of class `k` for the same eigenvalue. -/
theorem adjMat_johnsonRel_mulVec_eq_smul_of_kneserGraph (hk : 0 < k) {μ : ℝ}
    {v : {s : Finset α | s.card = k} → ℝ}
    (hv : (kneserGraph α k).adjMatrix ℝ *ᵥ v = μ • v) :
    adjMat (johnsonRel (α := α) (k := k)) (Fin.last k) *ᵥ (v ∘ (kneserVertexEquiv α k).symm) =
      μ • (v ∘ (kneserVertexEquiv α k).symm) := by
  rw [adjMatrix_kneserGraph_eq_submatrix hk, submatrix_mulVec_equiv] at hv
  funext A
  simpa using congrFun hv ((kneserVertexEquiv α k).symm A)

/-- Every eigenvalue of the Kneser graph is one of the Eberlein values `eberlein n k k m`. -/
private theorem exists_eq_eberlein (hk : 0 < k) {μ : ℝ}
    {v : {s : Finset α | s.card = k} → ℝ} (hv0 : v ≠ 0)
    (hv : (kneserGraph α k).adjMatrix ℝ *ᵥ v = μ • v) :
    ∃ m ≤ k, μ = eberlein (Fintype.card α) k k m := by
  by_contra! h
  obtain ⟨c, hc⟩ := mem_span_range_containsVec_zero_iff.1
    (mem_span_containsVec_of_adjMat_mulVec_eq_smul (Nat.zero_le k)
      (adjMat_johnsonRel_mulVec_eq_smul_of_kneserGraph hk hv) fun m _ hm => h m hm)
  obtain rfl : c • 1 = v := funext fun B => by
    simpa using congrFun hc (kneserVertexEquiv α k B)
  have hreg := isRegularOfDegree_kneserGraph (α := α) hk
  have h1 : (kneserGraph α k).adjMatrix ℝ *ᵥ 1 = ((Fintype.card α - k).choose k : ℝ) • 1 :=
    hreg.adjMatrix_mulVec_one
  rw [mulVec_smul, h1, smul_comm, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at hv
  exact hv.elim (fun h0 => h 0 (Nat.zero_le k) (by simp [← h0])) hv0

/-- For `1 ≤ k` and `2k ≤ |α|`, the smallest eigenvalue of the Kneser graph `KG(α, k)` is
`-C(|α| - k - 1, k - 1)`. -/
theorem smallestEigenvalue_kneserGraph (hk : 0 < k) (hn : 2 * k ≤ Fintype.card α)
    [Nonempty {s : Finset α | s.card = k}] :
    (kneserGraph α k).smallestEigenvalue =
      -((Fintype.card α - k - 1).choose (k - 1) : ℝ) := by
  refine le_antisymm ?_ ?_
  · -- Hoffman's ratio bound holds for the stars, which attain it at the claimed value.
    have hoff := indepNum_mul_le (isRegularOfDegree_kneserGraph (α := α) hk)
    have hcard : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
      Fintype.card_finset_len k
    rw [indepNum_kneserGraph hn, hcard] at hoff
    have hid : ((Fintype.card α - 1).choose (k - 1) : ℝ) * ((Fintype.card α - k).choose k +
        (Fintype.card α - k - 1).choose (k - 1)) =
          (Fintype.card α).choose k * (Fintype.card α - k - 1).choose (k - 1) := by
      exact_mod_cast Nat.choose_mul_choose_add_choose_eq hk hn
    have hlt : ((Fintype.card α - 1).choose (k - 1) : ℝ) < (Fintype.card α).choose k := by
      have h := Nat.choose_lt_choose_add_add (a := Fintype.card α - 1) (b := k - 1) (by omega)
        one_pos
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
      exact Nat.cast_lt.2 h
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 hlt)
    linarith
  · obtain ⟨v, hv1, hv⟩ :=
      (kneserGraph α k).exists_dotProduct_self_eq_one_and_mulVec_eq_adjEigenvalues_smul
        ⟨_, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    rw [smallestEigenvalue_def]
    obtain ⟨m, hm, hμ⟩ := exists_eq_eberlein hk (by rintro rfl; simp at hv1) hv
    rw [hμ]
    by_cases hm1 : m = 1
    · simp [hm1, eberlein_self (n := Fintype.card α) (Nat.succ_le_of_lt hk)]
    · rcases hn.lt_or_eq with hn | hn
      · exact_mod_cast (neg_choose_lt_eberlein hn hm hm1).le
      · -- For `|α| = 2k` the graph is a perfect matching, with eigenvalues `1` and `-1`.
        rw [eberlein_self hm, ← hn, show 2 * k - k - m = k - m by omega,
          show 2 * k - k - 1 = k - 1 by omega, Nat.choose_self, Nat.choose_self]
        rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]

end TauCeti
