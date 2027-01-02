/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Cometric
public import TauCeti.Combinatorics.AssociationScheme.InnerDistribution
import TauCeti.LinearAlgebra.Matrix.Idempotent.Restriction
import TauCeti.RingTheory.Idempotents.Combination

/-!
# The absolute bound for sets with few classes in cometric schemes

Let a symmetric association scheme on `X` be cometric for the order of its primitive idempotents
`E_0, …, E_d`, with multiplicities `m_j = tr E_j`. The *degree* of a subset `Y` of `X` is the number
of nonzero classes that contain a pair of points of `Y`. Delsarte's absolute bound says that a set
of degree at most `s` has at most `m_0 + m_1 + ⋯ + m_s` points.

Write `V_t` for the column space of the sum of the `E_j` with `j ≤ t`, and `θ_i = Q_i1` for the
entries of column `1` of the second eigenmatrix. Let `S` be the set of nonzero classes met by pairs
of `Y`. For `y ∈ Y` the function `x ↦ ∏_(i ∈ S) (θ_(rel x y) - θ_i)` is a product of `|S|` functions
in `V_1`, so it lies in `V_|S|` (`TauCeti.IsCometric.range_mul_range_le`). It vanishes at the points
of `Y` other than `y`, and not at `y`, because the `θ_i` are distinct
(`TauCeti.IsCometric.injective_dualEigenmatrix_apply_one`). So `V_|S|` interpolates every function
on `Y`, and its dimension `m_0 + ⋯ + m_|S|` is at least `|Y|`.

The order of the idempotents matters. The scheme of the complete bipartite graph `K_{3,3}` with
multiplicities `1, 1, 4` in this order is not cometric, and one side of the bipartition is a set of
degree `1` with `3 > 1 + 1` points.

The bound for the Hamming scheme is in
`TauCeti.Combinatorics.AssociationScheme.Hamming.DegreeBound`. It is dual to the Fisher-type bound
of `TauCeti.Combinatorics.AssociationScheme.FisherBound`, which bounds designs from below. The
bound on the multiplicities of a scheme in
`TauCeti.Combinatorics.AssociationScheme.AbsoluteBound`, also called absolute, is a different
statement.

## Main results

* `TauCeti.card_le_sum_trace_of_forall_rel_mem`: in a cometric scheme, if the pairs of distinct
  points of `Y` lie in at most `s` classes, then `|Y| ≤ m_0 + ⋯ + m_s`.
* `TauCeti.card_le_sum_trace_of_degree`: **the absolute bound**, the same statement with the classes
  counted by the support of the inner distribution of `Y`.

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), Chapter 5.
* W. J. Martin and H. Tanaka, *Commutative association schemes*, European J. Combin. 30 (2009),
  1497–1525, Theorem 5.4.
-/

public section

open Finset Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}
  {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}

/-- For `j ≤ t`, the function `x ↦ Q_(rel x y, j)` is a multiple of a column of `E_j`, so it lies in
the column space of the sum of the `E_l` with `l ≤ t`. -/
private theorem dualEigenmatrix_rel_mem_range (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) {t : ℕ} {j : Fin (d + 1)} (hj : (j : ℕ) ≤ t) (y : X) :
    (fun x ↦ dualEigenmatrix rel E (rel x y) j) ∈ LinearMap.range
      (∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ t), E l).mulVecLin := by
  refine ⟨(Fintype.card X : ℝ) • (E j).col y, ?_⟩
  rw [mulVecLin_apply, mulVec_smul, ← col_mul_eq_mulVec_col,
    hE.complete.toOrthogonalIdempotents.sum_mul_of_mem (by simpa using hj)]
  funext x
  rw [Pi.smul_apply, col_apply, hE.apply_eq_dualEigenmatrix, smul_eq_mul,
    mul_inv_cancel_left₀ h.natCast_card_ne_zero]

/-- In a cometric scheme, the function `x ↦ ∏_(i ∈ S) (Q_(rel x y, 1) - Q_i1)` lies in the column
space of the sum of the `E_l` with `l ≤ |S|`. -/
private theorem prod_dualEigenmatrix_rel_sub_mem_range (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (hc : IsCometric rel E) (S : Finset (Fin (d + 1))) (y : X) :
    (fun x ↦ ∏ i ∈ S, (dualEigenmatrix rel E (rel x y) 1 - dualEigenmatrix rel E i 1)) ∈
      LinearMap.range
        (∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ #S), E l).mulVecLin := by
  have hone (t : ℕ) := dualEigenmatrix_rel_mem_range h hE (t := t) (j := 0) (Nat.zero_le _) y
  simp only [dualEigenmatrix_apply_zero_right h hE] at hone
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty] using hone _
  | insert i S hi ih =>
    have hfac : (fun x ↦ dualEigenmatrix rel E (rel x y) 1 - dualEigenmatrix rel E i 1) ∈
        LinearMap.range
          (∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ 1), E l).mulVecLin := by
      convert Submodule.sub_mem _
        (dualEigenmatrix_rel_mem_range h hE (j := 1)
          ((Fin.val_one' (d + 1)).trans_le (Nat.mod_le _ _)) y)
        (Submodule.smul_mem _ (dualEigenmatrix rel E i 1) (hone 1)) using 1
      funext x
      simp
    have hmul := hc.range_mul_range_le h hE 1 #S (Submodule.mul_mem_mul hfac ih)
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.add_comm #S]
    exact hmul

/-- **The absolute bound**, for a given set of classes. In a scheme that is cometric for the order
of its primitive idempotents `E_j`, if the pairs of distinct points of `Y` lie in a set `S` of at
most `s` classes, then `Y` has at most `m_0 + m_1 + ⋯ + m_s` points, where `m_j = tr E_j` and the
sum runs over the `j ≤ min s d`. -/
theorem card_le_sum_trace_of_forall_rel_mem (h : IsAssocScheme rel)
    (hE : IsPrimitiveIdempotents rel E) (hc : IsCometric rel E) {s : ℕ} {Y : Finset X}
    {S : Finset (Fin (d + 1))} (hS : #S ≤ s) (hYS : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → rel x y ∈ S) :
    (#Y : ℝ) ≤ ∑ j ∈ univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) ≤ s), (E j).trace := by
  -- class `0` contains no pair of distinct points, so it can be dropped from `S`
  set T := S.erase 0
  have hTs : #T ≤ s := card_erase_le.trans hS
  have hne (i) (hi : i ∈ T) : dualEigenmatrix rel E 0 1 - dualEigenmatrix rel E i 1 ≠ 0 :=
    sub_ne_zero.2 ((hc.injective_dualEigenmatrix_apply_one h hE).ne (ne_of_mem_erase hi).symm)
  calc (#Y : ℝ)
      ≤ (∑ j ∈ univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) ≤ #T), E j).trace := by
        have hP := hE.complete.toOrthogonalIdempotents.isIdempotentElem_sum
          (s := univ.filter fun j : Fin (d + 1) ↦ (j : ℕ) ≤ #T)
        refine hP.card_le_trace_of_interpolation fun y hy ↦ ⟨_, Submodule.smul_mem _
            (∏ i ∈ T, (dualEigenmatrix rel E 0 1 - dualEigenmatrix rel E i 1))⁻¹
            (prod_dualEigenmatrix_rel_sub_mem_range h hE hc T y), fun x hx ↦ ?_⟩
        rw [Pi.smul_apply, smul_eq_mul]
        split_ifs with hxy
        · rw [(h.rel_eq_zero_iff x y).2 hxy, inv_mul_cancel₀ (prod_ne_zero_iff.2 hne)]
        · have hmem : rel x y ∈ T :=
            mem_erase.2 ⟨fun h0 ↦ hxy ((h.rel_eq_zero_iff x y).1 h0), hYS x hx y hy hxy⟩
          exact mul_eq_zero_of_right _ (prod_eq_zero hmem (sub_self _))
    _ = ∑ j ∈ univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) ≤ #T), (E j).trace := trace_sum _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (monotone_filter_right _ fun _ _ hj ↦ hj.trans hTs)
        fun j _ _ ↦ (hE.posSemidef h j).trace_nonneg

/-- **The absolute bound** (Delsarte). In a scheme that is cometric for the order of its primitive
idempotents `E_j`, a set `Y` of degree at most `s`, that is, whose inner distribution is nonzero on
at most `s` classes other than class `0`, has at most `m_0 + m_1 + ⋯ + m_s` points, where
`m_j = tr E_j` and the sum runs over the `j ≤ min s d`. -/
theorem card_le_sum_trace_of_degree (h : IsAssocScheme rel) (hE : IsPrimitiveIdempotents rel E)
    (hc : IsCometric rel E) {s : ℕ} {Y : Finset X}
    (hs : #{i | i ≠ 0 ∧ innerDistribution rel Y i ≠ 0} ≤ s) :
    (#Y : ℝ) ≤ ∑ j ∈ univ.filter (fun j : Fin (d + 1) ↦ (j : ℕ) ≤ s), (E j).trace := by
  refine card_le_sum_trace_of_forall_rel_mem h hE hc hs fun x hx y hy hxy ↦ ?_
  refine mem_filter.2 ⟨mem_univ _, mt (h.rel_eq_zero_iff x y).1 hxy, fun h0 ↦ ?_⟩
  -- the pair `(x, y)` is counted in its class
  have hcard := card_mul_innerDistribution rel Y (rel x y)
  rw [h0, mul_zero, eq_comm, Nat.cast_eq_zero, card_eq_zero] at hcard
  exact notMem_empty (x, y) (hcard ▸ mem_filter.2 ⟨mem_product.2 ⟨hx, hy⟩, rfl⟩)

end TauCeti
