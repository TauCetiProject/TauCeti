/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
public import TauCeti.Combinatorics.AssociationScheme.Johnson.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# The eigenmatrix of the Johnson association scheme

For a finite type `α` with `2 * k ≤ Fintype.card α`, the Johnson relations on the `k`-element
subsets of `α` form a symmetric association scheme with `k` classes, and its primitive
idempotents can be indexed as `E_0, …, E_k` so that `P_ji = eberlein (Fintype.card α) k i j`
for all `i, j ≤ k`, the trace of `E_0 + ⋯ + E_j` is `(Fintype.card α).choose j`, and the range
of `E_0 + ⋯ + E_j` is spanned by the vectors `T.containsVec k` over all `j`-element subsets `T`
of `α`.

Let `U_j` be the span of the vectors `T.containsVec k` with `#T = j`. The adjacency matrix `A_i`
preserves the filtration `U_0 ⊆ U_1 ⊆ ⋯ ⊆ U_k` and acts on `U_j / U_(j - 1)` as the scalar
`eberlein n k i j`. A nonzero common eigenvector of all the `A_i` lies in some first layer `U_j`,
so its eigenvalues are the Eberlein values of index `j`. Applied to the column spaces of the
primitive idempotents, this gives every idempotent an index `j`. Two idempotents have different
indices because the first eigenmatrix is invertible, so the indices are a permutation of
`0, …, k`. After reindexing, `E_j` maps every vector into `U_j` and kills `U_m` for `m < j`, which
gives the range and hence the trace of `E_0 + ⋯ + E_j`.

## Main results

* `TauCeti.johnson_eigenmatrix_general`: the eigenmatrix theorem for any finite ground type.
* `TauCeti.johnson_eigenmatrix`: the case of the ground type `Fin n`.

## References

* P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips Res.
  Rep. Suppl. 10 (1973), §4.2.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §12.4.2.
-/

public section

open Finset Matrix

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-! ### Common eigenvectors and the containment filtration -/

/-- The layer `U_j` of the containment filtration: the span of the vectors `T.containsVec k` with
`#T = j`. -/
private abbrev johnsonLayer (α : Type*) [DecidableEq α] (k j : ℕ) :
    Submodule ℝ (Set.powersetCard α k → ℝ) :=
  Submodule.span ℝ (Set.range fun T : Set.powersetCard α j => T.val.containsVec k)

/-- The matrix of class `i` acts on `U_0`, the constant functions, as the Eberlein value of index
`0`, the valency. -/
private theorem adjMat_mulVec_of_mem_johnsonLayer_zero (i : Fin (k + 1))
    {v : Set.powersetCard α k → ℝ} (hv : v ∈ johnsonLayer α k 0) :
    adjMat johnsonRel i *ᵥ v = (eberlein (Fintype.card α) k i 0 : ℝ) • v := by
  have key : johnsonLayer α k 0 ≤ LinearMap.eqLocus (adjMat johnsonRel i).mulVecLin
      ((eberlein (Fintype.card α) k i 0 : ℝ) • LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, rfl⟩
    ext B
    simp [card_eq_zero.1 (Set.powersetCard.card_eq T), mulVec, dotProduct, card_filter_johnsonRel]
  exact key hv

/-- A nonzero common eigenvector `v ∈ U_j` of the matrices `A_i` lies in a layer `U_m`, `m ≤ j`,
for which its eigenvalues are the Eberlein values of index `m`. -/
private theorem exists_le_mem_johnsonLayer {p : Fin (k + 1) → ℝ}
    {v : Set.powersetCard α k → ℝ} (hv0 : v ≠ 0) (hp : ∀ i, adjMat johnsonRel i *ᵥ v = p i • v)
    {j : ℕ} (hv : v ∈ johnsonLayer α k j) :
    ∃ m ≤ j, v ∈ johnsonLayer α k m ∧
      ∀ i : Fin (k + 1), p i = eberlein (Fintype.card α) k i m := by
  induction j with
  | zero =>
    exact ⟨0, le_rfl, hv, fun i => smul_left_injective ℝ hv0
      ((hp i).symm.trans (adjMat_mulVec_of_mem_johnsonLayer_zero i hv))⟩
  | succ j ih =>
    by_cases hvj : v ∈ johnsonLayer α k j
    · obtain ⟨m, hm, h⟩ := ih hvj
      exact ⟨m, hm.trans j.le_succ, h⟩
    · refine ⟨j + 1, le_rfl, hv, fun i => ?_⟩
      have h := adjMat_johnsonRel_mulVec_sub_eberlein_smul_mem_span_containsVec i hv
      rw [hp, ← sub_smul] at h
      by_contra hne
      exact hvj ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 h)

/-- The Eberlein values of all the classes determine the index `m ≤ k` of the layer; class `1`
already does. -/
private theorem eq_of_forall_eberlein_eq (n : ℕ) {l m : ℕ} (hl : l ≤ k) (hm : m ≤ k)
    (h : ∀ i : Fin (k + 1), (eberlein n k i l : ℝ) = eberlein n k i m) : l = m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · exact (eberlein_one_strictAnti n k).injective (Int.cast_injective (h ⟨1, by omega⟩))

/-! ### Primitive idempotents acting by Eberlein values -/

variable {E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ}

/-- If the Johnson relations have a family of `k + 1` primitive idempotents, then they form a
scheme: the adjacency matrices of the `k + 1` classes are linearly independent, so class `k` is
not empty. -/
private theorem isAssocScheme_of_isPrimitiveIdempotents (hE : IsPrimitiveIdempotents johnsonRel E) :
    IsAssocScheme (johnsonRel (α := α) (k := k)) := by
  have hli : LinearIndependent ℝ (adjMat (johnsonRel (α := α) (k := k))) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← bmAlgebra_eq_span,
      ← hE.span_eq_bmAlgebra, finrank_span_eq_card hE.linearIndependent]
  obtain ⟨A, B, hAB⟩ : ∃ A B : Set.powersetCard α k, johnsonRel A B = Fin.last k := by
    by_contra! h
    exact hli.ne_zero (Fin.last k) (ext fun A B => by simp [adjMat_apply, h A B])
  refine isAssocScheme_johnsonRel ?_
  have hinter := (johnsonRel_eq_iff_card_inter A B _).1 hAB
  have hunion := card_union_add_card_inter A.val B.val
  have hle := card_le_univ (A.val ∪ B.val)
  rw [A.property, B.property] at hunion
  rw [Fin.val_last, Nat.sub_self] at hinter
  omega

/-- The matrix `A_i` acts on the vectors `E_l v` as the entry `P_li` of the first eigenmatrix. -/
private theorem adjMat_mulVec_idempotent_mulVec
    (hE : IsPrimitiveIdempotents johnsonRel E) (l i : Fin (k + 1))
    (v : Set.powersetCard α k → ℝ) :
    adjMat johnsonRel i *ᵥ (E l *ᵥ v) = eigenmatrix johnsonRel E l i • (E l *ᵥ v) := by
  have h := isAssocScheme_of_isPrimitiveIdempotents hE
  rw [mulVec_mulVec, adjMat_mul_eq_eigenmatrix_smul h hE, smul_mulVec]

/-- Every row of the first eigenmatrix consists of the Eberlein values of some index `j ≤ k`. -/
private theorem exists_eigenmatrix_eq_eberlein
    (hE : IsPrimitiveIdempotents johnsonRel E) (l : Fin (k + 1)) :
    ∃ j : Fin (k + 1), ∀ i,
      eigenmatrix johnsonRel E l i = eberlein (Fintype.card α) k i j := by
  obtain ⟨v, hv⟩ : ∃ v, E l *ᵥ v ≠ 0 := by
    by_contra! h
    exact hE.ne_zero l (ext_of_mulVec_single fun B => by rw [h, zero_mulVec])
  obtain ⟨m, hm, -, h⟩ := exists_le_mem_johnsonLayer hv
    (fun i => adjMat_mulVec_idempotent_mulVec hE l i v)
    ((span_range_containsVec_self_eq_top (α := α) k).ge Submodule.mem_top)
  exact ⟨⟨m, Nat.lt_succ_of_le hm⟩, h⟩

/-- An idempotent that acts by the Eberlein values of index `j` maps every vector into `U_j`. -/
private theorem idempotent_mulVec_mem_johnsonLayer
    (hE : IsPrimitiveIdempotents johnsonRel E) {l j : Fin (k + 1)}
    (hj : ∀ i, eigenmatrix johnsonRel E l i = eberlein (Fintype.card α) k i j)
    (v : Set.powersetCard α k → ℝ) : E l *ᵥ v ∈ johnsonLayer α k j := by
  by_cases hv : E l *ᵥ v = 0
  · exact hv ▸ zero_mem _
  obtain ⟨m, hm, hmem, h⟩ := exists_le_mem_johnsonLayer hv
    (fun i => adjMat_mulVec_idempotent_mulVec hE l i v)
    ((span_range_containsVec_self_eq_top (α := α) k).ge Submodule.mem_top)
  obtain rfl := eq_of_forall_eberlein_eq (k := k) _ hm j.is_le fun i => (h i).symm.trans (hj i)
  exact hmem

/-- An idempotent that acts by the Eberlein values of index `j` kills `U_m` for `m < j`. -/
private theorem idempotent_mulVec_eq_zero
    (hE : IsPrimitiveIdempotents johnsonRel E) {l j : Fin (k + 1)}
    (hj : ∀ i, eigenmatrix johnsonRel E l i = eberlein (Fintype.card α) k i j)
    {m : ℕ} (hm : m < j) {v : Set.powersetCard α k → ℝ} (hv : v ∈ johnsonLayer α k m) :
    E l *ᵥ v = 0 := by
  -- `E l` is a combination of the `A_i`, so it preserves `U_m`.
  have hmem : E l *ᵥ v ∈ johnsonLayer α k m := by
    obtain ⟨c, hc⟩ := (mem_bmAlgebra_iff_exists_sum _).1 (hE.mem_bmAlgebra l)
    rw [← hc, sum_mulVec]
    refine sum_mem fun i _ => ?_
    rw [smul_mulVec]
    exact Submodule.smul_mem _ _ (adjMat_johnsonRel_mulVec_mem_span_containsVec i hv)
  by_contra hne
  obtain ⟨m', hm', -, h⟩ := exists_le_mem_johnsonLayer hne
    (fun i => adjMat_mulVec_idempotent_mulVec hE l i v) hmem
  have := eq_of_forall_eberlein_eq (k := k) _ (by omega) j.is_le fun i => (h i).symm.trans (hj i)
  omega

/-- Some family of primitive idempotents of the Johnson scheme has the Eberlein values as its first
eigenmatrix. -/
private theorem exists_isPrimitiveIdempotents_eigenmatrix_eq_eberlein
    (hn : 2 * k ≤ Fintype.card α) :
    ∃ E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ,
      IsPrimitiveIdempotents johnsonRel E ∧
        ∀ i j, eigenmatrix johnsonRel E j i = eberlein (Fintype.card α) k i j := by
  have h := isAssocScheme_johnsonRel hn
  obtain ⟨E, hE⟩ := h.exists_isPrimitiveIdempotents
  choose τ hτ using exists_eigenmatrix_eq_eberlein hE
  -- Equal indices give equal rows of the eigenmatrix, which is invertible.
  have hinj : Function.Injective τ := fun l l' hl => by
    have hrow : eigenmatrix johnsonRel E l = eigenmatrix johnsonRel E l' :=
      funext fun i => by rw [hτ, hτ, hl]
    have hP := eigenmatrix_mul_inv_card_smul_dualEigenmatrix h hE
    have h1 := congrFun₂ hP l l
    have h2 := congrFun₂ hP l' l
    rw [Matrix.mul_apply, hrow, ← Matrix.mul_apply, h2, one_apply_eq] at h1
    by_contra hne
    simp [one_apply_ne' hne] at h1
  let σ := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hinj)
  have hσ (j : Fin (k + 1)) : τ (σ.symm j) = j := σ.apply_symm_apply j
  have hσ0 : σ.symm 0 = 0 := by
    refine σ.symm_apply_eq.2 (Fin.ext (eq_of_forall_eberlein_eq (Fintype.card α)
      (Nat.zero_le k) (τ 0).is_le fun i => ?_))
    refine Eq.trans ?_ (hτ 0 i)
    rw [eigenmatrix_apply_zero_left h hE, valency_johnsonRel (by omega), Fin.val_zero,
      eberlein_zero_right, Int.cast_natCast]
  refine ⟨E ∘ σ.symm, ⟨(CompleteOrthogonalIdempotents.equiv σ.symm).2 hE.complete,
    fun j => hE.ne_zero _, fun j => hE.mem_bmAlgebra _, ?_⟩, fun i j => ?_⟩
  · rw [Function.comp_apply, hσ0, hE.apply_zero]
  · rw [eigenmatrix_apply, Function.comp_apply, ← eigenmatrix_apply, hτ, hσ]

/-- If the first eigenmatrix consists of the Eberlein values, then the range of `E_0 + ⋯ + E_j` is
`U_j`. -/
private theorem range_sum_Iic_eq_johnsonLayer
    (hE : IsPrimitiveIdempotents johnsonRel E)
    (hP : ∀ i j, eigenmatrix johnsonRel E j i = eberlein (Fintype.card α) k i j)
    (j : Fin (k + 1)) :
    LinearMap.range (∑ l ∈ Iic j, E l).mulVecLin = johnsonLayer α k j := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [mulVecLin_apply, sum_mulVec]
    refine sum_mem fun l hl => ?_
    exact span_range_containsVec_mono (Fin.le_def.1 (mem_Iic.1 hl)) j.is_le
      (idempotent_mulVec_mem_johnsonLayer hE (hP · l) v)
  · intro v hv
    refine ⟨v, ?_⟩
    rw [mulVecLin_apply, sum_mulVec]
    calc ∑ l ∈ Iic j, E l *ᵥ v = ∑ l, E l *ᵥ v :=
          sum_subset (subset_univ _) fun l _ hl =>
            idempotent_mulVec_eq_zero hE (hP · l) (Fin.lt_def.1 (not_le.1 (mt mem_Iic.2 hl))) hv
      _ = v := by rw [← sum_mulVec, hE.complete.complete, one_mulVec]

/-! ### The eigenmatrix theorem -/

/-- **The eigenmatrix of the Johnson scheme.** For `2k ≤ card α`, the Johnson relations on the
`k`-subsets of a finite type `α` form a symmetric association scheme with `k` classes, and its
primitive idempotents can be indexed as `E_0, …, E_k` so that
`P_ji = eberlein (Fintype.card α) k i j`, the cumulative sums of the idempotents have trace
`(Fintype.card α).choose j`, and the range of `E_0 + ⋯ + E_j` is spanned by the vectors
`T.containsVec k` over all `j`-element subsets `T` of `α`. -/
theorem johnson_eigenmatrix_general (hn : 2 * k ≤ Fintype.card α) :
    IsAssocScheme (johnsonRel (α := α) (k := k)) ∧
      ∃ E : Fin (k + 1) → Matrix (Set.powersetCard α k) (Set.powersetCard α k) ℝ,
        IsPrimitiveIdempotents (johnsonRel (α := α) (k := k)) E ∧
        (∀ i j : Fin (k + 1),
          eigenmatrix (johnsonRel (α := α) (k := k)) E j i =
            (eberlein (Fintype.card α) k i j : ℝ)) ∧
        ∀ j : Fin (k + 1),
          ∑ l ∈ Finset.Iic j, (E l).trace = (Fintype.card α).choose j ∧
            LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E l)) =
              Submodule.span ℝ
                (Set.range fun T : Set.powersetCard α (j : ℕ) => T.val.containsVec k) := by
  obtain ⟨E, hE, hP⟩ := exists_isPrimitiveIdempotents_eigenmatrix_eq_eberlein hn
  refine ⟨isAssocScheme_johnsonRel hn, E, hE, hP, fun j => ?_⟩
  have hrange := range_sum_Iic_eq_johnsonLayer hE hP j
  refine ⟨?_, by rw [toLin'_apply', hrange]⟩
  rw [← trace_sum, Matrix.IsIdempotentElem.trace_eq_rank
    hE.complete.toOrthogonalIdempotents.isIdempotentElem_sum, ← finrank_range_mulVecLin, hrange,
    finrank_span_range_containsVec j.is_le (by omega)]

/-- **The eigenmatrix of the Johnson scheme** on the `k`-subsets of `Fin n`: for `2k ≤ n`, the
Johnson relations form a symmetric association scheme with `k` classes, and its primitive
idempotents can be indexed as `E_0, …, E_k` so that `P_ji = eberlein n k i j`,
`tr (E_0 + ⋯ + E_j) = C(n, j)`, and the range of `E_0 + ⋯ + E_j` is spanned by the indicators
`T.containsVec k` of the `k`-sets containing a `j`-set `T`. -/
theorem johnson_eigenmatrix {n k : ℕ} (hn : 2 * k ≤ n) :
    IsAssocScheme (johnsonRel (α := Fin n) (k := k)) ∧
      ∃ E : Fin (k + 1) → Matrix (Set.powersetCard (Fin n) k) (Set.powersetCard (Fin n) k) ℝ,
        IsPrimitiveIdempotents (johnsonRel (α := Fin n) (k := k)) E ∧
        (∀ i j : Fin (k + 1),
          eigenmatrix (johnsonRel (α := Fin n) (k := k)) E j i = (eberlein n k i j : ℝ)) ∧
        ∀ j : Fin (k + 1),
          ∑ l ∈ Finset.Iic j, (E l).trace = n.choose j ∧
            LinearMap.range (Matrix.toLin' (∑ l ∈ Finset.Iic j, E l)) =
              Submodule.span ℝ
                (Set.range fun T : Set.powersetCard (Fin n) (j : ℕ) => T.val.containsVec k) := by
  simpa only [Fintype.card_fin] using
    johnson_eigenmatrix_general (α := Fin n) (k := k) (by rwa [Fintype.card_fin])

end TauCeti
