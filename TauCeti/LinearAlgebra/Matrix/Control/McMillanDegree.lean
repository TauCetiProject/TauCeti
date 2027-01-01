/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.BlockHankel
public import TauCeti.LinearAlgebra.Matrix.Control.Realization
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.LinearAlgebra.Matrix.Intertwining
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The McMillan degree as the rank of a block Hankel matrix

The McMillan degree of a realizable Markov sequence `M` is the least element of
`TauCeti.realizationDims M`, the set of possible state dimensions. Over a field, every block
Hankel matrix has rank at most this degree. Once both block horizons reach the degree, its
rank is exactly the degree (`IsLeast.rank_blockHankelMatrix`). Both channel sets may be
infinite: a finite set of input columns spans all the others, and a realization of the
restricted sequence extends to the original one by the same linear combinations.
Over a commutative semiring satisfying the strong rank condition, any realization gives
an upper bound (`TauCeti.rank_blockHankelMatrix_le_of_mem_realizationDims`).

Over a field, a minimal realization must be controllable: a basis of the reachable subspace
gives a realization on just that many states, with no need to extend the basis. Applying
the same argument to the transposed system gives observability. Conversely, for a
controllable and observable system the rank of a sufficiently large block Hankel matrix
rules out any smaller realization. This full-rank statement alone holds over every nontrivial
commutative ring: the controllability map is surjective and the observation map is injective.

## References

* Eduardo D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  second edition, Springer, 1998, Theorem 27 and Corollaries 6.5.6–6.5.7.
-/

public section

open TauCeti Module

namespace TauCeti

variable {R m p : Type*} [Semiring R]

/-- The possible numbers of states in a realization of `M`, including zero if `M` vanishes. -/
def realizationDims (M : ℕ → Matrix p m R) : Set ℕ :=
  {d | ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
    IsRealization M A B C}

/-- Membership in `realizationDims M` is witnessed by a triple realizing every term of `M`. -/
theorem mem_realizationDims_iff {M : ℕ → Matrix p m R} {d : ℕ} :
    d ∈ realizationDims M ↔
      ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
        IsRealization M A B C :=
  Iff.rfl

/-- A realization on any finite state type contributes its cardinality to
`realizationDims M`. Renumbering the states does not change the Markov sequence. -/
theorem card_mem_realizationDims {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℕ → Matrix p m R} {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    (h : IsRealization M A B C) :
    Fintype.card n ∈ realizationDims M := by
  let e := Fintype.equivFin n
  refine mem_realizationDims_iff.mpr ⟨Matrix.reindexRingEquiv R e A,
    B.submatrix e.symm id, C.submatrix id e.symm, isRealization_iff.mpr fun k => ?_⟩
  rw [← map_pow, Matrix.coe_reindexRingEquiv, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  exact isRealization_iff.mp h k

open Matrix in
/-- Transposing each Markov parameter preserves the set of realization dimensions. -/
@[simp]
theorem realizationDims_transpose {S : Type*} [CommSemiring S] (M : ℕ → Matrix p m S) :
    realizationDims (fun k => (M k)ᵀ) = realizationDims M := by
  ext d
  rw [mem_realizationDims_iff, mem_realizationDims_iff]
  constructor
  · rintro ⟨A, B, C, h⟩
    exact ⟨Aᵀ, Cᵀ, Bᵀ, by simpa only [Matrix.transpose_transpose] using h.transpose⟩
  · rintro ⟨A, B, C, h⟩
    exact ⟨Aᵀ, Cᵀ, Bᵀ, h.transpose⟩

open Matrix in
/-- Over a commutative semiring satisfying the strong rank condition, every realization
dimension bounds the rank of every block Hankel matrix of `M`. Neither the input nor the
output index type needs to be finite. -/
theorem rank_blockHankelMatrix_le_of_mem_realizationDims {S : Type*} [CommSemiring S]
    [StrongRankCondition S] {M : ℕ → Matrix p m S} {d : ℕ} (hd : d ∈ realizationDims M)
    (s t : ℕ) : (blockHankelMatrix M s t).rank ≤ d := by
  obtain ⟨A, B, C, h⟩ := mem_realizationDims_iff.mp hd
  rw [← funext (isRealization_iff.mp h)]
  exact (rank_blockHankelMatrix_le_card A B C s t).trans (Fintype.card_fin d).le

end TauCeti

namespace Matrix

variable {K m n p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]

/-- **Restriction to the reachable subspace.** The sequence `k ↦ C * A ^ k * B` of the given
system admits a realization of dimension `finrank K (reachableSubspace A B)`. -/
theorem finrank_reachableSubspace_mem_realizationDims (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) :
    finrank K (reachableSubspace A B) ∈ realizationDims (fun k => C * A ^ k * B) := by
  obtain ⟨P, _, _, hP⟩ := (reachableSubspace A B).exists_matrix_mul_eq_one_range_mulVecLin_eq
  have hA (j) : (A * P).col j ∈ LinearMap.range P.mulVecLin := by
    rw [col_mul_eq_mulVec_col, hP]
    apply mulVec_mem_reachableSubspace_of_mem
    simpa only [hP] using col_mem_range_mulVecLin P j
  have hB (j) : B.col j ∈ LinearMap.range P.mulVecLin := by
    obtain ⟨v, hv⟩ := col_mem_range_mulVecLin B j
    rw [hP, ← hv, mulVecLin_apply]
    exact mulVec_mem_reachableSubspace v
  obtain ⟨U, hu⟩ := exists_mul_eq_of_range_le hA
  obtain ⟨V, hv⟩ := exists_mul_eq_of_range_le hB
  refine mem_realizationDims_iff.mpr ⟨U, V, C * P, isRealization_iff.mpr fun k => ?_⟩
  rw [Matrix.mul_assoc C P, ← pow_mul_eq_mul_pow_of_mul_eq_mul hu.symm k,
    Matrix.mul_assoc, Matrix.mul_assoc, hv, Matrix.mul_assoc]

private theorem isControllable_of_minimal {M : ℕ → Matrix p m K}
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K}
    (h : IsRealization M A B C) (hmin : Fintype.card n ∈ lowerBounds (realizationDims M)) :
    IsControllable A B := by
  rw [isControllable_iff_rank_ctrbMatrix]
  refine le_antisymm (rank_le_card_height _) ?_
  rw [rank_ctrbMatrix]
  rw [← funext (isRealization_iff.mp h)] at hmin
  exact hmin (finrank_reachableSubspace_mem_realizationDims A B C)

-- Choose finitely many input columns spanning all the others. Any smaller realization
-- of the restricted sequence would extend to the original one by the same column relations.
omit [Fintype m] in
private theorem exists_minimal_submatrix {M : ℕ → Matrix p m K}
    {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K}
    (h : IsRealization M A B C) (hm : IsLeast (realizationDims M) (Fintype.card n)) :
    ∃ f : Fin B.rank → m, IsLeast (realizationDims (fun k => C * A ^ k * B.submatrix id f))
      (Fintype.card n) := by
  have hb := Submodule.exists_fun_fin_finrank_span_eq K (Set.range B.col)
  rw [finrank_span_range_col] at hb
  obtain ⟨v, hv, hs, _⟩ := hb
  choose f hf using hv
  have hcol : (B.submatrix id f).col = v := funext hf
  have hspan (j) : B.col j ∈ LinearMap.range (B.submatrix id f).mulVecLin := by
    rw [range_mulVecLin, hcol, hs]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨D, hD⟩ := exists_mul_eq_of_range_le hspan
  refine ⟨f, card_mem_realizationDims (A := A) (B := B.submatrix id f) (C := C)
    (isRealization_iff.mpr fun _ => rfl), fun d hd => hm.2 ?_⟩
  obtain ⟨U, V, W, hw⟩ := mem_realizationDims_iff.mp hd
  refine mem_realizationDims_iff.mpr ⟨U, V * D, W, isRealization_iff.mpr fun k => ?_⟩
  rw [← Matrix.mul_assoc, isRealization_iff.mp hw, Matrix.mul_assoc _ (B.submatrix id f), hD]
  exact isRealization_iff.mp h k

/-- **Minimality over a field.** A realization has the least possible number of states
exactly when it is controllable and observable. The output type may be infinite. -/
theorem _root_.TauCeti.IsRealization.isLeast_realizationDims_iff
    {M : ℕ → Matrix p m K} {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K}
    (h : IsRealization M A B C) :
    IsLeast (realizationDims M) (Fintype.card n) ↔ IsControllable A B ∧ IsObservable A C := by
  constructor
  · intro hm
    refine ⟨isControllable_of_minimal h hm.2, ?_⟩
    obtain ⟨f, hf⟩ := exists_minimal_submatrix h.transpose (by rwa [realizationDims_transpose])
    have hc := isControllable_of_minimal (A := Aᵀ) (B := Cᵀ.submatrix id f) (C := Bᵀ)
      (isRealization_iff.mpr fun _ => rfl) hf.2
    have ho := hc.isObservable_transpose
    rw [transpose_transpose] at ho
    refine isObservable_iff_free_outputs_eq_zero.mpr fun x hx =>
      isObservable_iff_free_outputs_eq_zero.mp ho x fun k => ?_
    funext i
    exact congrFun (hx k) (f i)
  · rintro ⟨hc, ho⟩
    refine ⟨card_mem_realizationDims h, ?_⟩
    intro d hd
    have he := hc.rank_blockHankelMatrix ho le_rfl le_rfl
    simp only [isRealization_iff.mp h] at he
    exact he.symm.le.trans (rank_blockHankelMatrix_le_of_mem_realizationDims hd _ _)

omit [Fintype m] in
/-- **Over a field, the McMillan degree is the eventual Hankel rank.** If the least dimension
of a realization of `M` is `r`, every block Hankel matrix has rank at most `r`. Equality holds
as soon as each of the two block horizons reaches `r`. Both channel sets may be infinite. -/
theorem _root_.IsLeast.rank_blockHankelMatrix {M : ℕ → Matrix p m K} {r : ℕ}
    (h : IsLeast (realizationDims M) r) :
    (∀ s t : ℕ, (blockHankelMatrix M s t).rank ≤ r) ∧
      ∀ s t : ℕ, r ≤ s → r ≤ t → (blockHankelMatrix M s t).rank = r := by
  obtain ⟨A, B, C, he⟩ := mem_realizationDims_iff.mp h.1
  obtain ⟨f, hf⟩ := exists_minimal_submatrix he (by rwa [Fintype.card_fin])
  have hsub : IsRealization (fun k => C * A ^ k * B.submatrix id f) A (B.submatrix id f) C :=
    isRealization_iff.mpr fun _ => rfl
  obtain ⟨hc, ho⟩ := hsub.isLeast_realizationDims_iff.mp hf
  refine ⟨rank_blockHankelMatrix_le_of_mem_realizationDims h.1, ?_⟩
  intro s t hs ht
  refine le_antisymm (rank_blockHankelMatrix_le_of_mem_realizationDims h.1 s t) ?_
  rw [← Fintype.card_fin r] at hs ht ⊢
  rw [← hc.rank_blockHankelMatrix ho hs ht, ← funext (isRealization_iff.mp he)]
  have : Module.Finite K (Submodule.span K
      (Set.range (blockHankelMatrix (fun k => C * A ^ k * B) s t).col)) := by
    rw [← transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix, span_col_mul]
    infer_instance
  conv_lhs => rw [← finrank_span_range_col]
  conv_rhs => rw [← finrank_span_range_col]
  refine Submodule.finrank_mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨j, i⟩, rfl⟩
  refine ⟨(j, f i), ?_⟩
  funext ⟨k, a⟩
  rw [col_apply, col_apply, blockHankelMatrix_apply, blockHankelMatrix_apply]
  rfl

end Matrix
