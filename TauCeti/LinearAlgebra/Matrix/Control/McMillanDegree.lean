/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.BlockHankel
public import TauCeti.LinearAlgebra.Matrix.Control.Observability
import TauCeti.LinearAlgebra.Matrix.Intertwining
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# The McMillan degree as the rank of a block Hankel matrix

The McMillan degree of a realizable Markov sequence `M` is the least element of
`TauCeti.realizationDims M`, the set of possible state dimensions. Over a field, every block
Hankel matrix has rank at most this degree. Once both block horizons reach the degree, its
rank is exactly the degree (`IsLeast.rank_blockHankelMatrix`).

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
    ∀ k : ℕ, C * A ^ k * B = M k}

/-- Membership in `realizationDims M` is witnessed by a triple realizing every term of `M`. -/
theorem mem_realizationDims_iff {M : ℕ → Matrix p m R} {d : ℕ} :
    d ∈ realizationDims M ↔
      ∃ (A : Matrix (Fin d) (Fin d) R) (B : Matrix (Fin d) m R) (C : Matrix p (Fin d) R),
        ∀ k : ℕ, C * A ^ k * B = M k :=
  Iff.rfl

end TauCeti

namespace Matrix

variable {K m n p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m]

/-- **Restriction to the reachable subspace.** The sequence `k ↦ C * A ^ k * B` of the given
system admits a realization of dimension `finrank K (reachableSubspace A B)`. -/
theorem exists_realization_finrank_reachableSubspace (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) :
    let d := finrank K (reachableSubspace A B)
    ∃ (U : Matrix (Fin d) (Fin d) K) (V : Matrix (Fin d) m K) (W : Matrix p (Fin d) K),
      ∀ k : ℕ, W * U ^ k * V = C * A ^ k * B := by
  obtain ⟨P, _, _, hP⟩ := (reachableSubspace A B).exists_matrix_mul_eq_one_range_mulVecLin_eq
  have hA (j) : (A * P).col j ∈ LinearMap.range P.mulVecLin := by
    rw [col_mul_eq_mulVec_col, hP]
    apply mulVec_mem_reachableSubspace_of_mem
    simpa only [hP] using col_mem_range_mulVecLin P j
  have hB (j) : B.col j ∈ LinearMap.range P.mulVecLin := by
    obtain ⟨v, hv⟩ := col_mem_range_mulVecLin B j
    rw [hP, ← hv]
    exact mulVec_mem_reachableSubspace v
  obtain ⟨U, hu⟩ := exists_mul_eq_of_range_le hA
  obtain ⟨V, hv⟩ := exists_mul_eq_of_range_le hB
  refine ⟨U, V, C * P, fun k => ?_⟩
  rw [Matrix.mul_assoc C P, ← pow_mul_eq_mul_pow_of_mul_eq_mul hu.symm k,
    Matrix.mul_assoc, Matrix.mul_assoc, hv, Matrix.mul_assoc]

private theorem isControllable_of_minimal {A : Matrix n n K} {B : Matrix n m K}
    {C : Matrix p n K}
    (hmin : ∀ (d : ℕ) (U : Matrix (Fin d) (Fin d) K) (V : Matrix (Fin d) m K)
      (W : Matrix p (Fin d) K), (∀ k : ℕ, W * U ^ k * V = C * A ^ k * B) → Fintype.card n ≤ d) :
    IsControllable A B := by
  obtain ⟨U, V, W, h⟩ := exists_realization_finrank_reachableSubspace A B C
  rw [isControllable_iff_rank_ctrbMatrix]
  refine le_antisymm (rank_le_card_height _) ?_
  rw [rank_ctrbMatrix]
  exact hmin _ U V W h

/-- A controllable and observable realization over a nontrivial commutative ring has
state dimension equal to the rank of every block Hankel matrix with enough rows and columns
of blocks.
The output index type need not be finite. -/
theorem IsControllable.rank_blockHankelMatrix {R : Type*} [CommRing R] [Nontrivial R]
    {A : Matrix n n R} {B : Matrix n m R} {C : Matrix p n R}
    (hc : IsControllable A B) (ho : IsObservable A C)
    {s t : ℕ} (hs : Fintype.card n ≤ s) (ht : Fintype.card n ≤ t) :
    (blockHankelMatrix (fun k => C * A ^ k * B) s t).rank = Fintype.card n := by
  have hr : LinearMap.range (extendedCtrbMatrix A B t).mulVecLin = ⊤ := by
    rw [range_mulVecLin_extendedCtrbMatrix A B ht, (isControllable_iff A B).mp hc]
  have hi : Function.Injective (extendedCtrbMatrix Aᵀ Cᵀ s)ᵀ.mulVecLin := by
    intro x y hxy
    apply (isObservable_iff_injective A C).mp ho
    funext k i
    simpa only [mulVecLin_apply, transpose_extendedCtrbMatrix_mulVec, Fin.val_castLE] using
      congrFun hxy (Fin.castLE hs k, i)
  rw [← transpose_extendedCtrbMatrix_mul_extendedCtrbMatrix, ← finrank_range_mulVecLin,
    mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hr, LinearMap.finrank_range_of_inj hi,
    finrank_fintype_fun_eq_card]

variable [Finite p]

/-- **Minimality over a field.** A realization has the least possible number of states
exactly when it is controllable and observable. -/
theorem _root_.TauCeti.Matrix.isLeast_iff_isControllable_and_isObservable
    {M : ℕ → Matrix p m K} {A : Matrix n n K} {B : Matrix n m K} {C : Matrix p n K}
    (h : ∀ k : ℕ, C * A ^ k * B = M k) :
    IsLeast (realizationDims M) (Fintype.card n) ↔ IsControllable A B ∧ IsObservable A C := by
  let := Fintype.ofFinite p
  constructor
  · intro hm
    constructor
    · apply isControllable_of_minimal (C := C)
      intro d U V W h'
      exact hm.2 (mem_realizationDims_iff.mpr ⟨U, V, W, fun k => (h' k).trans (h k)⟩)
    · rw [isObservable_iff_isControllable_transpose]
      apply isControllable_of_minimal (C := Bᵀ)
      intro d U V W h'
      refine hm.2 (mem_realizationDims_iff.mpr ⟨Uᵀ, Wᵀ, Vᵀ, fun k => Eq.trans ?_ (h k)⟩)
      simpa only [transpose_mul, transpose_pow, transpose_transpose, Matrix.mul_assoc] using
        congrArg Matrix.transpose (h' k)
  · rintro ⟨hc, ho⟩
    constructor
    · have hdim : finrank K (reachableSubspace A B) = Fintype.card n := by
        rw [(isControllable_iff A B).mp hc, finrank_top, finrank_fintype_fun_eq_card]
      rw [← hdim, mem_realizationDims_iff]
      obtain ⟨U, V, W, hw⟩ := exists_realization_finrank_reachableSubspace A B C
      exact ⟨U, V, W, fun k => (hw k).trans (h k)⟩
    · intro d hd
      obtain ⟨U, V, W, h'⟩ := mem_realizationDims_iff.mp hd
      have he := hc.rank_blockHankelMatrix ho le_rfl le_rfl
      simp only [h] at he
      have hl := rank_blockHankelMatrix_le_card U V W (Fintype.card n) (Fintype.card n)
      simp only [h', Fintype.card_fin] at hl
      exact he.symm.le.trans hl

omit [Fintype m] in
/-- **Over a field, the McMillan degree is the eventual Hankel rank.** If the least dimension
of a realization of `M` is `r`, every block Hankel matrix has rank at most `r`. Equality holds
as soon as each of the two block horizons reaches `r`. -/
theorem _root_.IsLeast.rank_blockHankelMatrix [Finite m] {M : ℕ → Matrix p m K} {r : ℕ}
    (h : IsLeast (realizationDims M) r) :
    (∀ s t : ℕ, (blockHankelMatrix M s t).rank ≤ r) ∧
      ∀ s t : ℕ, r ≤ s → r ≤ t → (blockHankelMatrix M s t).rank = r := by
  let := Fintype.ofFinite m
  obtain ⟨A, B, C, he⟩ := mem_realizationDims_iff.mp h.1
  have hmin : IsLeast (realizationDims M) (Fintype.card (Fin r)) := by
    simpa only [Fintype.card_fin] using h
  obtain ⟨hc, ho⟩ := (TauCeti.Matrix.isLeast_iff_isControllable_and_isObservable he).mp hmin
  constructor
  · intro s t
    simpa only [he, Fintype.card_fin] using rank_blockHankelMatrix_le_card A B C s t
  · intro s t hs ht
    rw [← Fintype.card_fin r] at hs ht
    simpa only [he, Fintype.card_fin] using hc.rank_blockHankelMatrix ho hs ht

end Matrix
