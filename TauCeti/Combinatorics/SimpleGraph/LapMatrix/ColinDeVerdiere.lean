/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Generalized
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# The Colin de Verdière invariant

A *generalized Laplacian* of a finite graph `G` (`SimpleGraph.IsGeneralizedLaplacian`) is a real
symmetric matrix which is negative on the edges and zero at the distinct nonadjacent pairs; its
diagonal is arbitrary. The *Colin de Verdière invariant* `μ(G)` is the largest corank of a
generalized Laplacian of `G` which has exactly one negative eigenvalue, of multiplicity one, and
satisfies the *strong Arnold hypothesis*: the only symmetric matrix `X` with `M * X = 0` that
vanishes on the diagonal and on the edges is `0`. On the empty vertex type there are no such
generalized Laplacians, and `μ(G) = 0` by convention.

On a nonempty vertex type such matrices exist: the Laplacian plus the identity, with the diagonal
entry at one vertex replaced by `-1`, is nonsingular with exactly one negative eigenvalue. One
negative eigenvalue means rank at least one, so `μ(G) ≤ n - 1`. The matrix `-J`, with all
entries `-1`, attains this bound for every nonempty complete graph. For an edgeless graph the
generalized Laplacians are the diagonal matrices, and the strong Arnold hypothesis allows at most
one zero on the diagonal, so `μ = 1` as soon as there are two vertices.

## Main definitions

* `SimpleGraph.HasStrongArnold`: the strong Arnold hypothesis.
* `SimpleGraph.colinDeVerdiereMatrices`, `SimpleGraph.colinDeVerdiere`: the matrices in the
  definition of the invariant, and the invariant.

## Main results

* `SimpleGraph.colinDeVerdiereMatrices_nonempty`: on a nonempty vertex type, the set of
  Colin de Verdière matrices is nonempty.
* `SimpleGraph.Iso.colinDeVerdiere_eq`: the invariant depends only on the isomorphism class.
* `SimpleGraph.colinDeVerdiere_le_card_sub_one`: `μ(G) ≤ n - 1`.
* `SimpleGraph.colinDeVerdiere_top`, `SimpleGraph.colinDeVerdiere_bot`: the values on complete and
  on edgeless graphs.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §7.3, p. 102.
* K. Naderi, K. Pankrashkin, *Introduction to Spectral Graph Theory*, Birkhäuser, 2025,
  Definitions 3.3.1, 4.4.1 and 4.4.3, and Exercise 4.4.1.
* The definitions of the strong Arnold hypothesis, the Colin de Verdière matrices and the
  invariant, and the statement for complete and edgeless graphs (without proof), also appear in
  B. Braams, `lean-ASGT`, `ASGT/LaplacianSpectra/ColinDeVerdiere.lean`
  (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Finset Matrix Module

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {M : Matrix V V ℝ}

variable [Fintype V] [Fintype W]

/-! ### The strong Arnold hypothesis -/

/-- The **strong Arnold hypothesis** for `M` relative to `G`: the only symmetric `X` with zero
diagonal, zero entries on the edges of `G`, and `M * X = 0` is `X = 0`. -/
def HasStrongArnold (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop :=
  ∀ X : Matrix V V ℝ, X.IsSymm → (∀ x, X x x = 0) → (∀ x y, G.Adj x y → X x y = 0) →
    M * X = 0 → X = 0

theorem hasStrongArnold_iff : G.HasStrongArnold M ↔
    ∀ X : Matrix V V ℝ, X.IsSymm → (∀ x, X x x = 0) → (∀ x y, G.Adj x y → X x y = 0) →
      M * X = 0 → X = 0 :=
  Iff.rfl

/-- A nonsingular matrix satisfies the strong Arnold hypothesis. -/
theorem HasStrongArnold.of_isUnit [DecidableEq V] (hM : IsUnit M) : G.HasStrongArnold M :=
  fun _ _ _ _ h ↦ hM.mul_right_eq_zero.1 h

/-- Every matrix satisfies the strong Arnold hypothesis relative to the complete graph. -/
@[simp]
theorem hasStrongArnold_top (M : Matrix V V ℝ) : (⊤ : SimpleGraph V).HasStrongArnold M := by
  intro X _ hd he _
  ext x y
  rcases eq_or_ne x y with rfl | hxy
  · exact hd x
  · exact he x y hxy

/-- Relabelling the vertices in the strong Arnold hypothesis along a graph isomorphism. -/
theorem HasStrongArnold.submatrix {M : Matrix W W ℝ} (hM : H.HasStrongArnold M) (e : G ≃g H) :
    G.HasStrongArnold (M.submatrix e e) := by
  intro X hX hd he h
  have key := hM (X.submatrix e.symm e.symm) (hX.submatrix _) (fun _ ↦ hd _)
    (fun x y hxy ↦ he _ _ (e.symm.map_adj_iff.2 hxy)) (by
      have h' := congrArg (fun Y : Matrix V V ℝ ↦ Y.submatrix e.symm e.symm) h
      have hMe : (M.submatrix e e).submatrix e.symm e.symm = M := by ext; simp
      rw [← hMe]
      -- `e.symm.toEquiv` coerces to the function `e.symm`
      simpa using (submatrix_mul_equiv _ _ _ e.symm.toEquiv _).trans h')
  ext x y
  simpa using congrFun (congrFun key (e x)) (e y)

/-- A diagonal matrix satisfies the strong Arnold hypothesis relative to the edgeless graph exactly
when it has at most one zero on the diagonal. -/
theorem hasStrongArnold_bot_diagonal_iff [DecidableEq V] {d : V → ℝ} :
    (⊥ : SimpleGraph V).HasStrongArnold (diagonal d) ↔ ∀ x y, d x = 0 → d y = 0 → x = y := by
  constructor
  · intro h x y hx hy
    by_contra hxy
    have h0 := h (single x y 1 + single y x 1) (by simp [IsSymm, add_comm])
      (fun z ↦ by
        rw [← Matrix.diag_apply (single x y (1 : ℝ) + single y x 1) z, diag_add,
          diag_single_of_ne _ _ _ hxy,
          diag_single_of_ne _ _ _ (Ne.symm hxy), add_zero, Pi.zero_apply])
      (by simp) (by simp [Matrix.mul_add, TauCeti.diagonal_mul_single, hx, hy])
    simpa [single_apply, hxy, Ne.symm hxy] using congrFun (congrFun h0 x) y
  · intro h X hX hd _ h0
    have hz (x y : V) (hx : d x ≠ 0) : X x y = 0 := by
      simpa [hx] using congrFun (congrFun h0 x) y
    ext x y
    by_cases hx : d x = 0
    · by_cases hy : d y = 0
      · rw [h x y hx hy]
        exact hd y
      · rw [← hX.apply]
        exact hz y x hy
    · exact hz x y hx

/-! ### The invariant -/

variable [DecidableEq V] [DecidableEq W]

/-- The **Colin de Verdière matrices** of `G`: generalized Laplacians with exactly one negative
eigenvalue, of multiplicity one, satisfying the strong Arnold hypothesis. -/
def colinDeVerdiereMatrices (G : SimpleGraph V) : Set (Matrix V V ℝ) :=
  {M | ∃ hM : G.IsGeneralizedLaplacian M,
    #{i | hM.isHermitian.eigenvalues i < 0} = 1 ∧ G.HasStrongArnold M}

/-- Every Colin de Verdière matrix is a generalized Laplacian. -/
theorem isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices
    (hM : M ∈ G.colinDeVerdiereMatrices) : G.IsGeneralizedLaplacian M := by
  obtain ⟨h, _⟩ := hM
  exact h

/-- Membership in the Colin de Verdière matrices, for any proof that the matrix is symmetric. -/
theorem mem_colinDeVerdiereMatrices_iff (hM : M.IsHermitian) : M ∈ G.colinDeVerdiereMatrices ↔
    G.IsGeneralizedLaplacian M ∧ #{i | hM.eigenvalues i < 0} = 1 ∧ G.HasStrongArnold M :=
  ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'⟩, fun ⟨h, h'⟩ ↦ ⟨h, h'⟩⟩

/-- The **Colin de Verdière invariant** `μ(G)`: the largest corank of a Colin de Verdière matrix.
It is `0` on the empty vertex type, where there is none. -/
noncomputable def colinDeVerdiere (G : SimpleGraph V) : ℕ :=
  sSup ((fun M : Matrix V V ℝ ↦ Fintype.card V - M.rank) '' G.colinDeVerdiereMatrices)

theorem colinDeVerdiere_le_iff {k : ℕ} : G.colinDeVerdiere ≤ k ↔
    ∀ M ∈ G.colinDeVerdiereMatrices, Fintype.card V - M.rank ≤ k := by
  rw [colinDeVerdiere, csSup_le_iff' ⟨Fintype.card V, ?_⟩, Set.forall_mem_image]
  rintro _ ⟨M, -, rfl⟩
  exact Nat.sub_le _ _

/-- The corank of a Colin de Verdière matrix is at most the invariant. -/
theorem card_sub_rank_le_colinDeVerdiere (hM : M ∈ G.colinDeVerdiereMatrices) :
    Fintype.card V - M.rank ≤ G.colinDeVerdiere :=
  colinDeVerdiere_le_iff.1 le_rfl M hM

/-- A Colin de Verdière matrix has a negative eigenvalue, so it is not `0`. -/
theorem one_le_rank_of_mem_colinDeVerdiereMatrices (hM : M ∈ G.colinDeVerdiereMatrices) :
    1 ≤ M.rank := by
  obtain ⟨h, h1, -⟩ := hM
  exact h1 ▸ h.isHermitian.card_neg_eigenvalues_le_rank

/-- The **upper bound** `μ(G) ≤ n - 1`. -/
theorem colinDeVerdiere_le_card_sub_one (G : SimpleGraph V) :
    G.colinDeVerdiere ≤ Fintype.card V - 1 :=
  colinDeVerdiere_le_iff.2 fun _ hM ↦
    Nat.sub_le_sub_left (one_le_rank_of_mem_colinDeVerdiereMatrices hM) _

/-- On the empty vertex type there are no Colin de Verdière matrices. -/
@[simp]
theorem colinDeVerdiereMatrices_eq_empty [IsEmpty V] (G : SimpleGraph V) :
    G.colinDeVerdiereMatrices = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun M hM ↦ ?_
  have := one_le_rank_of_mem_colinDeVerdiereMatrices hM
  have := M.rank_le_card_width
  simp_all

/-! ### Invariance under isomorphism -/

/-- Relabelling a Colin de Verdière matrix along a graph isomorphism. -/
theorem submatrix_mem_colinDeVerdiereMatrices {M : Matrix W W ℝ}
    (hM : M ∈ H.colinDeVerdiereMatrices) (e : G ≃g H) :
    M.submatrix e e ∈ G.colinDeVerdiereMatrices := by
  obtain ⟨h, h1, hA⟩ := hM
  refine ⟨h.submatrix e.toEmbedding, ?_, hA.submatrix e⟩
  have hc : M.charpoly = Polynomial.X ^ 0 * (M.submatrix e e).charpoly := by
    rw [pow_zero, one_mul]
    -- `reindex e.toEquiv.symm e.toEquiv.symm M` is `M.submatrix e e`
    simpa [reindex_apply] using (charpoly_reindex e.toEquiv.symm M).symm
  have := h.isHermitian.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul
    (h.submatrix e.toEmbedding).isHermitian hc (fun t ↦ if t < 0 then 1 else 0)
  rw [← h1, card_filter, card_filter, this]
  simp

private theorem colinDeVerdiere_le_of_iso (e : G ≃g H) :
    H.colinDeVerdiere ≤ G.colinDeVerdiere := colinDeVerdiere_le_iff.2 fun M hM ↦ by
  have h := card_sub_rank_le_colinDeVerdiere (submatrix_mem_colinDeVerdiereMatrices hM e)
  have hrank : (M.submatrix e e).rank = M.rank := by
    simpa using rank_submatrix M e.toEquiv e.toEquiv
  rwa [e.card_eq, hrank] at h

/-- The Colin de Verdière invariant depends only on the isomorphism class of the graph. -/
theorem Iso.colinDeVerdiere_eq (e : G ≃g H) : G.colinDeVerdiere = H.colinDeVerdiere :=
  (colinDeVerdiere_le_of_iso e.symm).antisymm (colinDeVerdiere_le_of_iso e)

/-! ### Existence of Colin de Verdière matrices -/

omit [DecidableEq V] in
/-- A generalized Laplacian with a prescribed negative diagonal entry and positive definite
restriction to the complementary coordinate hyperplane. -/
theorem exists_isGeneralizedLaplacian_diag_neg_one (G : SimpleGraph V) (a : V) :
    ∃ N : Matrix V V ℝ, G.IsGeneralizedLaplacian N ∧ N a a = -1 ∧
      ∀ x : V → ℝ, x a = 0 → x ≠ 0 → 0 < x ⬝ᵥ N *ᵥ x := by
  classical
  let N := G.lapMatrix ℝ + diagonal fun x ↦ if x = a then -(G.degree a + 1 : ℝ) else 1
  have hN : G.IsGeneralizedLaplacian N := G.isGeneralizedLaplacian_lapMatrix.add_diagonal _
  have hNa : N a a = -1 := by simp [N, lapMatrix_apply_self]
  refine ⟨N, hN, hNa, fun x hxa hx ↦ ?_⟩
  have hd : diagonal (fun x ↦ if x = a then -(G.degree a + 1 : ℝ) else 1) *ᵥ x = x := by
    ext y
    rcases eq_or_ne y a with rfl | hy
    · simp [mulVec_diagonal, hxa]
    · simp [mulVec_diagonal, hy]
  rw [add_mulVec, hd, dotProduct_add]
  exact add_pos_of_nonneg_of_pos
    (by simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x)
    (by simpa using dotProduct_star_self_pos_iff.2 hx)

/-- On a nonempty vertex type there is a Colin de Verdière matrix: the Laplacian plus the identity,
with the diagonal entry at one vertex replaced by `-1`. -/
theorem colinDeVerdiereMatrices_nonempty [Nonempty V] (G : SimpleGraph V) :
    G.colinDeVerdiereMatrices.Nonempty := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨M, hL, hv, hposM⟩ := G.exists_isGeneralizedLaplacian_diag_neg_one v
  have hM := hL.isHermitian
  have hneg := hM.one_le_card_neg_eigenvalues_of_diag_neg (v := v) (by simp [hv])
  have hpos := hM.card_le_card_pos_eigenvalues_add_one v fun x hxv hx ↦ by
    simpa using hposM x hxv hx
  -- At most one eigenvalue is not positive and at least one is negative, so none is zero.
  have hsplit := card_filter_add_card_filter_not (s := univ) fun i ↦ 0 < hM.eigenvalues i
  rw [card_univ] at hsplit
  have hsub : univ.filter (hM.eigenvalues · < 0) ⊆ univ.filter (¬ 0 < hM.eigenvalues ·) :=
    monotone_filter_right _ fun _ _ h ↦ not_lt_of_gt h
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have hdet : M.det ≠ 0 := by
    rw [hM.det_eq_prod_eigenvalues]
    refine prod_ne_zero_iff.2 fun i _ h0 ↦ ?_
    have h0' : hM.eigenvalues i = 0 := by simpa using h0
    simpa [h0'] using Finset.ext_iff.1 heq i
  have hcard := card_le_card hsub
  exact ⟨M, hL, by omega,
    .of_isUnit ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hdet))⟩

/-- On a nonempty vertex type the invariant is the corank of some Colin de Verdière matrix. -/
theorem exists_mem_colinDeVerdiereMatrices_card_sub_rank_eq [Nonempty V] (G : SimpleGraph V) :
    ∃ M ∈ G.colinDeVerdiereMatrices, Fintype.card V - M.rank = G.colinDeVerdiere :=
  Nat.sSup_mem (G.colinDeVerdiereMatrices_nonempty.image _)
    ⟨Fintype.card V, by rintro _ ⟨M, -, rfl⟩; exact Nat.sub_le _ _⟩

/-! ### Complete and edgeless graphs -/

/-- **Complete graphs**: `μ(Kₙ) = n - 1`. For `n ≥ 1`, the matrix with all entries `-1`
attains this value. For `n = 0`, the value is `0` by convention. -/
@[simp]
theorem colinDeVerdiere_top : (⊤ : SimpleGraph V).colinDeVerdiere = Fintype.card V - 1 := by
  refine (colinDeVerdiere_le_card_sub_one _).antisymm ?_
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
  · simp
  let M : Matrix V V ℝ := vecMulVec 1 (-1)
  have hL : (⊤ : SimpleGraph V).IsGeneralizedLaplacian M :=
    ⟨by ext; simp [M], by simp [M],
      fun x y hxy h ↦ absurd hxy h⟩
  have hrank : M.rank ≤ 1 := rank_vecMulVec_le _ _
  have hmem : M ∈ (⊤ : SimpleGraph V).colinDeVerdiereMatrices := by
    exact ⟨hL, le_antisymm (hL.isHermitian.card_neg_eigenvalues_le_rank.trans hrank)
      (hL.isHermitian.one_le_card_neg_eigenvalues_of_diag_neg (v := v) (by simp [M])),
      hasStrongArnold_top M⟩
  exact (Nat.sub_le_sub_left hrank _).trans (card_sub_rank_le_colinDeVerdiere hmem)

/-- The diagonal Colin de Verdière matrices of an edgeless graph: exactly one negative entry and at
most one zero. -/
theorem diagonal_mem_colinDeVerdiereMatrices_bot_iff {d : V → ℝ} :
    diagonal d ∈ (⊥ : SimpleGraph V).colinDeVerdiereMatrices ↔
      #{i | d i < 0} = 1 ∧ ∀ x y, d x = 0 → d y = 0 → x = y := by
  have hd : (diagonal d).IsHermitian := isHermitian_diagonal d
  have hcount : #{i | hd.eigenvalues i < 0} = #{i | d i < 0} := by
    have h := hd.roots_charpoly_eq_eigenvalues.symm.trans (roots_charpoly_diagonal d)
    have h' := congrArg (Multiset.countP (· < 0)) h
    simpa [Multiset.countP_map, ← filter_val] using h'
  rw [mem_colinDeVerdiereMatrices_iff hd, hcount, hasStrongArnold_bot_diagonal_iff]
  exact and_iff_right (isGeneralizedLaplacian_bot_iff.2 ⟨d, rfl⟩)

/-- **Edgeless graphs**: `μ = 1` on at least two vertices. -/
@[simp]
theorem colinDeVerdiere_bot [Nontrivial V] : (⊥ : SimpleGraph V).colinDeVerdiere = 1 := by
  have hcorank (d : V → ℝ) : Fintype.card V - (diagonal d).rank = #{i | d i = 0} := by
    rw [Matrix.rank_diagonal, ← Fintype.card_subtype_compl]
    simp only [Fintype.card_subtype, not_ne_iff]
  refine le_antisymm (colinDeVerdiere_le_iff.2 fun M hM ↦ ?_) ?_
  · obtain ⟨d, rfl⟩ := isGeneralizedLaplacian_bot_iff.1
      (isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hM)
    rw [hcorank, card_le_one]
    simpa using fun x hx y hy ↦ (diagonal_mem_colinDeVerdiereMatrices_bot_iff.1 hM).2 x y hx hy
  · obtain ⟨a, b, hab⟩ := exists_pair_ne V
    let d : V → ℝ := fun x ↦ if x = a then -1 else if x = b then 0 else 1
    have h0 (x : V) : d x = 0 ↔ x = b := by grind
    have h1 (x : V) : d x < 0 ↔ x = a := by grind
    have hd := diagonal_mem_colinDeVerdiereMatrices_bot_iff.2
      (show #{i | d i < 0} = 1 ∧ ∀ x y, d x = 0 → d y = 0 → x = y by
        simp only [h0, h1]
        simp [filter_eq'])
    simpa [hcorank, h0, filter_eq'] using card_sub_rank_le_colinDeVerdiere hd

end SimpleGraph
