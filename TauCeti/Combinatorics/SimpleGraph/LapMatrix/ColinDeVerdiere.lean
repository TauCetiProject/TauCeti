/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-!
# The Colin de Verdière invariant

A *generalized Laplacian* of a finite graph `G` is a real symmetric matrix which is negative on the
edges and zero at the distinct nonadjacent pairs; its diagonal is arbitrary. The *Colin de Verdière
invariant* `μ(G)` is the largest corank of a generalized Laplacian of `G` which has exactly one
negative eigenvalue, of multiplicity one, and satisfies the *strong Arnold hypothesis*: the only
symmetric matrix `X` with `M * X = 0` that vanishes on the diagonal and on the edges is `0`.

On a nonempty vertex type such matrices exist: the Laplacian plus the identity, with the diagonal
entry at one vertex replaced by `-1`, is nonsingular with exactly one negative eigenvalue. One
negative eigenvalue means rank at least one, so `μ(G) ≤ n - 1`. The matrix `-J`, with all
entries `-1`, shows that this bound is attained by the complete graph. For an edgeless graph the
generalized Laplacians are the diagonal matrices, and the strong Arnold hypothesis allows at most
one zero on the diagonal, so `μ = 1` as soon as there are two vertices.

## Main definitions

* `SimpleGraph.IsGeneralizedLaplacian`: generalized Laplacians of a graph.
* `SimpleGraph.HasStrongArnold`: the strong Arnold hypothesis.
* `SimpleGraph.colinDeVerdiereMatrices`, `SimpleGraph.colinDeVerdiere`: the matrices in the
  definition of the invariant, and the invariant.

## Main results

* `SimpleGraph.colinDeVerdiereMatrices_nonempty`: the invariant is the maximum of a nonempty set.
* `SimpleGraph.Iso.colinDeVerdiere_eq`: the invariant depends only on the isomorphism class.
* `SimpleGraph.colinDeVerdiere_le_card_sub_one`: `μ(G) ≤ n - 1`.
* `SimpleGraph.colinDeVerdiere_top`, `SimpleGraph.colinDeVerdiere_bot`: the values on complete and
  on edgeless graphs.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §7.3, p. 102.
* K. Naderi, K. Pankrashkin, *Introduction to Spectral Graph Theory*, Birkhäuser, 2025,
  Definitions 3.3.1, 4.4.1 and 4.4.3, and Exercise 4.4.1.
-/

public section

open Finset Matrix Module

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {M : Matrix V V ℝ}

/-! ### Generalized Laplacians -/

/-- A **generalized Laplacian** of `G`: a real symmetric matrix with negative entries on edges and
zero entries at distinct nonadjacent pairs; the diagonal is arbitrary. -/
structure IsGeneralizedLaplacian (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop where
  isHermitian : M.IsHermitian
  neg_of_adj : ∀ x y, G.Adj x y → M x y < 0
  eq_zero_of_not_adj : ∀ x y, x ≠ y → ¬ G.Adj x y → M x y = 0

/-- Adding a diagonal matrix to a generalized Laplacian gives a generalized Laplacian. -/
theorem IsGeneralizedLaplacian.add_diagonal [DecidableEq V] (hM : G.IsGeneralizedLaplacian M)
    (d : V → ℝ) : G.IsGeneralizedLaplacian (M + diagonal d) where
  isHermitian := hM.isHermitian.add (isHermitian_diagonal d)
  neg_of_adj x y h := by simpa [h.ne] using hM.neg_of_adj x y h
  eq_zero_of_not_adj x y hne h := by simpa [hne] using hM.eq_zero_of_not_adj x y hne h

/-- Relabelling the vertices of a generalized Laplacian along a graph isomorphism. -/
theorem IsGeneralizedLaplacian.submatrix {M : Matrix W W ℝ} (hM : H.IsGeneralizedLaplacian M)
    (e : G ≃g H) : G.IsGeneralizedLaplacian (M.submatrix e e) where
  isHermitian := hM.isHermitian.submatrix e
  neg_of_adj _ _ h := hM.neg_of_adj _ _ (e.map_adj_iff.2 h)
  eq_zero_of_not_adj _ _ hne h :=
    hM.eq_zero_of_not_adj _ _ (e.injective.ne hne) (e.map_adj_iff.not.2 h)

/-- The generalized Laplacians of the edgeless graph are the diagonal matrices. -/
theorem isGeneralizedLaplacian_bot_iff [DecidableEq V] :
    (⊥ : SimpleGraph V).IsGeneralizedLaplacian M ↔ ∃ d : V → ℝ, M = diagonal d := by
  refine ⟨fun h ↦ ⟨M.diag, ?_⟩, ?_⟩
  · ext x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · simpa [hxy] using h.eq_zero_of_not_adj x y hxy (by simp)
  · rintro ⟨d, rfl⟩
    exact ⟨isHermitian_diagonal d, by simp, fun x y hxy _ ↦ diagonal_apply_ne d hxy⟩

variable [Fintype V] [Fintype W]

/-- The Laplacian is a generalized Laplacian. -/
theorem isGeneralizedLaplacian_lapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsGeneralizedLaplacian (G.lapMatrix ℝ) where
  isHermitian := G.isHermitian_lapMatrix ℝ
  neg_of_adj x y h := by simp [lapMatrix, degMatrix, h.ne, h]
  eq_zero_of_not_adj x y hne h := by simp [lapMatrix, degMatrix, hne, h]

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
      exact (submatrix_mul_equiv _ _ _ e.symm.toEquiv _).trans h')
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
      (fun z ↦ by simp [single_apply]; grind) (by simp) (by
        ext u v
        simp [mul_add, diagonal_mul, single_apply]
        grind)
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
  rw [← h1, h.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  exact card_le_card (monotone_filter_right _ fun _ _ ↦ ne_of_lt)

/-- The **upper bound** `μ(G) ≤ n - 1`. -/
theorem colinDeVerdiere_le_card_sub_one (G : SimpleGraph V) :
    G.colinDeVerdiere ≤ Fintype.card V - 1 :=
  colinDeVerdiere_le_iff.2 fun _ hM ↦
    Nat.sub_le_sub_left (one_le_rank_of_mem_colinDeVerdiereMatrices hM) _

/-- On the empty vertex type there are no Colin de Verdière matrices. -/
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
  refine ⟨h.submatrix e, ?_, hA.submatrix e⟩
  have hc : M.charpoly = Polynomial.X ^ 0 * (M.submatrix e e).charpoly := by
    rw [pow_zero, one_mul]
    exact (charpoly_reindex e.symm.toEquiv M).symm
  have := h.isHermitian.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul
    (h.submatrix e).isHermitian hc (fun t ↦ if t < 0 then 1 else 0)
  rw [← h1, card_filter, card_filter, this]
  simp

private theorem colinDeVerdiere_le_of_iso (e : G ≃g H) :
    H.colinDeVerdiere ≤ G.colinDeVerdiere := colinDeVerdiere_le_iff.2 fun M hM ↦ by
  have h := card_sub_rank_le_colinDeVerdiere (submatrix_mem_colinDeVerdiereMatrices hM e)
  rwa [e.card_eq, show (M.submatrix e e).rank = M.rank from
    rank_submatrix M e.toEquiv e.toEquiv] at h

/-- The Colin de Verdière invariant depends only on the isomorphism class of the graph. -/
theorem Iso.colinDeVerdiere_eq (e : G ≃g H) : G.colinDeVerdiere = H.colinDeVerdiere :=
  (colinDeVerdiere_le_of_iso e.symm).antisymm (colinDeVerdiere_le_of_iso e)

/-! ### Existence of Colin de Verdière matrices -/

/-- A symmetric matrix with a negative diagonal entry has a negative eigenvalue. -/
private theorem one_le_card_eigenvalues_neg (hM : M.IsHermitian) {v : V} (hv : M v v < 0) :
    1 ≤ #{i | hM.eigenvalues i < 0} := by
  by_contra h
  simp only [not_le, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff, mem_univ, not_lt,
    true_imp_iff] at h
  have hpos := hM.posSemidef_iff_eigenvalues_nonneg.2 fun i ↦ by simpa using h (x := i)
  exact hv.not_ge hpos.diag_nonneg

/-- If the form of a symmetric matrix is positive at the nonzero vectors that vanish at `v`, then
at most one eigenvalue is not positive. -/
private theorem card_le_card_eigenvalues_pos_add_one (hM : M.IsHermitian) (v : V)
    (h : ∀ x : V → ℝ, x v = 0 → x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    Fintype.card V ≤ #{i | 0 < hM.eigenvalues i} + 1 := by
  let p : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v
  have hW := hM.neg.finrank_le_card_eigenvalues₀_lt (θ := 0) (W := LinearMap.ker p)
    fun x hx hx0 ↦ by simpa [neg_mulVec] using h x hx hx0
  have hrange := (LinearMap.range p).finrank_le
  have hsum := p.finrank_range_add_finrank_ker
  have hrev : #{i | hM.neg.eigenvalues₀ i < 0} = #{i | 0 < hM.eigenvalues₀ i} := by
    simp only [hM.eigenvalues₀_neg, neg_lt_zero, card_filter]
    exact Equiv.sum_comp Fin.revPerm fun i ↦ if 0 < hM.eigenvalues₀ i then 1 else 0
  rw [hrev, ← hM.card_eigenvalues_eq_card_eigenvalues₀ (0 < ·), Fintype.card_subtype] at hW
  rw [finrank_self] at hrange
  rw [finrank_fintype_fun_eq_card] at hsum
  omega

/-- On a nonempty vertex type there is a Colin de Verdière matrix: the Laplacian plus the identity,
with the diagonal entry at one vertex replaced by `-1`. -/
theorem colinDeVerdiereMatrices_nonempty [Nonempty V] (G : SimpleGraph V) :
    G.colinDeVerdiereMatrices.Nonempty := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  let d : V → ℝ := fun x ↦ if x = v then -(G.degree v + 1) else 1
  have hL := G.isGeneralizedLaplacian_lapMatrix.add_diagonal d
  set M := G.lapMatrix ℝ + diagonal d with hMdef
  have hM := hL.isHermitian
  have hneg := one_le_card_eigenvalues_neg hM (v := v) (by simp [hMdef, d, lapMatrix, degMatrix])
  have hpos := card_le_card_eigenvalues_pos_add_one hM v fun x hxv hx ↦ by
    have hd : diagonal d *ᵥ x = x := by
      ext y
      rcases eq_or_ne y v with rfl | hy
      · simp [mulVec_diagonal, hxv]
      · simp [mulVec_diagonal, d, hy]
    rw [hMdef, add_mulVec, hd, dotProduct_add]
    exact add_pos_of_nonneg_of_pos
      (by simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x)
      ((dotProduct_self_nonneg x).lt_of_ne' (dotProduct_self_eq_zero.not.2 hx))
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

/-- **Complete graphs**: `μ(Kₙ) = n - 1`, attained by the matrix with all entries `-1`. -/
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
    refine ⟨hL, le_antisymm (le_trans ?_ hrank)
      (one_le_card_eigenvalues_neg _ (v := v) (by simp [M])),
      hasStrongArnold_top M⟩
    rw [hL.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    exact card_le_card (monotone_filter_right _ fun _ _ ↦ ne_of_lt)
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
theorem colinDeVerdiere_bot [Nontrivial V] : (⊥ : SimpleGraph V).colinDeVerdiere = 1 := by
  have hcorank (d : V → ℝ) : Fintype.card V - (diagonal d).rank = #{i | d i = 0} := by
    have := card_filter_add_card_filter_not (s := univ) fun i ↦ d i = 0
    rw [Matrix.rank_diagonal, Fintype.card_subtype, ← card_univ]
    simp only [ne_eq] at this ⊢
    omega
  refine le_antisymm (colinDeVerdiere_le_iff.2 fun M hM ↦ ?_) ?_
  · obtain ⟨d, rfl⟩ := isGeneralizedLaplacian_bot_iff.1 hM.1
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
