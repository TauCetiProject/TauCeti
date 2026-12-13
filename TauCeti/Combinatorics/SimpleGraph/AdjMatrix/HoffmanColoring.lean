/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.Order.BigOperators.Interlacing
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Weighted
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Hoffman's bound on the chromatic number

Let `G` be a finite simple graph on `n` vertices with adjacency eigenvalues
`λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ` (`SimpleGraph.adjEigenvalues`, indexed from `0` in Lean). If `G` is
`k`-colourable and `k ≤ n`, then `λ₁` plus the `k - 1` smallest eigenvalues is at most `0`:
`λ₁ + λ_(n-k+2) + ⋯ + λₙ ≤ 0`. In Lean the sum runs over the indices `j : Fin n` with
`n < j + k`. Consequently every `k`-colourable graph on a nonempty vertex type satisfies
`λ₁ + (k - 1) λₙ ≤ 0`; for a graph with an edge `λₙ < 0`, and this is Hoffman's bound
`χ(G) ≥ 1 - λ₁ / λₙ`.

The proof compresses the adjacency matrix `A` along the colour classes. Let `u ≠ 0` be an
eigenvector for `λ₁`, and let `S` be the matrix whose columns are the normalized restrictions of
`u` to the `m ≤ k` colour classes on which `u` does not vanish. Then `Sᵀ S = 1`, the
compression `B = Sᵀ A S` has zero diagonal because each colour class is independent, and the
vector `y` of the norms of the restrictions satisfies `S y = u`, so `yᵀ B y = λ₁ ‖y‖²`.
Hence the largest eigenvalue of `B` is at least `λ₁`. Cauchy interlacing for the
compression bounds its other eigenvalues below by the `m - 1` smallest eigenvalues of `A`, and
the eigenvalues of `B` sum to its trace `0`. This proves the bound for `m`. Since the
eigenvalues of `A` sum to `0`, the bound for `t` says `λ₂ + ⋯ + λ_(n-t+1) ≥ 0`, and this sum
stays nonnegative when it is shortened from its small end; this gives the bound for every `k`
with `m ≤ k ≤ n`.

## Main statements

* `SimpleGraph.largestEigenvalue_add_sum_nonpos`: if `G` is `k`-colourable and
  `k ≤ Fintype.card V`, then `λ₁ + ∑_{n < j + k} λ_(j+1) ≤ 0`.
* `SimpleGraph.largestEigenvalue_add_mul_smallestEigenvalue_nonpos`: if `G` is `k`-colourable
  and `V` is nonempty, then `λ₁ + (k - 1) λₙ ≤ 0`.

## References

* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 3.6.2 and Proposition 3.6.3 (i), p. 40, and Theorem 2.5.1, p. 26.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

section ClassCompression

variable {α : Type*} [DecidableEq α]

/-- The Euclidean norm of the restriction of `u` to the class `{v | c v = j}`. -/
private noncomputable def classNorm (c : V → α) (u : V → ℝ) (j : α) : ℝ :=
  √(∑ v with c v = j, u v ^ 2)

/-- The matrix whose columns are the normalized restrictions of `u` to the classes
`{v | c v = j}` on which `u` does not vanish. -/
private noncomputable def classMatrix (c : V → α) (u : V → ℝ) :
    Matrix V {j // classNorm c u j ≠ 0} ℝ :=
  Matrix.of fun v j ↦ if c v = j then u v / classNorm c u j else 0

omit [DecidableEq V] in
/-- The entries of `classMatrix c u`. -/
private theorem classMatrix_apply (c : V → α) (u : V → ℝ) (v : V)
    (j : {j // classNorm c u j ≠ 0}) :
    classMatrix c u v j = if c v = j then u v / classNorm c u j else 0 :=
  rfl

omit [DecidableEq V] in
/-- The columns of `classMatrix c u` are orthonormal. -/
private theorem transpose_classMatrix_mul_classMatrix (c : V → α) (u : V → ℝ) :
    (classMatrix c u)ᵀ * classMatrix c u = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, classMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hsq : classNorm c u i ^ 2 = ∑ v with c v = i, u v ^ 2 :=
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [one_apply_eq]
    calc _ = (∑ v with c v = i, u v ^ 2) / classNorm c u i ^ 2 := by
          rw [sum_div, sum_filter]
          exact sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      _ = 1 := by rw [← hsq, div_self (pow_ne_zero 2 i.property)]
  · rw [one_apply_ne hij]
    refine sum_eq_zero fun v _ ↦ ?_
    split_ifs with hi hj
    · exact absurd (Subtype.ext (hi.symm.trans hj)) hij
    all_goals simp

omit [DecidableEq V] in
/-- `classMatrix c u` sends the vector of the class norms of `u` back to `u`. -/
private theorem classMatrix_mulVec [Fintype α] (c : V → α) (u : V → ℝ) :
    classMatrix c u *ᵥ (fun j ↦ classNorm c u j) = u := by
  ext v
  simp only [mulVec, dotProduct, classMatrix_apply]
  by_cases hv : classNorm c u (c v) = 0
  · -- `u v ^ 2` is one term of the sum of squares whose square root `classNorm c u (c v)` is `0`.
    have hsq : u v ^ 2 ≤ classNorm c u (c v) ^ 2 := by
      rw [classNorm, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact single_le_sum (f := fun w ↦ u w ^ 2) (fun _ _ ↦ sq_nonneg _)
        (mem_filter.mpr ⟨mem_univ v, rfl⟩)
    rw [hv, zero_pow two_ne_zero] at hsq
    have huv : u v = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _))
    simp [huv]
  · rw [Fintype.sum_eq_single ⟨c v, hv⟩ fun j hj ↦ ?_]
    · simp [hv]
    · have hcv : c v ≠ j := fun h ↦ hj (Subtype.ext h.symm)
      simp [hcv]

omit [DecidableEq V] in
/-- For a proper colouring `c`, the compression of the adjacency matrix along `classMatrix c u`
has zero diagonal, because each colour class is independent. -/
private theorem transpose_classMatrix_mul_adjMatrix_mul_classMatrix_apply_self
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring α) (u : V → ℝ)
    (j : {j // classNorm c u j ≠ 0}) :
    ((classMatrix c u)ᵀ * G.adjMatrix ℝ * classMatrix c u) j j = 0 := by
  -- The diagonal entry is the quadratic form of `A` at the column `j`, which is supported on the
  -- independent colour class `j`.
  refine Eq.trans ?_ ((isWeightedAdjMatrix_adjMatrix G).dotProduct_mulVec_eq_zero_of_isIndepSet
    (c.isIndepSet_colorClass j) (v := fun v ↦ classMatrix c u v j) fun v hv ↦ ?_)
  · rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul_mul_apply, star_trivial,
      col_apply']
  · have hcv : c v ≠ j := fun h ↦ hv (h ▸ c.mem_colorClass v)
    simp [classMatrix_apply, hcv]

omit [DecidableEq V] in
/-- If `u ≠ 0`, then `u` does not vanish on some colour class. -/
private theorem nonempty_classNorm_ne_zero [Finite α] (c : V → α) {u : V → ℝ} (hu : u ≠ 0) :
    Nonempty {j // classNorm c u j ≠ 0} := by
  have := Fintype.ofFinite α
  by_contra h
  rw [not_nonempty_iff] at h
  exact hu (by rw [← classMatrix_mulVec c u]; ext; simp [mulVec, dotProduct])

end ClassCompression

variable [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Let `u` satisfy `A u = λ₁ u` and not vanish on some class `{v | c v = j}`. Then the largest
eigenvalue of the compression of the adjacency matrix along `classMatrix c u` is at least `λ₁`. -/
private theorem largestEigenvalue_le_eigenvalues₀_classMatrix {α : Type*} [Fintype α]
    [DecidableEq α] (c : V → α) {u : V → ℝ}
    (hu : G.adjMatrix ℝ *ᵥ u = G.largestEigenvalue • u) [Nonempty {j // classNorm c u j ≠ 0}] :
    G.largestEigenvalue ≤ (isHermitian_conjTranspose_mul_mul (classMatrix c u)
      (G.isHermitian_adjMatrix ℝ)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  set S := classMatrix c u
  set y : {j // classNorm c u j ≠ 0} → ℝ := fun j ↦ classNorm c u j
  have hSy : S *ᵥ y = u := classMatrix_mulVec _ _
  have hyy : y ⬝ᵥ y = u ⬝ᵥ u := by
    have h : (S *ᵥ y) ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ y := by
      rw [dotProduct_mulVec, vecMul_mulVec, transpose_classMatrix_mul_classMatrix, vecMul_one]
    rw [← h, hSy]
  have hy0 : y ≠ 0 := fun h ↦ (Classical.arbitrary {j // classNorm c u j ≠ 0}).property
    (by simpa [y] using congrFun h (Classical.arbitrary _))
  have hpos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hy0))
  -- `yᵀ (Sᵀ A S) y = uᵀ A u = λ₁ ‖u‖² = λ₁ ‖y‖²`, and the Rayleigh bound for `Sᵀ A S`.
  have hform : y ⬝ᵥ (Sᴴ * G.adjMatrix ℝ * S) *ᵥ y = G.largestEigenvalue * (y ⬝ᵥ y) := by
    have h : (S *ᵥ y) ⬝ᵥ (G.adjMatrix ℝ *ᵥ (S *ᵥ y)) = y ⬝ᵥ (Sᴴ * G.adjMatrix ℝ * S) *ᵥ y := by
      rw [conjTranspose_eq_transpose_of_trivial]
      simp only [dotProduct_mulVec, vecMul_mulVec, vecMul_vecMul, Matrix.mul_assoc]
    rw [← h, hSy, hu, dotProduct_smul, smul_eq_mul, hyy]
  have hray := ((isHermitian_conjTranspose_mul_mul S
    (G.isHermitian_adjMatrix ℝ)).re_star_dotProduct_mulVec_mem_Icc y).2
  simp only [star_trivial, RCLike.re_to_real, hform] at hray
  exact le_of_mul_le_mul_right hray hpos

omit [DecidableEq V] [Nonempty V] in
/-- For a proper colouring `c`, the eigenvalues of the compression of the adjacency matrix along
`classMatrix c u` sum to `0`. -/
private theorem sum_eigenvalues₀_classMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (c : G.Coloring α) (u : V → ℝ) :
    ∑ i, (isHermitian_conjTranspose_mul_mul (classMatrix c u)
      (G.isHermitian_adjMatrix ℝ)).eigenvalues₀ i = 0 := by
  rw [IsHermitian.sum_eigenvalues₀_eq_re_trace, conjTranspose_eq_transpose_of_trivial,
    Matrix.trace, sum_eq_zero fun j _ ↦ ?_, map_zero]
  exact transpose_classMatrix_mul_adjMatrix_mul_classMatrix_apply_self G c u j

/-- Hoffman's bound for the number `m` of colour classes on which a top eigenvector does not
vanish: a `k`-colourable graph satisfies `λ₁ + ∑_{n < j + m} λ_(j+1) ≤ 0` for some
`m ≤ min k n`. -/
private theorem exists_largestEigenvalue_add_sum_nonpos {k : ℕ} (hk : G.Colorable k) :
    ∃ m, m ≤ k ∧ m ≤ Fintype.card V ∧
      G.largestEigenvalue + ∑ j ∈ univ.filter (fun j : Fin (Fintype.card V) ↦
          Fintype.card V < (j : ℕ) + m),
        G.adjEigenvalues j ≤ 0 := by
  obtain ⟨c⟩ := hk
  obtain ⟨u, -, hu0, hu⟩ := G.exists_nonneg_mulVec_eq_largestEigenvalue_smul
  have := nonempty_classNorm_ne_zero c hu0
  have hS : (classMatrix c u)ᴴ * classMatrix c u = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_classMatrix_mul_classMatrix]
  have hlam := G.largestEigenvalue_le_eigenvalues₀_classMatrix c hu
  have htr := G.sum_eigenvalues₀_classMatrix c u
  set μ := (isHermitian_conjTranspose_mul_mul (classMatrix c u)
    (G.isHermitian_adjMatrix ℝ)).eigenvalues₀
  have hint := (G.isHermitian_adjMatrix ℝ).interlaces_eigenvalues₀_conjTranspose_mul_mul hS
  have hlow := hint.sum_filter_le_sum_filter 1
  -- Split off the largest eigenvalue `μ 0` of the compression.
  have h0 : ∑ i ∈ univ.filter (fun i : Fin (Fintype.card {j // classNorm c u j ≠ 0}) ↦
      ¬1 ≤ (i : ℕ)), μ i = μ ⟨0, Fintype.card_pos⟩ :=
    sum_eq_single_of_mem _ (by simp) fun i hi hne ↦
      absurd (Fin.ext (by
        simp only [mem_filter, mem_univ, true_and, not_le] at hi
        exact Nat.lt_one_iff.mp hi)) hne
  have hsplit := sum_filter_add_sum_filter_not univ
    (fun i : Fin (Fintype.card {j // classNorm c u j ≠ 0}) ↦ 1 ≤ (i : ℕ)) μ
  refine ⟨_, ?_, (TauCeti.interlaces_iff.mp hint).1, ?_⟩
  · exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k)
  · simp only [Nat.lt_iff_add_one_le, adjEigenvalues_def]
    linarith

/-- For `t ≤ n`, the indices split into `0`, the indices `j` with `n < j + t`, and the indices `j`
with `0 < j` and `j + t ≤ n`. Since the eigenvalues sum to `0`, so do the three partial sums. -/
private theorem largestEigenvalue_add_sum_add_sum_eq_zero {t : ℕ}
    (htn : t ≤ Fintype.card V) :
    G.largestEigenvalue + ∑ j ∈ univ.filter (fun j : Fin (Fintype.card V) ↦
        Fintype.card V < (j : ℕ) + t),
        G.adjEigenvalues j +
      ∑ j ∈ univ.filter (fun j : Fin (Fintype.card V) ↦ 0 < (j : ℕ) ∧ (j : ℕ) + t ≤ Fintype.card V),
        G.adjEigenvalues j = 0 := by
  rw [largestEigenvalue_def, add_assoc,
    ← sum_union (disjoint_filter.mpr fun j _ h1 h2 ↦ by omega),
    ← sum_insert (by simp only [mem_union, mem_filter, mem_univ, true_and]; omega),
    ← G.sum_adjEigenvalues]
  congr 1
  ext j
  simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and, Fin.ext_iff, iff_true]
  omega

/-- **Hoffman's inequality.** If `G` is `k`-colourable with `k ≤ n`, then `λ₁` plus the sum of
the `k - 1` smallest adjacency eigenvalues, those of index `j` with `n < j + k`, is at most `0`. -/
theorem largestEigenvalue_add_sum_nonpos {k : ℕ} (hk : G.Colorable k)
    (hkn : k ≤ Fintype.card V) :
    G.largestEigenvalue + ∑ j ∈ univ.filter (fun j : Fin (Fintype.card V) ↦
        Fintype.card V < (j : ℕ) + k),
      G.adjEigenvalues j ≤ 0 := by
  obtain ⟨m, hmk, hmn, hm⟩ := G.exists_largestEigenvalue_add_sum_nonpos hk
  have hsm := G.largestEigenvalue_add_sum_add_sum_eq_zero hmn
  have hsk := G.largestEigenvalue_add_sum_add_sum_eq_zero hkn
  -- Shortening `λ₂ + ⋯ + λ_(n-m+1)` from its small end to `λ₂ + ⋯ + λ_(n-k+1)` keeps it
  -- nonnegative.
  have hpos := sum_nonneg_of_subset_of_sum_nonneg (f := G.adjEigenvalues)
    (s := {j : Fin (Fintype.card V) | 0 < (j : ℕ) ∧ (j : ℕ) + k ≤ Fintype.card V})
    (t := {j : Fin (Fintype.card V) | 0 < (j : ℕ) ∧ (j : ℕ) + m ≤ Fintype.card V})
    (fun j hj ↦ by simp only [mem_filter, mem_univ, true_and] at hj ⊢; omega)
    (fun i hi j hj hjs ↦ G.adjEigenvalues_antitone <| Fin.le_iff_val_le_val.mpr <| by
      simp only [mem_filter, mem_univ, true_and, not_and, not_le] at hi hj hjs
      omega)
    (by linarith)
  linarith

/-- **Hoffman's bound**, multiplied out: if `G` is `k`-colourable, then `λ₁ + (k - 1) λₙ ≤ 0`.
For a graph with an edge `λₙ < 0`, and this is `χ(G) ≥ 1 - λ₁ / λₙ`. -/
theorem largestEigenvalue_add_mul_smallestEigenvalue_nonpos {k : ℕ} (hk : G.Colorable k) :
    G.largestEigenvalue + ((k : ℝ) - 1) * G.smallestEigenvalue ≤ 0 := by
  have hk0 : 0 < k := by
    obtain ⟨c⟩ := hk
    exact (c (Classical.arbitrary V)).pos
  have hk' : G.Colorable (min k (Fintype.card V)) := by
    rcases le_total k (Fintype.card V) with h | h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      exact G.colorable_of_fintype
  have hmain := G.largestEigenvalue_add_sum_nonpos hk' (min_le_right _ _)
  have hsum := card_nsmul_le_sum
    {j : Fin (Fintype.card V) | Fintype.card V < (j : ℕ) + min k (Fintype.card V)}
    G.adjEigenvalues _ fun j _ ↦ G.smallestEigenvalue_le_adjEigenvalues j
  rw [nsmul_eq_mul] at hsum
  have hcard : #{j : Fin (Fintype.card V) | Fintype.card V < (j : ℕ) + min k (Fintype.card V)} +
      1 ≤ k := by
    have h : #{j : Fin (Fintype.card V) | Fintype.card V < (j : ℕ) + min k (Fintype.card V)} ≤
        #(Ioo (Fintype.card V - min k (Fintype.card V)) (Fintype.card V)) :=
      card_le_card_of_injOn Fin.val (fun j hj ↦ by
        have := j.isLt
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj
        simp only [coe_Ioo, Set.mem_Ioo]
        omega) Fin.val_injective.injOn
    rw [Nat.card_Ioo] at h
    omega
  have hcard' : (#{j : Fin (Fintype.card V) | Fintype.card V < (j : ℕ) +
      min k (Fintype.card V)} : ℝ) ≤ k - 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at this
    linarith
  nlinarith [G.smallestEigenvalue_nonpos]

end SimpleGraph
