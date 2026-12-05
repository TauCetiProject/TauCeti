/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron–Frobenius theory of bipartite graphs and Markov weights

Let `Λ` be an entrywise nonnegative real `ι × κ` matrix. It is the weighted adjacency data of a
bipartite graph with vertex classes `ι` and `κ`, whose symmetric adjacency matrix is the block
matrix `fromBlocks 0 Λ Λᵀ 0` on `ι ⊕ κ`. When this graph is connected, that is when the block
matrix is irreducible, the Perron–Frobenius theorem for `fromBlocks 0 Λ Λᵀ 0` gives the following
statements about `ΛᵀΛ`, whose Perron eigenvalue is the squared `ℓ²` operator norm `‖Λ‖ ^ 2`:

* there is a vector `s` with strictly positive entries and `Λᵀ (Λ s) = ‖Λ‖ ^ 2 • s`, and `Λ s`
  then has strictly positive entries too;
* every eigenvector of `ΛᵀΛ` with strictly positive entries, for any eigenvalue, has eigenvalue
  `‖Λ‖ ^ 2`, and every nonzero eigenvector of `ΛᵀΛ` with nonnegative entries, for any eigenvalue,
  is a positive multiple of `s`;
* for every nonzero nonnegative `b : κ → ℝ` exactly one such `s` satisfies `b ⬝ᵥ s = 1`.

The norm `‖Λ‖` is also the norm of the adjacency matrix
(`Matrix.l2_opNorm_fromBlocks_zero_conjTranspose`), the norm of the bipartite graph. Its
identification with the eigenvalue rests on a statement about symmetric matrices: an entrywise
nonnegative real symmetric matrix with an eigenvector of strictly positive entries has that
eigenvalue as its `ℓ²` operator norm, because the eigenvalue is its spectral radius and the
spectral radius of a self-adjoint matrix is its norm.

This is the matrix theory of Markov traces on inclusions of finite-dimensional C⋆-algebras
(multimatrix algebras). If `A = ⊕ᵢ M_{aᵢ}(ℂ) ⊆ B = ⊕ⱼ M_{bⱼ}(ℂ)` is a unital inclusion with
inclusion matrix `Λ`, a trace on `B` is determined by its values `sⱼ` on minimal projections of
the summands. It restricts to `A` with values `Λ s`, it is normalised when `b ⬝ᵥ s = 1`, and it is
a Markov trace of modulus `β` exactly when `Λᵀ (Λ s) = β • s`. For a connected inclusion the
results above say that a faithful normalised Markov trace exists, is unique, and has modulus
`‖Λ‖ ^ 2`, the squared norm of the inclusion graph.

## Main results

* `Matrix.IsHermitian.l2_opNorm_eq_of_mulVec_eq_smul`: a positive eigenvector of a nonnegative
  real symmetric matrix has the operator norm as eigenvalue.
* `Matrix.eq_l2_opNorm_sq_of_transpose_mulVec_mulVec_eq_smul`: a positive eigenvector of `ΛᵀΛ`
  has eigenvalue `‖Λ‖ ^ 2`.
* `Matrix.exists_transpose_mulVec_mulVec_eq_l2_opNorm_sq_smul`: for a connected bipartite graph,
  `ΛᵀΛ` has a positive eigenvector.
* `Matrix.exists_pos_eq_smul_of_transpose_mulVec_mulVec_eq_smul`: every nonzero nonnegative
  eigenvector of `ΛᵀΛ` is a positive multiple of it.
* `Matrix.existsUnique_transpose_mulVec_mulVec_eq_l2_opNorm_sq_smul_and_dotProduct_eq_one`: the
  positive eigenvector normalised by `b ⬝ᵥ s = 1` is unique.

## References

* F. M. Goodman, P. de la Harpe, V. F. R. Jones, *Coxeter Graphs and Towers of Algebras*, MSRI
  Publications 14, Springer (1989), Sections 1.3 and 2.7 (norms of bipartite graphs, inclusion
  matrices and Markov traces).
* V. F. R. Jones, V. S. Sunder, *Introduction to Subfactors*, London Mathematical Society Lecture
  Note Series 234, Cambridge University Press (1997), Sections 3.2 and 5.1 (Markov traces on
  finite-dimensional inclusions and the index as a squared graph norm).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

section Symmetric

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} {v : n → ℝ} {r : ℝ}

/-- An entrywise nonnegative real symmetric matrix with an eigenvector of strictly positive
entries, for the eigenvalue `r`, has `ℓ²` operator norm `r`. -/
theorem IsHermitian.l2_opNorm_eq_of_mulVec_eq_smul [Nonempty n] (hS : S.IsHermitian)
    (hS₀ : ∀ i j, 0 ≤ S i j) (hv : ∀ i, 0 < v i) (hSv : S *ᵥ v = r • v) : ‖S‖ = r := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hr : 0 ≤ r := by
    have h := mulVec_nonneg hS₀ (fun j ↦ (hv j).le) i₀
    rw [hSv] at h
    exact nonneg_of_mul_nonneg_left h (hv i₀)
  have hsa : IsSelfAdjoint (S.map ((↑) : ℝ → ℂ)) := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, ← conjTranspose_map _ fun a ↦ by simp, hS.eq]
  have h := spectralRadius_eq_of_mulVec_eq_smul hS₀ hv hSv
  rw [hsa.spectralRadius_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    l2_opNorm_map_ofReal] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) hr).1 h

end Symmetric

section Bipartite

variable {ι κ : Type*} {Λ : Matrix ι κ ℝ} {s t : κ → ℝ} {β γ : ℝ}

/-- In a connected bipartite graph, every vertex of `ι` has a neighbour in `κ`. -/
private theorem exists_pos_apply_of_isIrreducible_inl (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible)
    (i : ι) : ∃ j, 0 < Λ i j := by
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1
    ((isIrreducible_iff_forall_transGen hΛ.nonneg).1 hΛ (.inl i) (.inl i))
  rcases c with c | j
  · simp at hc
  · exact ⟨j, by simpa using hc⟩

/-- In a connected bipartite graph, every vertex of `κ` has a neighbour in `ι`. -/
private theorem exists_pos_apply_of_isIrreducible_inr (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible)
    (j : κ) : ∃ i, 0 < Λ i j := by
  obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1
    ((isIrreducible_iff_forall_transGen hΛ.nonneg).1 hΛ (.inr j) (.inr j))
  rcases c with i | c
  · exact ⟨i, by simpa using hc⟩
  · simp at hc

variable [Fintype κ]

/-- For a connected bipartite graph, `Λ` maps vectors with strictly positive entries to vectors
with strictly positive entries. -/
theorem mulVec_pos_of_isIrreducible_fromBlocks (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible)
    (hs : ∀ j, 0 < s j) (i : ι) : 0 < (Λ *ᵥ s) i := by
  obtain ⟨j, hj⟩ := exists_pos_apply_of_isIrreducible_inl hΛ i
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (by simpa using hΛ.nonneg (.inl i) (.inr k))
    (hs k).le) ⟨j, Finset.mem_univ j, mul_pos hj (hs j)⟩

/-- For a connected bipartite graph, `Λ` maps a nonzero vector with nonnegative entries to a
vector with a strictly positive entry. -/
private theorem exists_pos_mulVec_of_isIrreducible_fromBlocks
    (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible) (ht : 0 ≤ t) (ht₀ : t ≠ 0) :
    ∃ i, 0 < (Λ *ᵥ t) i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ht₀
  obtain ⟨i, hi⟩ := exists_pos_apply_of_isIrreducible_inr hΛ j
  exact ⟨i, Finset.sum_pos' (fun k _ ↦ mul_nonneg (by simpa using hΛ.nonneg (.inl i) (.inr k))
    (ht k)) ⟨j, Finset.mem_univ j, mul_pos hi ((ht j).lt_of_ne' hj)⟩⟩

variable [Fintype ι]

/-- The vector on `ι ⊕ κ` with parts `Λ s` and `a • s`: for an eigenvector `s` of `ΛᵀΛ` for
`a ^ 2`, this is an eigenvector of the bipartite adjacency matrix for `a`. -/
private noncomputable def liftVec (Λ : Matrix ι κ ℝ) (a : ℝ) (s : κ → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim (Λ *ᵥ s) (a • s)

private theorem fromBlocks_mulVec_liftVec {a : ℝ} (hβ : Λᵀ *ᵥ (Λ *ᵥ s) = a ^ 2 • s) :
    fromBlocks 0 Λ Λᵀ 0 *ᵥ liftVec Λ a s = a • liftVec Λ a s := by
  ext (i | j) <;> simp [liftVec, fromBlocks_mulVec, mulVec_smul, hβ, sq, mul_assoc]

/-- A positive eigenvector of `ΛᵀΛ` has the squared `ℓ²` operator norm of `Λ` as eigenvalue,
for every entrywise nonnegative `Λ`. -/
theorem eq_l2_opNorm_sq_of_transpose_mulVec_mulVec_eq_smul [DecidableEq κ] [Nonempty κ]
    (hΛ : ∀ i j, 0 ≤ Λ i j) (hs : ∀ j, 0 < s j) (hβ : Λᵀ *ᵥ (Λ *ᵥ s) = β • s) :
    β = ‖Λ‖ ^ 2 := by
  have hS : (Λᵀ * Λ).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self Λ
  have hS₀ : ∀ i j, 0 ≤ (Λᵀ * Λ) i j := fun i j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΛ k i) (hΛ k j)
  have h := hS.l2_opNorm_eq_of_mulVec_eq_smul hS₀ hs (by rwa [← mulVec_mulVec])
  rw [← h, sq, ← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial]

section Norm

variable [DecidableEq κ]

/-- For a connected bipartite graph with `κ` nonempty, `Λ` is nonzero. -/
private theorem l2_opNorm_pos_of_isIrreducible [Nonempty κ]
    (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible) : 0 < ‖Λ‖ := by
  obtain ⟨j⟩ := ‹Nonempty κ›
  obtain ⟨i, hi⟩ := exists_pos_apply_of_isIrreducible_inr hΛ j
  exact norm_pos_iff.2 fun h ↦ hi.ne' (by simp [h])

private theorem liftVec_pos [Nonempty κ] (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible)
    (hs : ∀ j, 0 < s j) (x : ι ⊕ κ) : 0 < liftVec Λ ‖Λ‖ s x := by
  rcases x with i | j
  · exact mulVec_pos_of_isIrreducible_fromBlocks hΛ hs i
  · exact mul_pos (l2_opNorm_pos_of_isIrreducible hΛ) (hs j)

/-- **Existence of Markov weights.** For a connected bipartite graph, `ΛᵀΛ` has an eigenvector
with strictly positive entries for the eigenvalue `‖Λ‖ ^ 2`. -/
theorem exists_transpose_mulVec_mulVec_eq_l2_opNorm_sq_smul
    (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible) :
    ∃ s : κ → ℝ, (∀ j, 0 < s j) ∧ Λᵀ *ᵥ (Λ *ᵥ s) = ‖Λ‖ ^ 2 • s := by
  classical
  cases isEmpty_or_nonempty κ
  · exact ⟨0, isEmptyElim, Subsingleton.elim _ _⟩
  obtain ⟨r, -, v, hv, hBv⟩ := hΛ.exists_mulVec_eq_smul
  -- The Perron root `r` of the bipartite graph is its norm, which is `‖Λ‖`.
  have hr : r = ‖Λ‖ := by
    have hB : (fromBlocks 0 Λ Λᵀ 0).IsHermitian := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        isHermitian_fromBlocks_zero_conjTranspose (A := Λᵀ)
    rw [← hB.l2_opNorm_eq_of_mulVec_eq_smul hΛ.nonneg hv hBv]
    simpa [conjTranspose_eq_transpose_of_trivial] using
      l2_opNorm_fromBlocks_zero_conjTranspose Λᵀ
  rw [← Sum.elim_comp_inl_inr v] at hBv
  have hι : Λ *ᵥ (v ∘ Sum.inr) = r • (v ∘ Sum.inl) :=
    funext fun i ↦ by simpa [fromBlocks_mulVec] using congrFun hBv (.inl i)
  have hκ : Λᵀ *ᵥ (v ∘ Sum.inl) = r • (v ∘ Sum.inr) :=
    funext fun j ↦ by simpa [fromBlocks_mulVec] using congrFun hBv (.inr j)
  refine ⟨v ∘ Sum.inr, fun j ↦ hv _, ?_⟩
  rw [hι, mulVec_smul, hκ, smul_smul, ← hr, sq]

omit [DecidableEq κ] in
/-- **Uniqueness of Markov weights.** For a connected bipartite graph, every nonzero eigenvector of
`ΛᵀΛ` with nonnegative entries, for any eigenvalue, is a positive multiple of any eigenvector with
strictly positive entries. -/
theorem exists_pos_eq_smul_of_transpose_mulVec_mulVec_eq_smul
    (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible) (hs : ∀ j, 0 < s j)
    (hβ : Λᵀ *ᵥ (Λ *ᵥ s) = β • s) (ht : 0 ≤ t) (ht₀ : t ≠ 0)
    (hγ : Λᵀ *ᵥ (Λ *ᵥ t) = γ • t) : ∃ c : ℝ, 0 < c ∧ t = c • s := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 ht₀
  have : Nonempty κ := ⟨j₀⟩
  have hΛ₀ (i : ι) (j : κ) : 0 ≤ Λ i j := by simpa using hΛ.nonneg (.inl i) (.inr j)
  rw [eq_l2_opNorm_sq_of_transpose_mulVec_mulVec_eq_smul hΛ₀ hs hβ] at hβ
  -- The eigenvalue `γ` is nonnegative, so `t` lifts to an eigenvector for `√γ` on `ι ⊕ κ`.
  have hγ₀ : 0 ≤ γ := by
    have h := mulVec_nonneg (A := Λᵀ) (fun j i ↦ hΛ₀ i j) (mulVec_nonneg hΛ₀ ht) j₀
    rw [hγ] at h
    exact nonneg_of_mul_nonneg_left h ((ht j₀).lt_of_ne' hj₀)
  have hγt := fromBlocks_mulVec_liftVec (a := √γ) (by rwa [Real.sq_sqrt hγ₀])
  have hw : 0 ≤ liftVec Λ √γ t := by
    rintro (i | j)
    · exact mulVec_nonneg hΛ₀ ht i
    · exact mul_nonneg (Real.sqrt_nonneg γ) (ht j)
  have hw₀ : liftVec Λ √γ t ≠ 0 := fun h ↦ by
    obtain ⟨i, hi⟩ := exists_pos_mulVec_of_isIrreducible_fromBlocks hΛ ht ht₀
    exact hi.ne' (congrFun h (.inl i))
  have hroot := hΛ.eq_of_mulVec_eq_smul_of_nonneg (liftVec_pos hΛ hs)
    (fromBlocks_mulVec_liftVec hβ) hw hw₀ hγt
  obtain ⟨c, hc, hct⟩ := hΛ.exists_pos_eq_smul_of_mulVec_eq_smul (liftVec_pos hΛ hs)
    (fromBlocks_mulVec_liftVec hβ) hw hw₀ hγt
  refine ⟨c, hc, funext fun j ↦ mul_left_cancel₀ (l2_opNorm_pos_of_isIrreducible hΛ).ne' ?_⟩
  simpa [liftVec, hroot, mul_left_comm c] using congrFun hct (.inr j)

/-- **Normalised Markov weights.** For a connected bipartite graph and a nonzero nonnegative
`b : κ → ℝ`, exactly one eigenvector `s` of `ΛᵀΛ` for `‖Λ‖ ^ 2` has strictly positive entries and
satisfies `b ⬝ᵥ s = 1`. -/
theorem existsUnique_transpose_mulVec_mulVec_eq_l2_opNorm_sq_smul_and_dotProduct_eq_one
    (hΛ : (fromBlocks 0 Λ Λᵀ 0).IsIrreducible) {b : κ → ℝ} (hb : 0 ≤ b) (hb₀ : b ≠ 0) :
    ∃! s : κ → ℝ, (∀ j, 0 < s j) ∧ Λᵀ *ᵥ (Λ *ᵥ s) = ‖Λ‖ ^ 2 • s ∧ b ⬝ᵥ s = 1 := by
  obtain ⟨s, hs, hβ⟩ := exists_transpose_mulVec_mulVec_eq_l2_opNorm_sq_smul hΛ
  have hbs : 0 < b ⬝ᵥ s := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb₀
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hb k) (hs k).le)
      ⟨j, Finset.mem_univ j, mul_pos ((hb j).lt_of_ne' hj) (hs j)⟩
  refine ⟨(b ⬝ᵥ s)⁻¹ • s, ⟨fun j ↦ mul_pos (inv_pos.2 hbs) (hs j), ?_, ?_⟩, ?_⟩
  · rw [mulVec_smul, mulVec_smul, hβ, smul_comm]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hbs.ne']
  · rintro t ⟨ht, hγ, hbt⟩
    obtain ⟨c, -, rfl⟩ := exists_pos_eq_smul_of_transpose_mulVec_mulVec_eq_smul hΛ hs hβ
      (fun j ↦ (ht j).le) (fun h ↦ by simp [h] at hbt) hγ
    rw [dotProduct_smul, smul_eq_mul] at hbt
    rw [eq_inv_of_mul_eq_one_left hbt]

end Norm

end Bipartite

end Matrix
