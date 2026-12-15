/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import TauCeti.LinearAlgebra.Matrix.Symmetric.PrincipalRank

/-!
# Star sets and star complements

Let `G` be a finite simple graph with real adjacency matrix `A`, and let `θ` be a real number of
multiplicity `k` in the adjacency spectrum. A set `X` of vertices is a *star set* for `θ` if
`|X| = k` and `θ` is not an eigenvalue of the induced graph `G - X` on the complement of `X`,
the *star complement*. Write `A_X` for the principal block of `A` on `X`, `B` for the block with
rows in `X` and columns in `Xᶜ`, and `C` for the principal block on `Xᶜ`.

When `θ I - C` is invertible, `θ I - A` has rank `|Xᶜ|` plus the rank of the Schur complement
`θ I - A_X - B (θ I - C)⁻¹ Bᵀ`, by Guttman's rank formula; since the multiplicity of `θ` is the
nullity of `θ I - A`, `X` is a star set exactly when this Schur complement vanishes. Then a
`θ`-eigenvector is determined by its restriction `x` to `X`, which is arbitrary, and its
restriction to `Xᶜ` is `(θ I - C)⁻¹ Bᵀ x`; in particular the graph is determined by its star
complement and by the edges between `X` and `Xᶜ`. Star sets exist for every `θ`: `θ I - A` is
symmetric, so it has a nonsingular principal submatrix whose order is its rank, and the
complement of its index set is a star set.

## Main definitions

* `SimpleGraph.adjBlock`: the block of the real adjacency matrix with rows in `X` and columns in
  `Y`.
* `SimpleGraph.IsStarSet`: `X` is a star set for `θ`.

## Main results

* `SimpleGraph.isStarSet_iff`: the star-complement identity; `X` is a star set for `θ` if and only
  if `θ` is not an eigenvalue of `C` and `θ I - A_X = B (θ I - C)⁻¹ Bᵀ`.
* `SimpleGraph.IsStarSet.mulVec_eq_smul_iff`: the `θ`-eigenvectors over a star set.
* `SimpleGraph.adj_eq_of_isStarSet`: the reconstruction theorem; two graphs with a common star set
  for `θ`, the same star complement and the same edges between the star set and its complement
  are equal.
* `SimpleGraph.exists_isStarSet`: every real number has a star set.
* `SimpleGraph.isStarSet_empty_iff`: the empty set is a star set for `θ` exactly when `θ` is not
  an adjacency eigenvalue.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  London Mathematical Society Student Texts 75, Cambridge University Press (2010), §5.1,
  Proposition 5.1.1 and Theorem 5.1.7, pp. 136–141.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The block of the real adjacency matrix of `G` with rows indexed by `X` and columns indexed by
`Y`. -/
noncomputable def adjBlock (X Y : Finset V) : Matrix X Y ℝ :=
  (G.adjMatrix ℝ).submatrix (↑) (↑)

@[simp]
theorem adjBlock_apply (X Y : Finset V) (x : X) (y : Y) :
    G.adjBlock X Y x y = G.adjMatrix ℝ x y := (rfl)

@[simp]
theorem transpose_adjBlock (X Y : Finset V) : (G.adjBlock X Y)ᵀ = G.adjBlock Y X := by
  ext x y
  simp [G.adj_comm]

variable [Fintype V] [DecidableEq V]

/-- `X` is a **star set** for `θ` if its size is the multiplicity of `θ` in the adjacency
spectrum and `θ` is not an adjacency eigenvalue of the graph induced on the complement of `X`,
the **star complement**. -/
def IsStarSet (θ : ℝ) (X : Finset V) : Prop :=
  #X = G.adjSpectrum.count θ ∧ θ ∉ (G.induce (↑Xᶜ : Set V)).adjSpectrum

theorem isStarSet_def (θ : ℝ) (X : Finset V) :
    G.IsStarSet θ X ↔ #X = G.adjSpectrum.count θ ∧ θ ∉ (G.induce (↑Xᶜ : Set V)).adjSpectrum :=
  Iff.rfl

omit [Fintype V] in
/-- An adjacency eigenvalue of an induced subgraph is a real eigenvalue of the corresponding
principal block of the adjacency matrix. -/
theorem mem_adjSpectrum_induce_iff (S : Finset V) {θ : ℝ} :
    θ ∈ (G.induce (S : Set V)).adjSpectrum ↔ θ ∈ spectrum ℝ (G.adjBlock S S) := by
  rw [mem_adjSpectrum_iff, ← submatrix_adjMatrix_induce]
  -- both sides are the spectrum of the same submatrix: the subtypes of `(S : Set V)` and of `S`
  -- have the same membership predicate, `Finset.mem_coe` being `Iff.rfl`
  rfl

section Blocks

variable {G}

/-- A real number is not an eigenvalue of a square matrix exactly when `θ I - C` has unit
determinant. -/
private theorem notMem_spectrum_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℝ}
    {θ : ℝ} : θ ∉ spectrum ℝ C ↔ IsUnit (θ • (1 : Matrix ι ι ℝ) - C).det := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det]

/-- The vertex type split into the complement of `X` and `X`. -/
private noncomputable def blockEquiv (X : Finset V) : (↥Xᶜ ⊕ ↥X) ≃ V :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun _ ↦ by simp)).trans
    (Equiv.sumCompl (· ∈ Xᶜ))

@[simp]
private theorem blockEquiv_inl (X : Finset V) (x : ↥Xᶜ) : blockEquiv X (Sum.inl x) = x := (rfl)

@[simp]
private theorem blockEquiv_inr (X : Finset V) (x : X) : blockEquiv X (Sum.inr x) = x := (rfl)

/-- `θ I - A` in block form for the splitting of the vertices into `Xᶜ` and `X`. -/
private theorem submatrix_blockEquiv (θ : ℝ) (X : Finset V) :
    (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).submatrix (blockEquiv X) (blockEquiv X) =
      fromBlocks (θ • 1 - G.adjBlock Xᶜ Xᶜ) (-G.adjBlock Xᶜ X) (-G.adjBlock X Xᶜ)
        (θ • 1 - G.adjBlock X X) := by
  have hne (x : ↥Xᶜ) (y : ↥X) : (x : V) ≠ y := fun h ↦ mem_compl.1 x.property (h ▸ y.property)
  ext (i | i) (j | j)
  · simp [Matrix.one_apply]
  · simp [hne]
  · simp [(hne _ _).symm]
  · simp [Matrix.one_apply]

/-- **Guttman's rank formula for `θ I - A`.** If `θ` is not an eigenvalue of the block `C` of the
complement of `X`, the rank of `θ I - A` is `|Xᶜ|` plus the rank of the Schur complement
`θ I - A_X - B (θ I - C)⁻¹ Bᵀ`. -/
private theorem rank_smul_one_sub_adjMatrix {θ : ℝ} {X : Finset V}
    (hC : IsUnit (θ • (1 : Matrix ↥Xᶜ ↥Xᶜ ℝ) - G.adjBlock Xᶜ Xᶜ).det) :
    (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank = #Xᶜ +
      (θ • 1 - G.adjBlock X X -
        G.adjBlock X Xᶜ * (θ • 1 - G.adjBlock Xᶜ Xᶜ)⁻¹ * G.adjBlock Xᶜ X).rank := by
  rw [← rank_submatrix _ (blockEquiv X) (blockEquiv X), submatrix_blockEquiv,
    rank_fromBlocks_eq_add_rank_sub _ (G := (θ • 1 - G.adjBlock Xᶜ Xᶜ)⁻¹)
      (by rw [mul_nonsing_inv _ hC, Matrix.one_mul])
      (by rw [Matrix.mul_assoc, nonsing_inv_mul _ hC, Matrix.mul_one]),
    rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 hC), Fintype.card_coe]
  simp [Matrix.neg_mul, Matrix.mul_neg]

/-- `θ I - A` acting on `v`, in block form: `(θ I - A) v = 0` exactly when
`(θ I - C) y = Bᵀ x` and `(θ I - A_X) x = B y`, where `x` and `y` are the restrictions of `v` to
`X` and to `Xᶜ`. -/
private theorem mulVec_eq_smul_iff_blocks {θ : ℝ} {X : Finset V} (v : V → ℝ) :
    G.adjMatrix ℝ *ᵥ v = θ • v ↔
      (θ • 1 - G.adjBlock Xᶜ Xᶜ) *ᵥ (fun x : ↥Xᶜ ↦ v x) =
          G.adjBlock Xᶜ X *ᵥ (fun x : X ↦ v x) ∧
        (θ • 1 - G.adjBlock X X) *ᵥ (fun x : X ↦ v x) =
          G.adjBlock X Xᶜ *ᵥ (fun x : ↥Xᶜ ↦ v x) := by
  have h := submatrix_mulVec_equiv (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) (v ∘ blockEquiv X)
    (blockEquiv X) (blockEquiv X)
  rw [submatrix_blockEquiv, fromBlocks_mulVec] at h
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at h
  have hv : G.adjMatrix ℝ *ᵥ v = θ • v ↔ (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]
  have hz {f : V → ℝ} : f = 0 ↔ f ∘ blockEquiv X = 0 :=
    ⟨fun hf ↦ by rw [hf]; rfl, fun hf ↦ funext fun x ↦ by
      obtain ⟨y, rfl⟩ := (blockEquiv X).surjective x; exact congrFun hf y⟩
  rw [hv, hz, ← h]
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply,
    neg_mulVec, Pi.zero_apply, add_neg_eq_zero, neg_add_eq_zero]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ eq_comm)

end Blocks

/-- The multiplicity of `θ` in the adjacency spectrum is the nullity of `θ I - A`. -/
private theorem count_adjSpectrum_eq_card_sub_rank (θ : ℝ) :
    G.adjSpectrum.count θ = Fintype.card V - (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank := by
  have h : Module.End.eigenspace (toLin' (G.adjMatrix ℝ)) θ =
      LinearMap.ker (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVecLin := by
    ext v
    simp [sub_eq_zero, eq_comm]
  rw [count_adjSpectrum, h, finrank_ker_mulVecLin]

/-- **The star-complement identity.** With `A_X`, `B = adjBlock X Xᶜ` and `C = adjBlock Xᶜ Xᶜ` the
blocks of the adjacency matrix, `X` is a star set for `θ` if and only if `θ` is not an eigenvalue
of `C` and `θ I - A_X = B (θ I - C)⁻¹ Bᵀ`. -/
theorem isStarSet_iff (θ : ℝ) (X : Finset V) :
    G.IsStarSet θ X ↔
      θ ∉ spectrum ℝ (G.adjBlock Xᶜ Xᶜ) ∧
        θ • (1 : Matrix X X ℝ) - G.adjBlock X X =
          G.adjBlock X Xᶜ * (θ • (1 : Matrix ↥Xᶜ ↥Xᶜ ℝ) - G.adjBlock Xᶜ Xᶜ)⁻¹ *
            G.adjBlock Xᶜ X := by
  rw [isStarSet_def, mem_adjSpectrum_induce_iff, count_adjSpectrum_eq_card_sub_rank, and_comm]
  refine and_congr_right fun hC ↦ ?_
  have hS := (θ • (1 : Matrix X X ℝ) - G.adjBlock X X -
    G.adjBlock X Xᶜ * (θ • (1 : Matrix ↥Xᶜ ↥Xᶜ ℝ) - G.adjBlock Xᶜ Xᶜ)⁻¹ *
      G.adjBlock Xᶜ X).rank_le_card_width
  rw [Fintype.card_coe] at hS
  rw [rank_smul_one_sub_adjMatrix (notMem_spectrum_iff.1 hC), ← card_add_card_compl X,
    ← sub_eq_zero (a := θ • 1 - G.adjBlock X X), ← Matrix.rank_eq_zero_iff]
  omega

variable {G}

/-- **The eigenspace over a star set.** If `X` is a star set for `θ`, a vector `v` is a
`θ`-eigenvector of the adjacency matrix exactly when its restriction to `Xᶜ` is `(θ I - C)⁻¹ Bᵀ`
applied to its restriction to `X`; the restriction to `X` is arbitrary. -/
theorem IsStarSet.mulVec_eq_smul_iff {θ : ℝ} {X : Finset V} (hX : G.IsStarSet θ X)
    (v : V → ℝ) :
    G.adjMatrix ℝ *ᵥ v = θ • v ↔
      (fun x : ↥Xᶜ ↦ v x) =
        (θ • (1 : Matrix ↥Xᶜ ↥Xᶜ ℝ) - G.adjBlock Xᶜ Xᶜ)⁻¹ *ᵥ
          (G.adjBlock Xᶜ X *ᵥ fun x : X ↦ v x) := by
  obtain ⟨hC, hid⟩ := (isStarSet_iff G θ X).1 hX
  have hQ := notMem_spectrum_iff.1 hC
  rw [mulVec_eq_smul_iff_blocks (X := X)]
  constructor
  · rintro ⟨h, -⟩
    rw [← h, mulVec_mulVec, nonsing_inv_mul _ hQ, one_mulVec]
  · intro h
    refine ⟨by rw [h, mulVec_mulVec, mul_nonsing_inv _ hQ, one_mulVec], ?_⟩
    rw [hid, h]
    simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- **The reconstruction theorem.** Two graphs on `V` with a common star set `X` for `θ`, the same
edges inside the star complement `Xᶜ` and the same edges between `X` and `Xᶜ` are equal: the
edges inside `X` are determined by the star-complement identity. -/
theorem adj_eq_of_isStarSet {G' : SimpleGraph V} [DecidableRel G'.Adj] {θ : ℝ}
    {X : Finset V} (hG : G.IsStarSet θ X) (hG' : G'.IsStarSet θ X)
    (hC : ∀ x y, x ∉ X → y ∉ X → (G.Adj x y ↔ G'.Adj x y))
    (hB : ∀ x y, x ∈ X → y ∉ X → (G.Adj x y ↔ G'.Adj x y)) : G = G' := by
  have hCb : G.adjBlock Xᶜ Xᶜ = G'.adjBlock Xᶜ Xᶜ := by
    ext x y
    simp [hC x y (mem_compl.1 x.property) (mem_compl.1 y.property)]
  have hBb : G.adjBlock X Xᶜ = G'.adjBlock X Xᶜ := by
    ext x y
    simp [hB x y x.property (mem_compl.1 y.property)]
  have hBt : G.adjBlock Xᶜ X = G'.adjBlock Xᶜ X := by
    rw [← transpose_adjBlock, hBb, transpose_adjBlock]
  have hA : G.adjBlock X X = G'.adjBlock X X := by
    have h := ((G.isStarSet_iff θ X).1 hG).2
    rw [hCb, hBb, hBt, ← ((G'.isStarSet_iff θ X).1 hG').2] at h
    exact sub_right_injective h
  ext x y
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
  · have h := congrFun₂ hA ⟨x, hx⟩ ⟨y, hy⟩
    by_cases hxy : G.Adj x y <;> by_cases hxy' : G'.Adj x y <;> simp_all
  · exact hB x y hx hy
  · rw [G.adj_comm, G'.adj_comm]
    exact hB y x hy hx
  · exact hC x y hx hy

variable (G) in
/-- **Star sets exist.** Every real number `θ` has a star set: the complement of the index set of
a nonsingular principal submatrix of `θ I - A` whose order is the rank of `θ I - A`. -/
theorem exists_isStarSet (θ : ℝ) : ∃ X, G.IsStarSet θ X := by
  have hM : (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).IsSymm :=
    (isSymm_one.smul θ).sub G.isSymm_adjMatrix
  obtain ⟨Y, hY, hdet⟩ := hM.exists_card_eq_rank_isUnit_det_submatrix
  refine ⟨Yᶜ, ?_, ?_⟩
  · rw [count_adjSpectrum_eq_card_sub_rank, ← hY, card_compl]
  · rw [compl_compl, mem_adjSpectrum_induce_iff, notMem_spectrum_iff]
    convert hdet using 2
    ext x y
    simp [Matrix.one_apply]

variable (G) in
/-- The empty set is a star set for `θ` exactly when `θ` is not an adjacency eigenvalue. -/
theorem isStarSet_empty_iff {θ : ℝ} : G.IsStarSet θ ∅ ↔ θ ∉ G.adjSpectrum := by
  -- the star complement of `∅` is a copy of `G`
  let e : G.induce (↑(∅ᶜ : Finset V) : Set V) ≃g G :=
    { toEquiv := Equiv.subtypeUnivEquiv fun x ↦ by simp
      map_rel_iff' := Iff.rfl }
  rw [isStarSet_def, e.adjSpectrum_eq, card_empty, eq_comm, Multiset.count_eq_zero, and_self]

/-- A star set for `θ` is empty exactly when `θ` is not an adjacency eigenvalue. -/
theorem IsStarSet.eq_empty_iff {θ : ℝ} {X : Finset V} (hX : G.IsStarSet θ X) :
    X = ∅ ↔ θ ∉ G.adjSpectrum := by
  rw [← card_eq_zero, hX.1, Multiset.count_eq_zero]

end SimpleGraph
