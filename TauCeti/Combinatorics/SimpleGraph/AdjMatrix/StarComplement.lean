/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Algebra.Algebra.Spectrum
import TauCeti.LinearAlgebra.Matrix.Block.ToBlock
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import TauCeti.LinearAlgebra.Matrix.Symmetric.PrincipalMinor

/-!
# Star sets and star complements

A star set for `θ` has as many vertices as the multiplicity of `θ`, and deleting it removes
`θ` from the adjacency spectrum. The induced graph on the remaining vertices is the star
complement. The star-complement identity determines the missing adjacency block from the
star complement and the edges between the two parts. It also determines every coordinate of
a `θ`-eigenvector from its coordinates on the star set.

## Provenance

The formalization is due to Vilin97, in
[TauCetiProject/TauCeti#58416](https://github.com/TauCetiProject/TauCeti/pull/58416): the
definition of a star set and the theorems of this file with their proofs, and the supporting
results that now live in more general files. These are the principal-minor theorem
`Matrix.IsSymm.exists_finset_card_eq_rank_and_principalMinor_ne_zero`
(`TauCeti/LinearAlgebra/Matrix/Symmetric/PrincipalMinor.lean`), the block decomposition
`Matrix.exists_submatrix_smul_one_sub`
(`TauCeti/LinearAlgebra/Matrix/Block/ToBlock.lean`), and the nullity form
`SimpleGraph.count_adjSpectrum_eq_card_sub_rank` of the eigenvalue multiplicity
(`TauCeti/Combinatorics/SimpleGraph/Spectrum.lean`).

## References

* D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press, 2010, §5.1.
-/

public section

open Matrix
open scoped Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A star set for `θ` has cardinality equal to the adjacency multiplicity of `θ`, and the
induced graph on the complementary vertices has no eigenvalue `θ`. -/
def IsStarSet (θ : ℝ) (X : Finset V) : Prop :=
  X.card = G.adjSpectrum.count θ ∧ θ ∉ (G.induce (↑Xᶜ : Set V)).adjSpectrum

/-- The cardinality and spectral conditions defining a star set. -/
theorem isStarSet_def (θ : ℝ) (X : Finset V) :
    G.IsStarSet θ X ↔
      X.card = G.adjSpectrum.count θ ∧ θ ∉ (G.induce (↑Xᶜ : Set V)).adjSpectrum := (Iff.rfl)

/-- Every real scalar has a star set. This includes scalars of adjacency multiplicity zero,
for which the star set is empty. -/
theorem exists_isStarSet (θ : ℝ) : ∃ X, G.IsStarSet θ X := by
  let M := θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hM : M.IsSymm := (isSymm_one.smul θ).sub (G.isSymm_adjMatrix (α := ℝ))
  obtain ⟨Y, hY, hdet⟩ := hM.exists_finset_card_eq_rank_and_principalMinor_ne_zero
  rw [principalMinor_def] at hdet
  refine ⟨Yᶜ, (G.isStarSet_def θ Yᶜ).mpr ⟨?_, ?_⟩⟩
  · have hr : G.adjSpectrum.count θ = Fintype.card V - M.rank :=
      G.count_adjSpectrum_eq_card_sub_rank θ
    rw [Finset.card_compl, hY, hr]
  · rw [compl_compl, mem_adjSpectrum_iff, ← G.toBlock_adjMatrix_eq_induce Y,
      spectrum.notMem_iff_isUnit_smul_one_sub, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hshifted : θ • (1 : Matrix Y Y ℝ) - (G.adjMatrix ℝ).toBlock (· ∈ Y) (· ∈ Y) =
        M.submatrix (Subtype.val : Y → V) Subtype.val := by
      rw [toBlock_def]
      simp only [M, submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply,
        submatrix_one _ Subtype.val_injective]
    rwa [hshifted]

/-- The empty set is a star set precisely when the scalar is absent from the adjacency spectrum. -/
@[simp] theorem isStarSet_empty_iff (θ : ℝ) :
    G.IsStarSet θ ∅ ↔ θ ∉ G.adjSpectrum := by
  constructor
  · intro h
    apply Multiset.count_eq_zero.mp
    simpa only [Finset.card_empty] using ((G.isStarSet_def θ ∅).mp h).1.symm
  · intro h
    obtain ⟨X, hX⟩ := G.exists_isStarSet θ
    have hcard := ((G.isStarSet_def θ X).mp hX).1
    rw [Multiset.count_eq_zero.mpr h, Finset.card_eq_zero] at hcard
    exact hcard ▸ hX

/-- **The star-complement identity.** Write `A_X` for the adjacency block on `X`, `C` for
the block on its complement and `B` for the block with rows in `X` and columns outside `X`.
Then `X` is a star set for `θ` exactly when `θ` is absent from the spectrum of `C` and
`θI - A_X = B (θI - C)⁻¹ Bᵀ`. -/
theorem isStarSet_iff (θ : ℝ) (X : Finset V) :
    G.IsStarSet θ X ↔
      θ ∉ spectrum ℝ ((G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ Xᶜ)) ∧
      θ • (1 : Matrix X X ℝ) - (G.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ X) =
        (G.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ Xᶜ) *
          (θ • 1 - (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ Xᶜ))⁻¹ *
          (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ X) := by
  let C := θ • (1 : Matrix ↥(Xᶜ) ↥(Xᶜ) ℝ) - (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ Xᶜ)
  let B := (G.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ Xᶜ)
  let D := (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ X)
  let A := θ • (1 : Matrix X X ℝ) - (G.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ X)
  rw [isStarSet_def, (G.induce (↑Xᶜ : Set V)).mem_adjSpectrum_iff,
    ← G.toBlock_adjMatrix_eq_induce Xᶜ,
    and_comm (a := X.card = G.adjSpectrum.count θ)]
  refine and_congr_right fun hC ↦ ?_
  have hu : IsUnit C := spectrum.notMem_iff_isUnit_smul_one_sub.mp hC
  have hd := C.isUnit_iff_isUnit_det.mp hu
  have h₁ : C * C⁻¹ * (-D) = -D := by rw [C.mul_nonsing_inv hd, Matrix.one_mul]
  have h₂ : (-B) * C⁻¹ * C = -B := C.nonsing_inv_mul_cancel_right _ hd
  have hblock := rank_fromBlocks_eq_add_rank_sub C h₁ h₂ (D := A)
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, C.rank_of_isUnit hu,
    Fintype.card_coe] at hblock
  -- Decompose along `Xᶜ`, so that the invertible block `C` comes first.
  have hdec := exists_submatrix_smul_one_sub θ (G.adjMatrix ℝ) Xᶜ
  rw [compl_compl] at hdec
  obtain ⟨e, -, -, he⟩ := hdec
  have hs := rank_submatrix (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) e e
  rw [he] at hs
  have hrank : (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank +
      G.adjSpectrum.count θ = Fintype.card V := by
    have h := G.count_adjSpectrum_eq_card_sub_rank θ
    have h2 := Matrix.rank_le_card_width (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ)
    omega
  rw [← hs, hblock, ← X.card_add_card_compl] at hrank
  have hcard : X.card = G.adjSpectrum.count θ ↔ (A - B * C⁻¹ * D).rank = 0 := by omega
  exact hcard.trans (rank_eq_zero_iff.trans sub_eq_zero)

variable {G} in
/-- Over a star set, the coordinates of a `θ`-eigenvector on the complement are obtained by
applying `(θI - C)⁻¹ Bᵀ` to its coordinates on the star set, where `C` is the complementary
adjacency block and `Bᵀ` has rows on the complement and columns on the star set. -/
theorem IsStarSet.mulVec_eq_smul_iff {θ : ℝ} {X : Finset V} (hX : G.IsStarSet θ X) (v : V → ℝ) :
    G.adjMatrix ℝ *ᵥ v = θ • v ↔
      (fun x : ↥Xᶜ ↦ v x) =
        (θ • 1 - (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ Xᶜ))⁻¹ *ᵥ
          ((G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ X) *ᵥ fun x : X ↦ v x) := by
  obtain ⟨hC, hA⟩ := (G.isStarSet_iff θ X).mp hX
  let C := θ • (1 : Matrix ↥Xᶜ ↥Xᶜ ℝ) - (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ Xᶜ)
  let D := (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ X)
  let B := (G.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ Xᶜ)
  let u : X → ℝ := fun x ↦ v x
  let w : ↥Xᶜ → ℝ := fun x ↦ v x
  have hd := C.isUnit_iff_isUnit_det.mp (spectrum.notMem_iff_isUnit_smul_one_sub.mp hC)
  obtain ⟨e, hinl, hinr, he⟩ := exists_submatrix_smul_one_sub θ (G.adjMatrix ℝ) X
  let M := θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hshift : M *ᵥ v = 0 ↔ G.adjMatrix ℝ *ᵥ v = θ • v := by
    simpa only [M, smul_one_eq_diagonal] using
      diagonal_const_sub_mulVec_eq_zero_iff (G.adjMatrix ℝ) θ v
  have hcoordinates : M.submatrix e e *ᵥ (v ∘ e) = 0 ↔ M *ᵥ v = 0 := by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    simpa only [Pi.zero_comp] using e.surjective.right_cancellable (g₁ := M *ᵥ v) (g₂ := 0)
  rw [← hshift, ← hcoordinates, he, fromBlocks_mulVec]
  have hleft : (v ∘ e) ∘ Sum.inl = u := funext fun x ↦ congrArg v (hinl x)
  have hright : (v ∘ e) ∘ Sum.inr = w := funext fun x ↦ congrArg v (hinr x)
  rw [hleft, hright, hA]
  constructor
  · intro h
    have hw : C *ᵥ w = D *ᵥ u := by
      funext i
      simpa [C, D, neg_mulVec, neg_add_eq_sub, sub_eq_zero] using congrFun h (Sum.inr i)
    calc
      w = C⁻¹ *ᵥ C *ᵥ w := (nonsing_inv_mulVec_mulVec hd w).symm
      _ = C⁻¹ *ᵥ D *ᵥ u := by rw [hw]
  · intro h
    have hw : w = C⁻¹ *ᵥ D *ᵥ u := h
    have hl : (B * C⁻¹ * D) *ᵥ u + (-B) *ᵥ w = 0 := by
      rw [hw, neg_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, add_neg_cancel]
    have hr : (-D) *ᵥ u + C *ᵥ w = 0 := by
      rw [hw, mulVec_nonsing_inv_mulVec hd, neg_mulVec, neg_add_cancel]
    rw [hl, hr, Sum.elim_zero_zero]

/-- **Reconstruction from a star complement.** Two graphs with a common star set for `θ`
are equal if they agree on the complementary vertices and on all edges crossing the cut. -/
theorem eq_of_isStarSet {H : SimpleGraph V} [DecidableRel H.Adj] {θ : ℝ}
    {X : Finset V} (hG : G.IsStarSet θ X) (hH : H.IsStarSet θ X)
    (hC : ∀ x y, x ∉ X → y ∉ X → (G.Adj x y ↔ H.Adj x y))
    (hB : ∀ x y, x ∈ X → y ∉ X → (G.Adj x y ↔ H.Adj x y)) : G = H := by
  have hC' : (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ Xᶜ) =
      (H.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ Xᶜ) := by
    ext x y
    simp [adjMatrix_apply, hC x y (Finset.mem_compl.mp x.property)
      (Finset.mem_compl.mp y.property)]
  have hB' : (G.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ Xᶜ) =
      (H.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ Xᶜ) := by
    ext x y
    simp [adjMatrix_apply, hB x y x.property (Finset.mem_compl.mp y.property)]
  have hD' : (G.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ X) =
      (H.adjMatrix ℝ).toBlock (· ∈ Xᶜ) (· ∈ X) := by
    ext x y
    have hBxy : G.adjMatrix ℝ y x = H.adjMatrix ℝ y x := by
      simpa only [toBlock_apply] using congrFun₂ hB' y x
    rw [toBlock_apply, toBlock_apply]
    exact ((G.isSymm_adjMatrix (α := ℝ)).apply (y : V) (x : V)).trans
      (hBxy.trans ((H.isSymm_adjMatrix (α := ℝ)).apply (x : V) (y : V)))
  have hshift : θ • (1 : Matrix X X ℝ) - (G.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ X) =
      θ • (1 : Matrix X X ℝ) - (H.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ X) := by
    rw [((G.isStarSet_iff θ X).mp hG).2, ((H.isStarSet_iff θ X).mp hH).2, hC', hB', hD']
  have hA' : (G.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ X) =
      (H.adjMatrix ℝ).toBlock (· ∈ X) (· ∈ X) := sub_right_injective hshift
  ext x y
  by_cases hx : x ∈ X
  · by_cases hy : y ∈ X
    · have h := congrArg (· = (1 : ℝ)) (congrFun₂ hA' ⟨x, hx⟩ ⟨y, hy⟩)
      simpa [adjMatrix_apply] using h
    · exact hB x y hx hy
  · by_cases hy : y ∈ X
    · simpa only [adj_comm (v := x)] using hB y x hy hx
    · exact hC x y hx hy

end SimpleGraph
