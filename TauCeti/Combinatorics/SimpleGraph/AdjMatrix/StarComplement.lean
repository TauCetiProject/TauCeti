/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import TauCeti.LinearAlgebra.Matrix.Symmetric.PrincipalMinor

/-!
# Star sets and star complements

A star set for `θ` has as many vertices as the multiplicity of `θ`, and deleting it removes
`θ` from the adjacency spectrum. The induced graph on the remaining vertices is the star
complement. The star-complement identity determines the missing adjacency block from the
star complement and the edges between the two parts. It also determines every coordinate of
a `θ`-eigenvector from its coordinates on the star set.

## References

* D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press, 2010, §5.1.
-/

public section

open Matrix
open scoped Matrix

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The block of the adjacency matrix with rows in `X` and columns in `Y`. -/
def adjBlock (R : Type*) [Zero R] [One R] (X Y : Finset V) : Matrix X Y R :=
  (G.adjMatrix R).submatrix Subtype.val Subtype.val

/-- The entry of an adjacency block is the corresponding entry of the adjacency matrix. -/
@[simp] theorem adjBlock_apply (R : Type*) [Zero R] [One R] {X Y : Finset V}
    (x : X) (y : Y) : G.adjBlock R X Y x y = G.adjMatrix R x y := (rfl)

/-- Transposing an adjacency block exchanges its row and column vertex sets. -/
@[simp] theorem transpose_adjBlock (R : Type*) [Zero R] [One R] (X Y : Finset V) :
    (G.adjBlock R X Y)ᵀ = G.adjBlock R Y X := by
  ext x y
  simpa using (G.isSymm_adjMatrix (α := R)).apply x.val y.val

/-- A principal adjacency block is the adjacency matrix of the induced graph. -/
theorem adjBlock_self (R : Type*) [Zero R] [One R] (X : Finset V) :
    G.adjBlock R X X = (G.induce (X : Set V)).adjMatrix R :=
  G.submatrix_adjMatrix_induce _

variable [Fintype V] [DecidableEq V]

/-- A star set for `θ` has cardinality equal to the adjacency multiplicity of `θ`, and the
induced graph on the complementary vertices has no eigenvalue `θ`. -/
def IsStarSet (θ : ℝ) (X : Finset V) : Prop :=
  X.card = G.adjSpectrum.count θ ∧ θ ∉ (G.induce (↑Xᶜ : Set V)).adjSpectrum

/-- The cardinality and spectral conditions defining a star set. -/
theorem isStarSet_def (θ : ℝ) (X : Finset V) :
    G.IsStarSet θ X ↔
      X.card = G.adjSpectrum.count θ ∧ θ ∉ (G.induce (↑Xᶜ : Set V)).adjSpectrum := (Iff.rfl)

private theorem rank_add_count_adjSpectrum (θ : ℝ) :
    (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).rank + G.adjSpectrum.count θ =
      Fintype.card V := by
  have hker : LinearMap.ker (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).mulVecLin =
      Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin θ := by
    ext v
    simp [LinearMap.mem_ker, sub_eq_zero, eq_comm]
  rw [G.count_adjSpectrum, toLin'_apply', ← hker, ← finrank_range_mulVecLin,
    LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- Reindex the shifted adjacency matrix along the two parts of the vertex set. -/
private theorem exists_submatrix_smul_one_sub_adjMatrix (θ : ℝ) (X : Finset V) :
    ∃ e : X ⊕ ↥Xᶜ ≃ V, (∀ x : X, e (.inl x) = x) ∧ (∀ x : ↥Xᶜ, e (.inr x) = x) ∧
      (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).submatrix e e =
        fromBlocks (θ • 1 - G.adjBlock ℝ X X) (-G.adjBlock ℝ X Xᶜ)
          (-G.adjBlock ℝ Xᶜ X) (θ • 1 - G.adjBlock ℝ Xᶜ Xᶜ) := by
  let e : X ⊕ ↥Xᶜ ≃ V :=
    ((Equiv.refl X).sumCongr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ X))
  have hinl (x : X) : e (.inl x) = x := (rfl)
  have hinr (x : ↥Xᶜ) : e (.inr x) = x := (rfl)
  refine ⟨e, hinl, hinr, ?_⟩
  have hne (x : X) (y : ↥Xᶜ) : (x : V) ≠ y :=
    fun h ↦ (Finset.mem_compl.mp y.property) (h ▸ x.property)
  have hne' (x : ↥Xᶜ) (y : X) : (x : V) ≠ y := (hne y x).symm
  ext (x | x) (y | y) <;>
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      hinl, hinr, Matrix.one_apply, Subtype.ext_iff, hne, hne', adjBlock_apply, ite_false,
      smul_zero, zero_sub, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂]

/-- Every real scalar has a star set. This includes scalars of adjacency multiplicity zero,
for which the star set is empty. -/
theorem exists_isStarSet (θ : ℝ) : ∃ X, G.IsStarSet θ X := by
  let M := θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hM : M.IsSymm := (isSymm_one.smul θ).sub (G.isSymm_adjMatrix (α := ℝ))
  obtain ⟨Y, hY, hdet⟩ := hM.exists_finset_card_eq_rank_and_principalMinor_ne_zero
  rw [principalMinor_def] at hdet
  refine ⟨Yᶜ, (G.isStarSet_def θ Yᶜ).mpr ⟨?_, ?_⟩⟩
  · have hr : M.rank + G.adjSpectrum.count θ = Fintype.card V :=
      G.rank_add_count_adjSpectrum θ
    rw [Finset.card_compl, hY, ← hr, Nat.add_sub_cancel_left]
  · rw [compl_compl, mem_adjSpectrum_iff, ← G.adjBlock_self, spectrum.notMem_iff,
      Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have hshifted : θ • (1 : Matrix Y Y ℝ) - G.adjBlock ℝ Y Y =
        M.submatrix (Subtype.val : Y → V) Subtype.val := by
      rw [← submatrix_one (Subtype.val : Y → V) Subtype.val_injective]
      rfl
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
      θ ∉ spectrum ℝ (G.adjBlock ℝ Xᶜ Xᶜ) ∧
      θ • (1 : Matrix X X ℝ) - G.adjBlock ℝ X X =
        G.adjBlock ℝ X Xᶜ * (θ • 1 - G.adjBlock ℝ Xᶜ Xᶜ)⁻¹ * G.adjBlock ℝ Xᶜ X := by
  let C := θ • (1 : Matrix ↥(Xᶜ) ↥(Xᶜ) ℝ) - G.adjBlock ℝ Xᶜ Xᶜ
  let B := G.adjBlock ℝ X Xᶜ
  let D := G.adjBlock ℝ Xᶜ X
  let A := θ • (1 : Matrix X X ℝ) - G.adjBlock ℝ X X
  rw [isStarSet_def, (G.induce (↑Xᶜ : Set V)).mem_adjSpectrum_iff, ← G.adjBlock_self ℝ Xᶜ,
    and_comm (a := X.card = G.adjSpectrum.count θ)]
  refine and_congr_right fun hC ↦ ?_
  have hu : IsUnit C := by
    simpa only [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] using hC
  have hd := C.isUnit_iff_isUnit_det.mp hu
  have h₁ : C * C⁻¹ * (-D) = -D := by rw [C.mul_nonsing_inv hd, Matrix.one_mul]
  have h₂ : (-B) * C⁻¹ * C = -B := C.nonsing_inv_mul_cancel_right _ hd
  have hblock := rank_fromBlocks_eq_add_rank_sub C h₁ h₂ (D := A)
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, C.rank_of_isUnit hu,
    Fintype.card_coe] at hblock
  obtain ⟨e, -, -, he⟩ := G.exists_submatrix_smul_one_sub_adjMatrix θ X
  have hs := rank_submatrix (θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) e e
  rw [he] at hs
  have hswap : (fromBlocks C (-D) (-B) A).rank = (fromBlocks A (-B) (-D) C).rank := by
    have h : ((fromBlocks A (-B) (-D) C).submatrix Sum.swap Sum.swap).rank =
        (fromBlocks A (-B) (-D) C).rank :=
      (fromBlocks A (-B) (-D) C).rank_submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _)
    simpa only [fromBlocks_submatrix_sum_swap_sum_swap] using h
  have hrank := G.rank_add_count_adjSpectrum θ
  rw [← hs, ← hswap, hblock, ← X.card_add_card_compl] at hrank
  have hz : (A - B * C⁻¹ * D).rank = 0 ↔ A - B * C⁻¹ * D = 0 := by
    rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
      ← Matrix.mulVecLin_zero, Matrix.mulVecLin_inj]
  have hcard : X.card = G.adjSpectrum.count θ ↔ (A - B * C⁻¹ * D).rank = 0 := by omega
  exact hcard.trans (hz.trans sub_eq_zero)

variable {G} in
/-- Over a star set, the coordinates of a `θ`-eigenvector on the complement are obtained by
applying `(θI - C)⁻¹ Bᵀ` to its coordinates on the star set, where `C` is the complementary
adjacency block and `Bᵀ` has rows on the complement and columns on the star set. -/
theorem IsStarSet.mulVec_eq_smul_iff {θ : ℝ} {X : Finset V} (hX : G.IsStarSet θ X) (v : V → ℝ) :
    G.adjMatrix ℝ *ᵥ v = θ • v ↔
      (fun x : ↥Xᶜ ↦ v x) =
        (θ • 1 - G.adjBlock ℝ Xᶜ Xᶜ)⁻¹ *ᵥ (G.adjBlock ℝ Xᶜ X *ᵥ fun x : X ↦ v x) := by
  obtain ⟨hC, hA⟩ := (G.isStarSet_iff θ X).mp hX
  let C := θ • (1 : Matrix ↥Xᶜ ↥Xᶜ ℝ) - G.adjBlock ℝ Xᶜ Xᶜ
  let D := G.adjBlock ℝ Xᶜ X
  let B := G.adjBlock ℝ X Xᶜ
  let u : X → ℝ := fun x ↦ v x
  let w : ↥Xᶜ → ℝ := fun x ↦ v x
  have hu : IsUnit C := by
    simpa only [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] using hC
  have hd := C.isUnit_iff_isUnit_det.mp hu
  obtain ⟨e, hinl, hinr, he⟩ := G.exists_submatrix_smul_one_sub_adjMatrix θ X
  let M := θ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have hshift : M *ᵥ v = 0 ↔ G.adjMatrix ℝ *ᵥ v = θ • v := by
    simp [M, sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm]
  have hcoordinates : M.submatrix e e *ᵥ (v ∘ e) = 0 ↔ M *ᵥ v = 0 := by
    rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    constructor
    · intro h
      funext i
      simpa using congrFun h (e.symm i)
    · intro h
      rw [h]
      rfl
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
      w = C⁻¹ *ᵥ C *ᵥ w := by rw [mulVec_mulVec, C.nonsing_inv_mul hd, one_mulVec]
      _ = C⁻¹ *ᵥ D *ᵥ u := by rw [hw]
  · intro h
    have hw : w = C⁻¹ *ᵥ D *ᵥ u := h
    have hl : (B * C⁻¹ * D) *ᵥ u + (-B) *ᵥ w = 0 := by
      rw [hw, neg_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, add_neg_cancel]
    have hr : (-D) *ᵥ u + C *ᵥ w = 0 := by
      simp only [hw, neg_mulVec, mulVec_mulVec, C.mul_nonsing_inv_cancel_left _ hd, neg_add_cancel]
    rw [hl, hr]
    funext i
    cases i <;> rfl

/-- **Reconstruction from a star complement.** Two graphs with a common star set for `θ`
are equal if they agree on the complementary vertices and on all edges crossing the cut. -/
theorem eq_of_isStarSet {H : SimpleGraph V} [DecidableRel H.Adj] {θ : ℝ}
    {X : Finset V} (hG : G.IsStarSet θ X) (hH : H.IsStarSet θ X)
    (hC : ∀ x y, x ∉ X → y ∉ X → (G.Adj x y ↔ H.Adj x y))
    (hB : ∀ x y, x ∈ X → y ∉ X → (G.Adj x y ↔ H.Adj x y)) : G = H := by
  have hC' : G.adjBlock ℝ Xᶜ Xᶜ = H.adjBlock ℝ Xᶜ Xᶜ := by
    ext x y
    simp [adjMatrix_apply, hC x y (Finset.mem_compl.mp x.property)
      (Finset.mem_compl.mp y.property)]
  have hB' : G.adjBlock ℝ X Xᶜ = H.adjBlock ℝ X Xᶜ := by
    ext x y
    simp [adjMatrix_apply, hB x y x.property (Finset.mem_compl.mp y.property)]
  have hD' : G.adjBlock ℝ Xᶜ X = H.adjBlock ℝ Xᶜ X := by
    simpa using congrArg Matrix.transpose hB'
  have hshift : θ • (1 : Matrix X X ℝ) - G.adjBlock ℝ X X =
      θ • (1 : Matrix X X ℝ) - H.adjBlock ℝ X X := by
    rw [((G.isStarSet_iff θ X).mp hG).2, ((H.isStarSet_iff θ X).mp hH).2, hC', hB', hD']
  have hA' : G.adjBlock ℝ X X = H.adjBlock ℝ X X := sub_right_injective hshift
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
