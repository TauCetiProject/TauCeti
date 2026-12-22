/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.HyperbolicBasis

/-!
# The free orthonormal vectors of a hyperbolic basis

Let `F` be a hyperbolic basis (`TauCeti.HyperbolicBasis`) of the middle block of a split form
`splitGram ϱ T`, with `m` pairs after the first and an orthonormal part indexed by `ι`. A quadric in
the coordinates of `F` is solved in blocks of `p = 2 m + 2` orthonormal vectors
(`TauCeti.hyperbolicBlockRank`). Two such blocks are set aside, and the remaining `#ι - 2 p`
orthonormal vectors, the **free** ones, span a space `X'`. The matrix `F.freeVectors ϱ` with these
vectors as columns embeds `A^{#ι - 2p}` into the space of the split form. It is isometric for the
standard form, and its image is orthogonal to every hyperbolic pair `e_a`, `e*_a` of the split form.

If `#ι < 2 p` there is no free vector, and `X'` is `0`.

## Main definitions

* `TauCeti.hyperbolicBlockRank`: the rank `2 m + 2` of a block.
* `TauCeti.FreeIndex`, `TauCeti.freeIndexEmbedding`: the indices of the free vectors, as a type and
  inside `ι`.
* `TauCeti.HyperbolicBasis.freeVectors`: the matrix whose columns are the free vectors.

## Main results

* `TauCeti.HyperbolicBasis.gram_freeVectors`: the free vectors are orthonormal.
* `TauCeti.HyperbolicBasis.star_freeVectors_mulVec_dotProduct`: the product of a vector of `X'` with
  a vector `y` is the standard product of its coordinates with those of `y` along the free vectors.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6, file
`src/New/Spanning/Frames/Levels.lean`, declarations `New.Floors.PlaceData.blockRank`,
`New.Floors.PlaceData.FreeIndex`, `New.Floors.PlaceData.freeIndex` and
`New.Floors.PlaceData.orthonormalPart`. There they belong to a place datum; here they depend only
on the hyperbolic basis.
-/

public section

open Matrix

namespace TauCeti

/-- The rank `2 m + 2` of a block of orthonormal vectors in which a quadric is solved, for a
hyperbolic basis with `m + 1` hyperbolic pairs. -/
def hyperbolicBlockRank (m : ℕ) : ℕ := 2 * m + 2

theorem hyperbolicBlockRank_eq (m : ℕ) : hyperbolicBlockRank m = 2 * m + 2 := (rfl)

/-- The indices of the free orthonormal vectors, those left when two blocks of
`hyperbolicBlockRank m` vectors are set aside. -/
abbrev FreeIndex (ι : Type*) [Fintype ι] (m : ℕ) : Type :=
  Fin (Fintype.card ι - 2 * hyperbolicBlockRank m)

/-- The free indices inside `ι`: the first `#ι - 2 p` elements in a fixed numbering of `ι`, for
`p = hyperbolicBlockRank m`. -/
noncomputable def freeIndexEmbedding (ι : Type*) [Fintype ι] (m : ℕ) : FreeIndex ι m ↪ ι :=
  (Fin.castLEEmb (Nat.sub_le _ _)).trans (Fintype.equivFin ι).symm.toEmbedding

namespace HyperbolicBasis

variable {A μ ι : Type*} [CommRing A] [StarRing A] [Fintype μ] [Fintype ι] [DecidableEq ι]
  {T : Matrix μ μ A} {m : ℕ} (F : HyperbolicBasis T ι m) (ϱ : ℕ)

/-- The matrix whose columns are the free orthonormal vectors of `F`, extended by zero to the
coordinates of the `e_a` and the `e*_a`. It embeds the space `X'` of the free vectors. -/
noncomputable def freeVectors : Matrix (SplitIndex ϱ μ) (FreeIndex ι m) A :=
  of fun i j ↦ F.middleVector (.inr (.inl (.inr (.inl (freeIndexEmbedding ι m j))))) i

/-- The column `j` of `F.freeVectors ϱ` is a vector of the orthonormal part of `F`, extended by
zero. -/
theorem col_freeVectors (j : FreeIndex ι m) : (F.freeVectors ϱ).col j =
    F.middleVector (.inr (.inl (.inr (.inl (freeIndexEmbedding ι m j))))) := (rfl)

@[simp]
theorem freeVectors_inl (a : Fin ϱ) (j : FreeIndex ι m) : F.freeVectors ϱ (.inl a) j = 0 := by
  simp [freeVectors]

@[simp]
theorem freeVectors_inr_inl (i : μ) (j : FreeIndex ι m) : F.freeVectors ϱ (.inr (.inl i)) j =
    F.basisMatrix i (.inr (.inl (.inr (.inl (freeIndexEmbedding ι m j))))) := by
  simp [freeVectors]

@[simp]
theorem freeVectors_inr_inr (a : Fin ϱ) (j : FreeIndex ι m) :
    F.freeVectors ϱ (.inr (.inr a)) j = 0 := by
  simp [freeVectors]

/-- A vector of `X'` has coordinate `0` at `e_a`. -/
@[simp]
theorem freeVectors_mulVec_inl (w : FreeIndex ι m → A) (a : Fin ϱ) :
    (F.freeVectors ϱ *ᵥ w) (.inl a) = 0 := by
  simp [mulVec, dotProduct]

/-- A vector of `X'` has coordinate `0` at `e*_a`. -/
@[simp]
theorem freeVectors_mulVec_inr_inr (w : FreeIndex ι m → A) (a : Fin ϱ) :
    (F.freeVectors ϱ *ᵥ w) (.inr (.inr a)) = 0 := by
  simp [mulVec, dotProduct]

/-- The free vectors are orthonormal for the split form. -/
theorem gram_freeVectors :
    (F.freeVectors ϱ)ᴴ * splitGram ϱ T * F.freeVectors ϱ = 1 := by
  ext i j
  have h := congrFun₂ F.gram_eq (.inr (.inl (.inr (.inl (freeIndexEmbedding ι m i)))))
    (.inr (.inl (.inr (.inl (freeIndexEmbedding ι m j)))))
  simp only [hyperbolicGram_middle_middle, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at h
  rw [Matrix.one_apply, ← h]
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- The product of the vector of `X'` with coordinates `u` and a vector `y` is the standard product
of `u` with the coordinates `Pᴴ J y` of `y` along the free vectors, for `P = F.freeVectors ϱ` and
the Gram matrix `J` of the split form. -/
theorem star_freeVectors_mulVec_dotProduct (u : FreeIndex ι m → A) (y : SplitIndex ϱ μ → A) :
    star (F.freeVectors ϱ *ᵥ u) ⬝ᵥ splitGram ϱ T *ᵥ y =
      star u ⬝ᵥ (F.freeVectors ϱ)ᴴ *ᵥ splitGram ϱ T *ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec]

/-- The embedding of `X'` is isometric from the standard form to the split form. -/
theorem star_freeVectors_mulVec_dotProduct_freeVectors_mulVec (u w : FreeIndex ι m → A) :
    star (F.freeVectors ϱ *ᵥ u) ⬝ᵥ splitGram ϱ T *ᵥ F.freeVectors ϱ *ᵥ w = star u ⬝ᵥ w := by
  rw [star_freeVectors_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, gram_freeVectors,
    one_mulVec]

end HyperbolicBasis

end TauCeti
