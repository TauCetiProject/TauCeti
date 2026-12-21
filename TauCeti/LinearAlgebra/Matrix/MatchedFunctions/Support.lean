/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Basic
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Matched data are supported on integral frames

Matched data over a subring `O` (`Subring.AreMatrixPartners`) are supported on blocks of
invertible matrices over `O`. The first columns of such a matrix, and the transpose of the last
rows of its inverse, have a left inverse over `O`. So the column datum, and the row datum read on
transposes, vanish off the images of unimodular frames over `O`, which is the support condition
in the results on weighted coset sums.

## Main results

* `Subring.AreMatrixPartners.exists_mem_unimodularFrames_of_row_ne_zero`: the support of the row
  datum, read on transposes.
* `Subring.AreMatrixPartners.exists_mem_unimodularFrames_of_col_ne_zero`: the support of the
  column datum.

## Formalization source

The statements are those of `New.AreMatched.isPrimitiveMatrix_of_apply_transpose_ne_zero`,
`src/New/Determinant/Exchange/MatchingPartners.lean`, and
`New.AreMatched.isPrimitiveMatrix_of_apply_ne_zero`,
`src/Lib/General/LinearAlgebra/PartnerAlgebra.lean`, in
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6`, Apache 2.0, which descends from
`lsernau/grh-lean`.
-/

public section

open Matrix
open TauCeti (unimodularFrames mem_unimodularFrames_iff)

namespace Subring.AreMatrixPartners

variable {A C a b : Type*} [CommRing A] [CommMonoidWithZero C] [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] {O : Subring A} {χ : MulChar O C} {Φ : Matrix a (b ⊕ a) A → C}
  {Ψ : Matrix (b ⊕ a) b A → C}

/-- If the row datum of matched data is nonzero at `Zᵀ`, then `Z` is the image of a unimodular
frame over `O`. -/
theorem exists_mem_unimodularFrames_of_row_ne_zero (h : O.AreMatrixPartners χ Φ Ψ)
    {Z : Matrix (b ⊕ a) a A} (hZ : Φ Zᵀ ≠ 0) :
    ∃ U ∈ unimodularFrames O (b ⊕ a) a, U.map O.subtype = Z := by
  obtain ⟨g, hg⟩ := h.row_support Zᵀ hZ
  refine ⟨g⁻¹.val.toRows₂ᵀ, mem_unimodularFrames_iff.mpr ⟨g.val.toCols₂ᵀ, ?_⟩, ?_⟩
  · -- The last rows and columns restrict the inverse identity along `Sum.inr`.
    have hg₁ : g⁻¹.val.toRows₂ * g.val.toCols₂ = 1 :=
      submatrix_mul_submatrix_eq_one Sum.inr_injective (Units.inv_mul g)
    rw [← transpose_mul, hg₁, transpose_one]
  · simpa only [transpose_map, transpose_transpose, Subring.coe_subtype] using
      congrArg transpose hg

/-- If the column datum of matched data is nonzero at `Z`, then `Z` is the image of a unimodular
frame over `O`. -/
theorem exists_mem_unimodularFrames_of_col_ne_zero (h : O.AreMatrixPartners χ Φ Ψ)
    {Z : Matrix (b ⊕ a) b A} (hZ : Ψ Z ≠ 0) :
    ∃ U ∈ unimodularFrames O (b ⊕ a) b, U.map O.subtype = Z := by
  obtain ⟨g, hg⟩ := h.col_support Z hZ
  -- The first rows and columns restrict the inverse identity along `Sum.inl`.
  exact ⟨g.val.toCols₁, mem_unimodularFrames_iff.mpr
    ⟨g⁻¹.val.toRows₁, submatrix_mul_submatrix_eq_one Sum.inl_injective (Units.inv_mul g)⟩, hg⟩

end Subring.AreMatrixPartners
