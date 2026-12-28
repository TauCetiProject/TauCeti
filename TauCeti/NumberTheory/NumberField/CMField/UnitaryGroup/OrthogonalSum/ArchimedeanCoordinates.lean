/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# Archimedean coordinates in an orthogonal sum

Let `V` and `V′` be hermitian spaces with an adelic frame over a CM field `E`, and `V ⊕ V′` their
orthogonal sum (`TauCeti.FramedHermitianSpace.sum`). The frame of `V ⊕ V′` is block diagonal, so
its inverse acts blockwise, and the coordinates of an infinite adelic vector `z` of `V ⊕ V′` are
those of its two components. Hence the squared norm of the coordinates of `z` is the sum of the
squared norms of the coordinates of its components, and specializing to the diagonal image of a
rational vector `y`, the squared length of `y` is the sum of the squared lengths of its components.
In particular each component of `y` is no longer than `y`, and a vector of either summand, padded
with zeros, has the same length in `V ⊕ V′`.

## Main results

* `TauCeti.FramedHermitianSpace.adeleCoords_sum_inl`, `adeleCoords_sum_inr`: the coordinates of
  `z` on each block are those of its component.
* `TauCeti.FramedHermitianSpace.norm_adeleCoords_sum_sq`: Pythagoras for infinite adelic vectors.
* `TauCeti.FramedHermitianSpace.vectorLength_sum_sq`: `|y|² = |y_ι|² + |y_κ|²` in `V ⊕ V′`.
* `TauCeti.FramedHermitianSpace.max_vectorLength_le_vectorLength_sum`:
  `max(|y_ι|, |y_κ|) ≤ |y|`.

## Attribution

The block decomposition of lengths is factored out of the proof of `New.Rows.firstMinimum_sum` in
`src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {s' : κ → ℤˣ} (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')

/-- The inverse archimedean frame of `V ⊕ V′` acts blockwise: by the inverse archimedean frame of
`V` on the first block and by that of `V′` on the second. -/
theorem inv_frame_sum_mulVec (z : ι ⊕ κ → InfiniteAdeleRing E) :
    (↑(V.sum V').frame.1⁻¹ : Matrix (ι ⊕ κ) (ι ⊕ κ) (InfiniteAdeleRing E)) *ᵥ z =
      Sum.elim ((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ (z ∘ Sum.inl))
        ((↑V'.frame.1⁻¹ : Matrix κ κ (InfiniteAdeleRing E)) *ᵥ (z ∘ Sum.inr)) := by
  simp only [frame_sum, ← map_inv, Prod.inv_mk, coe_fromBlocksGL, fromBlocks_mulVec, zero_mulVec,
    add_zero, zero_add]

-- Priority `high`, so that `simp` uses the block decomposition before `adeleCoords_apply`.
/-- The coordinates of an infinite adelic vector of `V ⊕ V′` on the first block are those of its
component in `V`. -/
@[simp high]
theorem adeleCoords_sum_inl (z : ι ⊕ κ → InfiniteAdeleRing E) (i : ι) (w : InfinitePlace E) :
    (V.sum V').adeleCoords z (Sum.inl i, w) = V.adeleCoords (z ∘ Sum.inl) (i, w) := by
  rw [adeleCoords_apply, adeleCoords_apply, inv_frame_sum_mulVec, Sum.elim_inl]

-- Priority `high`, so that `simp` uses the block decomposition before `adeleCoords_apply`.
/-- The coordinates of an infinite adelic vector of `V ⊕ V′` on the second block are those of its
component in `V′`. -/
@[simp high]
theorem adeleCoords_sum_inr (z : ι ⊕ κ → InfiniteAdeleRing E) (k : κ) (w : InfinitePlace E) :
    (V.sum V').adeleCoords z (Sum.inr k, w) = V'.adeleCoords (z ∘ Sum.inr) (k, w) := by
  rw [adeleCoords_apply, adeleCoords_apply, inv_frame_sum_mulVec, Sum.elim_inr]

-- Priority `high`, so that `simp` uses the block decomposition before `archCoords_apply`.
/-- The archimedean coordinates of a vector of `V ⊕ V′` on the first block are those of its
component in `V`. -/
@[simp high]
theorem archCoords_sum_inl (y : ι ⊕ κ → E) (i : ι) (w : InfinitePlace E) :
    (V.sum V').archCoords y (Sum.inl i, w) = V.archCoords (y ∘ Sum.inl) (i, w) := by
  rw [archCoords_eq_adeleCoords, archCoords_eq_adeleCoords, adeleCoords_sum_inl,
    Function.comp_assoc]

-- Priority `high`, so that `simp` uses the block decomposition before `archCoords_apply`.
/-- The archimedean coordinates of a vector of `V ⊕ V′` on the second block are those of its
component in `V′`. -/
@[simp high]
theorem archCoords_sum_inr (y : ι ⊕ κ → E) (k : κ) (w : InfinitePlace E) :
    (V.sum V').archCoords y (Sum.inr k, w) = V'.archCoords (y ∘ Sum.inr) (k, w) := by
  rw [archCoords_eq_adeleCoords, archCoords_eq_adeleCoords, adeleCoords_sum_inr,
    Function.comp_assoc]

/-- **Pythagoras in an orthogonal sum**, for infinite adelic vectors: the squared norm of the
coordinates of a vector of `V ⊕ V′` is the sum of the squared norms of the coordinates of its
components in `V` and in `V′`. -/
theorem norm_adeleCoords_sum_sq (z : ι ⊕ κ → InfiniteAdeleRing E) :
    ‖(V.sum V').adeleCoords z‖ ^ 2 =
      ‖V.adeleCoords (z ∘ Sum.inl)‖ ^ 2 + ‖V'.adeleCoords (z ∘ Sum.inr)‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_sum_type,
    adeleCoords_sum_inl, adeleCoords_sum_inr]

/-- **Pythagoras in an orthogonal sum**: the squared length of a vector of `V ⊕ V′` is the sum of
the squared lengths of its components in `V` and in `V′`. -/
theorem vectorLength_sum_sq (y : ι ⊕ κ → E) :
    (V.sum V').vectorLength y ^ 2 =
      V.vectorLength (y ∘ Sum.inl) ^ 2 + V'.vectorLength (y ∘ Sum.inr) ^ 2 := by
  simp only [vectorLength_def, archCoords_eq_adeleCoords, norm_adeleCoords_sum_sq,
    Function.comp_assoc]

/-- Each component of a vector of `V ⊕ V′` is no longer than the vector itself. -/
theorem max_vectorLength_le_vectorLength_sum (y : ι ⊕ κ → E) :
    max (V.vectorLength (y ∘ Sum.inl)) (V'.vectorLength (y ∘ Sum.inr)) ≤
      (V.sum V').vectorLength y := by
  rw [max_le_iff, ← sq_le_sq₀ (vectorLength_nonneg _ _) (vectorLength_nonneg _ _),
    ← sq_le_sq₀ (vectorLength_nonneg _ _) (vectorLength_nonneg _ _), vectorLength_sum_sq]
  exact ⟨le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)⟩

/-- A vector of `V` padded with zeros has the same length in `V ⊕ V′`. -/
@[simp]
theorem vectorLength_sum_elim_zero_right (y : ι → E) :
    (V.sum V').vectorLength (Sum.elim y 0) = V.vectorLength y := by
  rw [← sq_eq_sq₀ (vectorLength_nonneg _ _) (vectorLength_nonneg _ _), vectorLength_sum_sq,
    Sum.elim_comp_inl, Sum.elim_comp_inr, vectorLength_zero, sq (0 : ℝ), mul_zero, add_zero]

/-- A vector of `V′` padded with zeros has the same length in `V ⊕ V′`. -/
@[simp]
theorem vectorLength_sum_elim_zero_left (y : κ → E) :
    (V.sum V').vectorLength (Sum.elim 0 y) = V'.vectorLength y := by
  rw [← sq_eq_sq₀ (vectorLength_nonneg _ _) (vectorLength_nonneg _ _), vectorLength_sum_sq,
    Sum.elim_comp_inl, Sum.elim_comp_inr, vectorLength_zero, sq (0 : ℝ), mul_zero, zero_add]

-- Priority `high`, so that `simp` uses the reindexing law before `adeleCoords_apply`.
/-- The archimedean coordinates of a vector in a reindexed space are the reindexed coordinates. -/
@[simp high]
theorem adeleCoords_reindex (e : ι ≃ κ) (z : κ → InfiniteAdeleRing E) (k : κ)
    (w : InfinitePlace E) :
    (V.reindex e).adeleCoords z (k, w) = V.adeleCoords (z ∘ e) (e.symm k, w) := by
  simp only [adeleCoords_apply, frame_reindex, ← map_inv, Equiv.coe_reindexGL,
    submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_apply]

/-- Reindexing a framed hermitian space preserves vector lengths. -/
@[simp]
theorem vectorLength_reindex (e : ι ≃ κ) (y : κ → E) :
    (V.reindex e).vectorLength y = V.vectorLength (y ∘ e) := by
  rw [← sq_eq_sq₀ (vectorLength_nonneg _ _) (vectorLength_nonneg _ _),
    vectorLength_def, vectorLength_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Fintype.sum_equiv (e.symm.prodCongr (Equiv.refl _)) _ _ fun ⟨k, w⟩ ↦ ?_
  simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, archCoords_eq_adeleCoords,
    adeleCoords_reindex, Function.comp_assoc]

end TauCeti.FramedHermitianSpace
