/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# The first minimum and the height of an orthogonal sum

Let `V` and `V′` be hermitian spaces with an adelic frame over a CM field `E`, and `V ⊕ V′` their
orthogonal sum (`TauCeti.FramedHermitianSpace.sum`). The frame of `V ⊕ V′` is block diagonal, so
the archimedean coordinates of a rational vector `y` of `V ⊕ V′` are those of its two components,
and its squared length is the sum of the squared lengths of the components. A nonzero lattice
vector of either summand, padded with zeros, is a lattice vector of `V ⊕ V′` of the same length,
and a nonzero lattice vector of `V ⊕ V′` has a nonzero component no longer than itself. Hence the
first minimum of `V ⊕ V′`, truncated at one, is the smaller of the two first minima.

Since moving `V ⊕ V′` by `diag(g, g′)` moves the summands by `g` and `g′`, the height of the
orthogonal sum at `diag(g, g′)` is the larger of the two heights, and so it is at most their
product.

## Main results

* `TauCeti.FramedHermitianSpace.vectorLength_sum_sq`: `|y|² = |y_ι|² + |y_κ|²` in `V ⊕ V′`.
* `TauCeti.FramedHermitianSpace.firstMinimum_sum`: `λ(V ⊕ V′) = min(λ(V), λ(V′))`.
* `TauCeti.FramedHermitianSpace.height_sum`: `ht_{V ⊕ V′}(diag(g, g′)) = max(ht_V(g), ht_{V′}(g′))`.
* `TauCeti.FramedHermitianSpace.height_sum_le_mul`:
  `ht_{V ⊕ V′}(diag(g, g′)) ≤ ht_V(g) · ht_{V′}(g′)`.

## Attribution

Ported from `New.Rows.firstMinimum_sum` in `src/Lib/Adelic/Reduction/FirstMinimumShortBases.lean`
and `New.Space.height_sum` in `src/Lib/Weil/DualPair/KernelDecay.lean` of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at
commit `bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {s' : κ → ℤˣ} (V : FramedHermitianSpace E s) (V' : FramedHermitianSpace E s')

/-- The archimedean coordinates of a vector of `V ⊕ V′` on the first block are those of its
component in `V`. -/
theorem archCoords_sum_inl (y : ι ⊕ κ → E) (i : ι) (w : InfinitePlace E) :
    (V.sum V').archCoords y (Sum.inl i, w) = V.archCoords (y ∘ Sum.inl) (i, w) := by
  simp only [archCoords_apply, frame_sum, ← map_inv, Prod.inv_mk, coe_fromBlocksGL,
    fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inl, Function.comp_assoc]

/-- The archimedean coordinates of a vector of `V ⊕ V′` on the second block are those of its
component in `V′`. -/
theorem archCoords_sum_inr (y : ι ⊕ κ → E) (k : κ) (w : InfinitePlace E) :
    (V.sum V').archCoords y (Sum.inr k, w) = V'.archCoords (y ∘ Sum.inr) (k, w) := by
  simp only [archCoords_apply, frame_sum, ← map_inv, Prod.inv_mk, coe_fromBlocksGL,
    fromBlocks_mulVec, zero_mulVec, zero_add, Sum.elim_inr, Function.comp_assoc]

/-- **Pythagoras in an orthogonal sum**: the squared length of a vector of `V ⊕ V′` is the sum of
the squared lengths of its components in `V` and in `V′`. -/
theorem vectorLength_sum_sq (y : ι ⊕ κ → E) :
    (V.sum V').vectorLength y ^ 2 =
      V.vectorLength (y ∘ Sum.inl) ^ 2 + V'.vectorLength (y ∘ Sum.inr) ^ 2 := by
  simp only [vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_sum_type, archCoords_sum_inl, archCoords_sum_inr]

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

/-- **The first minimum of an orthogonal sum** is the smaller of the first minima of the two
summands, all truncated at one. -/
theorem firstMinimum_sum :
    (V.sum V').firstMinimum = min V.firstMinimum V'.firstMinimum := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · refine V.le_firstMinimum_iff.2 ⟨firstMinimum_le_one _, fun y hy hy_ne ↦ ?_⟩
    rw [← vectorLength_sum_elim_zero_right V V']
    refine firstMinimum_le_vectorLength _ ((mem_lattice_sum_iff V V').2 ?_) ?_
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨hy, zero_mem _⟩
    · exact fun h ↦ hy_ne (by simpa using congrArg (· ∘ Sum.inl) h)
  · refine V'.le_firstMinimum_iff.2 ⟨firstMinimum_le_one _, fun y hy hy_ne ↦ ?_⟩
    rw [← vectorLength_sum_elim_zero_left V V']
    refine firstMinimum_le_vectorLength _ ((mem_lattice_sum_iff V V').2 ?_) ?_
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr]
      exact ⟨zero_mem _, hy⟩
    · exact fun h ↦ hy_ne (by simpa using congrArg (· ∘ Sum.inr) h)
  · refine (V.sum V').le_firstMinimum_iff.2
      ⟨min_le_left _ _ |>.trans (firstMinimum_le_one _), fun y hy hy_ne ↦ ?_⟩
    obtain ⟨h_inl, h_inr⟩ := (mem_lattice_sum_iff V V').1 hy
    -- Some component of `y` is nonzero, and it is no longer than `y`.
    have h_le_inl : V.vectorLength (y ∘ Sum.inl) ≤ (V.sum V').vectorLength y :=
      (sq_le_sq₀ (vectorLength_nonneg _ _) (vectorLength_nonneg _ _)).1 <| by
        rw [vectorLength_sum_sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
    have h_le_inr : V'.vectorLength (y ∘ Sum.inr) ≤ (V.sum V').vectorLength y :=
      (sq_le_sq₀ (vectorLength_nonneg _ _) (vectorLength_nonneg _ _)).1 <| by
        rw [vectorLength_sum_sq]
        exact le_add_of_nonneg_left (sq_nonneg _)
    by_cases h_ne : y ∘ Sum.inl = 0
    · have h_ne' : y ∘ Sum.inr ≠ 0 := fun h ↦ hy_ne <| funext <| Sum.rec
        (fun i ↦ congrFun h_ne i) (fun k ↦ congrFun h k)
      exact (min_le_right _ _).trans ((V'.firstMinimum_le_vectorLength h_inr h_ne').trans h_le_inr)
    · exact (min_le_left _ _).trans ((V.firstMinimum_le_vectorLength h_inl h_ne).trans h_le_inl)

/-- **The height of an orthogonal sum** at a block-diagonal point `diag(g, g′)` is the larger of
the heights of `g` in `V` and of `g′` in `V′`. -/
theorem height_sum (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s') :
    (V.sum V').height (adelicUnitaryGroup.sumHom E s s' (g, g')) =
      max (V.height g) (V'.height g') := by
  simp only [height_def, sum_smul, firstMinimum_sum]
  exact antitoneOn_inv_pos.map_min (firstMinimum_pos _) (firstMinimum_pos _)

/-- The height of an orthogonal sum at a block-diagonal point `diag(g, g′)` is at most the product
of the heights of `g` in `V` and of `g′` in `V′`. -/
theorem height_sum_le_mul (g : adelicUnitaryGroup E s) (g' : adelicUnitaryGroup E s') :
    (V.sum V').height (adelicUnitaryGroup.sumHom E s s' (g, g')) ≤ V.height g * V'.height g' := by
  rw [height_sum]
  exact max_le (le_mul_of_one_le_right (height_pos _ _).le (one_le_height _ _))
    (le_mul_of_one_le_left (height_pos _ _).le (one_le_height _ _))

end TauCeti.FramedHermitianSpace
