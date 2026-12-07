/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import Mathlib.NumberTheory.NumberField.House
import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

/-!
# First minimum after adjoining a standard line

A nonzero lattice vector in the sum with the standard line has length at least the truncated
first minimum of the original space.
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The left block of the inverse frame only uses the left component of the vector. -/
private theorem archCoords_sum_standard_inl (V : FramedHermitianSpace E s)
    (v : ι ⊕ Unit → E) (i : ι) (w : InfinitePlace E) :
    (V.sum (standard E Unit)).archCoords v (Sum.inl i, w) = V.archCoords (v ∘ Sum.inl) (i, w) := by
  simp [← map_inv, fromBlocks_mulVec, Function.comp_assoc]

/-- The standard line has identity frame, so its coordinate is the diagonal image of the
right component evaluated at the given place. -/
private theorem archCoords_sum_standard_inr (V : FramedHermitianSpace E s)
    (v : ι ⊕ Unit → E) (w : InfinitePlace E) :
    (V.sum (standard E Unit)).archCoords v (Sum.inr (), w) =
      InfinitePlace.Completion.extensionEmbedding w
        (algebraMap E (InfiniteAdeleRing E) (v (Sum.inr ())) w) := by
  simp [← map_inv, fromBlocks_mulVec]

/-- The length of a nonzero lattice vector after adjoining the standard line is bounded below
by the original truncated first minimum. -/
theorem firstMinimum_le_vectorLength_sum_standard (V : FramedHermitianSpace E s)
    {v : ι ⊕ Unit → E} (hv : v ∈ (V.sum (standard E Unit)).lattice) (hv₀ : v ≠ 0) :
    V.firstMinimum ≤ (V.sum (standard E Unit)).vectorLength v := by
  obtain ⟨hl, hr⟩ := (V.mem_lattice_sum_iff _).1 hv
  by_cases hL : v ∘ Sum.inl = 0
  · have hvR : v (Sum.inr ()) ≠ 0 := by
      intro hzero
      apply hv₀
      exact funext fun i ↦ Sum.casesOn i (congrFun hL) fun () ↦ hzero
    obtain ⟨z, hz⟩ := mem_lattice_standard_iff.mp hr ()
    have hz' : (z : E) = v (Sum.inr ()) := hz
    have hz₀ : z ≠ 0 := fun hzero ↦ hvR (by simpa [hzero] using hz'.symm)
    obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm hz₀
    let w := InfinitePlace.mk σ
    have hw : 1 ≤ w (v (Sum.inr ())) := hz' ▸ hσ
    refine V.firstMinimum_le_one.trans (hw.trans ?_)
    simpa only [vectorLength_def, archCoords_sum_standard_inr,
      InfinitePlace.Completion.norm_extensionEmbedding,
      InfiniteAdeleRing.norm_algebraMap_apply] using
        PiLp.norm_apply_le ((V.sum (standard E Unit)).archCoords v) (Sum.inr (), w)
  · refine (V.firstMinimum_le_vectorLength hl hL).trans ?_
    rw [← sq_le_sq₀ (V.vectorLength_nonneg _) ((V.sum (standard E Unit)).vectorLength_nonneg _)]
    -- The left block contributes the same coordinates to the sum of squares.
    simp only [vectorLength_def, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_sum_type, archCoords_sum_standard_inl]
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end TauCeti.FramedHermitianSpace
