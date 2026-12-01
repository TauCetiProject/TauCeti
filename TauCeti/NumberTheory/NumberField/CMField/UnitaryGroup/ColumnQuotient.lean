/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.ColumnQuotient

/-!
# Rational column coordinates in the adelic unitary group

In the orthogonal sum of two framed Hermitian spaces, equality of the rational right column
blocks detects the cosets modulo the smaller rational unitary group, even after passing to
adelic coordinates. For the sum with a line this identifies the indexing by cosets in a
Poincaré period unfolding with the indexing by rational last columns in a separation bound.
-/

public section

open Matrix NumberField NumberField.IsCMField

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {t : κ → ℤˣ}

/-- The rational right column blocks of `γ` and `δ` agree exactly when their relative adelic
matrix is the first-summand extension of a rational point of `V`. -/
theorem rightColumns_eq_iff_rationalEmbedding_inv_mul (V : FramedHermitianSpace E s)
    (W : FramedHermitianSpace E t) (γ δ : unitaryGroupOf (V.sum W).gram) :
    (γ.val : Matrix (ι ⊕ κ) (ι ⊕ κ) E).submatrix id Sum.inr =
        (δ.val : Matrix (ι ⊕ κ) (ι ⊕ κ) E).submatrix id Sum.inr ↔
      ∃ η : V.rationalPoints,
        ((V.sum W).rationalEmbedding γ)⁻¹ * (V.sum W).rationalEmbedding δ =
          adelicUnitaryGroup.sumHom E s t ((η : adelicUnitaryGroup E s), 1) := by
  let J := fromBlocks V.gram 0 0 W.gram
  let j (k : unitaryGroupOf (V.sum W).gram) : unitaryGroupOf J :=
    ⟨k.val, by simpa only [gram_sum] using k.property⟩
  have hj (k : unitaryGroupOf (V.sum W).gram) : (j k).val = k.val := rfl
  have h := unitaryGroupOf.rightColumns_eq_iff_inv_mul_mem_range_leftBlockHom
    (Matrix.mulVec_injective_of_isUnit W.isUnit_gram) (j γ) (j δ)
  rw [hj, hj] at h
  rw [h, ← map_inv, ← map_mul]
  have hblock (u : unitaryGroupOf V.gram) {k : unitaryGroupOf (V.sum W).gram}
      (hk : k.val = fromBlocksGL (u.val, 1)) :
      (V.sum W).rationalEmbedding k =
        adelicUnitaryGroup.sumHom E s t (V.rationalEmbedding u, 1) := by
    rw [← map_one W.rationalEmbedding]
    exact V.rationalEmbedding_sum W hk
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨V.rationalEmbedding u, ?_⟩, hblock u ?_⟩
    · rw [rationalPoints_def]
      exact ⟨u, rfl⟩
    · simpa only [unitaryGroupOf.coe_leftBlockHom, Subgroup.coe_mul, Subgroup.coe_inv, hj] using
        (congrArg Subtype.val hu).symm
  · rintro ⟨⟨_, hη⟩, he⟩
    rw [rationalPoints_def] at hη
    obtain ⟨u, rfl⟩ := hη
    let k : unitaryGroupOf (V.sum W).gram := ⟨fromBlocksGL (u.val, 1), by
      rw [gram_sum]
      exact fromBlocksGL_mem_unitaryGroupOf_iff.mpr ⟨u.property, (unitaryGroupOf W.gram).one_mem⟩⟩
    have hk : k.val = fromBlocksGL (u.val, 1) := rfl
    have heq : k = γ⁻¹ * δ := (V.sum W).rationalEmbedding_injective ((hblock u hk).trans he.symm)
    refine ⟨u, Subtype.ext ?_⟩
    simpa only [unitaryGroupOf.coe_leftBlockHom, Subgroup.coe_mul, Subgroup.coe_inv, hj, ← hk] using
      congrArg Subtype.val heq

end TauCeti.FramedHermitianSpace
