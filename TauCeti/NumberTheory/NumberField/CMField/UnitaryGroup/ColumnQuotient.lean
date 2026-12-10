/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum

/-!
# Rational right columns in the adelic unitary group

In the orthogonal sum `V ⊕ W` of two framed Hermitian spaces, two rational points have the same
right block of columns exactly when they differ by the first-summand extension of a rational point
of `V`, and this stays true after passing to adelic coordinates. For `W` a line, this identifies
the indexing by cosets in a Poincaré period unfolding with the indexing by rational last columns.

## Main results

* `TauCeti.FramedHermitianSpace.toCols₂_eq_iff_rationalEmbedding_inv_mul`: the right column
  blocks of `γ, δ ∈ U(V ⊕ W)` agree iff the adelic quotient of their rational embeddings is the
  image of `(η, 1)` under `adelicUnitaryGroup.sumHom` for a rational point `η` of `V`.

## Provenance

The last-column criterion is used by `New.Space.IsLastColumn.inv_mul_mem_range` in
`New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`, Apache 2.0). The code is
adapted from TauCetiProject/TauCeti#50256 by sqrt-of-2.
-/

public section

open Matrix Matrix.unitaryGroupOf NumberField NumberField.IsCMField

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {s : ι → ℤˣ} {t : κ → ℤˣ}

/-- The rational right column blocks of `γ` and `δ` agree exactly when the quotient of their
rational embeddings is the first-summand extension of a rational point of `V`. -/
theorem toCols₂_eq_iff_rationalEmbedding_inv_mul (V : FramedHermitianSpace E s)
    (W : FramedHermitianSpace E t) (γ δ : unitaryGroupOf (V.sum W).gram) :
    ((γ : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ =
        ((δ : GL (ι ⊕ κ) E) : Matrix (ι ⊕ κ) (ι ⊕ κ) E).toCols₂ ↔
      ∃ η : V.rationalPoints,
        ((V.sum W).rationalEmbedding γ)⁻¹ * (V.sum W).rationalEmbedding δ =
          adelicUnitaryGroup.sumHom E s t ((η : adelicUnitaryGroup E s), 1) := by
  -- View elements of `U(V ⊕ W)` in `U(diag(J_V, J_W))`; this changes only the membership proof.
  let j (k : unitaryGroupOf (V.sum W).gram) : unitaryGroupOf (fromBlocks V.gram 0 0 W.gram) :=
    ⟨k, by simpa only [gram_sum] using k.property⟩
  have hj (k : unitaryGroupOf (V.sum W).gram) : (j k : GL (ι ⊕ κ) E) = k := rfl
  have hD : IsLeftRegular W.gram := W.isUnit_gram.isRegular.left
  rw [toCols₂_eq_iff_inv_mul_mem_range_fromBlocksInl hD (j γ) (j δ), MonoidHom.mem_range]
  have hblock (u : unitaryGroupOf V.gram) {k : unitaryGroupOf (V.sum W).gram}
      (hk : (k : GL (ι ⊕ κ) E) = fromBlocksGL ((u : GL ι E), 1)) :
      (V.sum W).rationalEmbedding k =
        adelicUnitaryGroup.sumHom E s t (V.rationalEmbedding u, 1) := by
    rw [← map_one W.rationalEmbedding]
    exact V.rationalEmbedding_sum W hk
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨V.rationalEmbedding u, by rw [rationalPoints_def]; exact ⟨u, rfl⟩⟩, ?_⟩
    rw [← map_inv, ← map_mul]
    refine hblock u ?_
    simpa only [coe_fromBlocksInl, Subgroup.coe_mul, Subgroup.coe_inv, hj] using
      (congrArg Subtype.val hu).symm
  · rintro ⟨⟨_, hη⟩, he⟩
    rw [rationalPoints_def] at hη
    obtain ⟨u, rfl⟩ := hη
    let k : unitaryGroupOf (V.sum W).gram := ⟨fromBlocksGL ((u : GL ι E), 1), by
      rw [gram_sum]
      exact fromBlocksGL_mem_unitaryGroupOf_iff.mpr ⟨u.property, (unitaryGroupOf W.gram).one_mem⟩⟩
    -- The underlying matrix of `k` is `diag(u, 1)` by its definition.
    have hk : (k : GL (ι ⊕ κ) E) = fromBlocksGL ((u : GL ι E), 1) := rfl
    have heq : k = γ⁻¹ * δ := (V.sum W).rationalEmbedding_injective (by
      rw [hblock u hk, map_mul, map_inv]
      exact he.symm)
    refine ⟨u, Subtype.ext ?_⟩
    simpa only [coe_fromBlocksInl, Subgroup.coe_mul, Subgroup.coe_inv, hj, ← hk] using
      congrArg Subtype.val heq

end TauCeti.FramedHermitianSpace
