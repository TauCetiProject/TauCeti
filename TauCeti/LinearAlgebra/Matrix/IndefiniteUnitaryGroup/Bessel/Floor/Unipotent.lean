/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

/-!
# Vector action of the unipotent floor subgroups `𝒩_{<l}`

An element of `𝒩_{<l} = TauCeti.unipotentBelow ϱ T l` agrees with `1` on every entry whose column
has collapsed level at most that of the row, so on rows of floor at least `l` it fixes every vector
vanishing at `e*_c` for `c < l` (`TauCeti.mulVec_apply_of_mem_unipotentBelow`).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- An element `ν` of `𝒩_{<l}` does not change the entries, in the rows of floor at least `l`, of
a vector vanishing at the `e*_c` with `c < l`. -/
theorem mulVec_apply_of_mem_unipotentBelow {l : ℕ} {ν : unitaryGroupOf (splitGram ϱ T)}
    (hν : ν ∈ unipotentBelow ϱ T l) {w : BesselIndex ϱ κ → R}
    (hw : ∀ c : Fin ϱ, (c : ℕ) < l → w (.inr (.inr c)) = 0) {i : BesselIndex ϱ κ}
    (hi : l ≤ besselFloor i) : (ν.val.val *ᵥ w) i = w i := by
  -- Row `i` has the middle level `ϱ`; it agrees with row `i` of `1` at every column of level at
  -- most `ϱ`, and the other columns are the `e*_c` with `c < l`, where `w` vanishes.
  have hrow (j : BesselIndex ϱ κ) : ν.val.val i j * w j = (1 : Matrix _ _ R) i j * w j := by
    by_cases hj : ∃ c : Fin ϱ, (c : ℕ) < l ∧ j = .inr (.inr c)
    · obtain ⟨c, hc, rfl⟩ := hj
      rw [hw c hc, mul_zero, mul_zero]
    push Not at hj
    rw [mem_unipotentBelow.1 hν i j ?_]
    have hi' : ¬ besselFloor i < l := hi.not_gt
    simp only [hi', ↓reduceIte]
    rcases j with c | m | c
    · have := c.isLt
      simp only [besselFloor_inl, splitLevel_inl]
      split_ifs <;> omega
    · simp
    · have := hj c
      simp only [besselFloor_eStar, splitLevel_eStar]
      split_ifs with hc
      · exact absurd rfl (this hc)
      · exact le_rfl
  calc (ν.val.val *ᵥ w) i = ∑ j, ν.val.val i j * w j := rfl
    _ = ∑ j, (1 : Matrix _ _ R) i j * w j := Finset.sum_congr rfl fun j _ ↦ hrow j
    _ = w i := by simp [Matrix.one_apply]

end TauCeti
