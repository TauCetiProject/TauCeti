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
has collapsed level at most that of the row, so outside the rows `e_c` with `c < l` it fixes every
vector vanishing at `e*_c` for `c < l` (`TauCeti.mulVec_apply_of_mem_unipotentBelow`).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- An element `ν` of `𝒩_{<l}` does not change the entries, outside the rows `e_c` with `c < l`,
of a vector vanishing at the `e*_c` with `c < l`. -/
theorem mulVec_apply_of_mem_unipotentBelow {l : ℕ} {ν : unitaryGroupOf (splitGram ϱ T)}
    (hν : ν ∈ unipotentBelow ϱ T l) {w : BesselIndex ϱ κ → R}
    (hw : ∀ c : Fin ϱ, (c : ℕ) < l → w (.inr (.inr c)) = 0) {i : BesselIndex ϱ κ}
    (hi : ∀ c : Fin ϱ, (c : ℕ) < l → i ≠ .inl c) : (ν.val.val *ᵥ w) i = w i := by
  -- Outside the rows `e_c`, `c < l`, row `i` has collapsed level at least `ϱ`, while the support
  -- of `w` has collapsed level at most `ϱ`, so row `i` of `ν` agrees with `1` on the support.
  have hi_lvl : ϱ ≤ if besselFloor i < l then splitLevel i else ϱ := by
    rcases i with c | (x | x) | c <;> simp only [besselFloor_inl, besselFloor_x, besselFloor_z,
      besselFloor_eStar, splitLevel_inl, splitLevel_middle, splitLevel_eStar] <;> split_ifs <;>
      first | omega | exact absurd rfl (hi c (by omega))
  have hrow (j : BesselIndex ϱ κ) : ν.val.val i j * w j = (1 : Matrix _ _ R) i j * w j := by
    by_cases hj : w j = 0
    · rw [hj, mul_zero, mul_zero]
    have hj_lvl : (if besselFloor j < l then splitLevel j else ϱ) ≤ ϱ := by
      rcases j with c | (x | x) | c <;> simp only [besselFloor_inl, besselFloor_x, besselFloor_z,
        besselFloor_eStar, splitLevel_inl, splitLevel_middle, splitLevel_eStar] <;> split_ifs <;>
        first | omega | exact absurd (hw c (by omega)) hj
    rw [mem_unipotentBelow.1 hν i j (hj_lvl.trans hi_lvl)]
  calc (ν.val.val *ᵥ w) i = ∑ j, ν.val.val i j * w j := Matrix.mulVec_apply_eq_sum _ _ _
    _ = ∑ j, (1 : Matrix _ _ R) i j * w j := Finset.sum_congr rfl fun j _ ↦ hrow j
    _ = w i := by simp [Matrix.one_apply]

end TauCeti
