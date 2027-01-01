/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FrameDilation
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.LevelDilation

/-!
# Change of coordinates for the Bessel simple-root sum

Conjugating by a frame dilation `TauCeti.besselFrameDilation d` whose consecutive scale ratios
`d(a)⁻¹ * d(a + 1)` all equal `t` scales the sum of the adjacent frame entries by `t`
(`TauCeti.sum_inv_besselFrameDilation_mul_mul_apply_besselFrame`), and in particular conjugating by
the level dilation with parameter `t` scales it by `t⁻¹`
(`TauCeti.sum_inv_levelDilation_mul_mul_apply_besselFrame`). Together with the compatibility of
`besselS` and the simple-root sum with entrywise ring maps
(`TauCeti.mem_partialUnitriangularSubgroup_of_coe_eq_map`, which applies to `besselS`, and
`TauCeti.besselSimpleRootSum_eq_of_coe_eq_map`), this lets the same simple-root sum be compared
across a ring map and a level.

## References

* The dilation follows `New.Filling.simpleRootSum_adelicToInf` in grh-lean
  (https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), in the file
  `grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean`.
* Adapted from [Tau Ceti PR #51784](https://github.com/TauCetiProject/TauCeti/pull/51784)
  by sqrt-of-2.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The sum of adjacent frame entries of the image of `u` under a ring map, conjugated by a
frame dilation `besselFrameDilation d` whose consecutive scale ratios `d(a)⁻¹ * d(a + 1)` all
equal `t`, is `t` times the image of the simple-root sum of `u`. -/
theorem sum_inv_besselFrameDilation_mul_mul_apply_besselFrame
    (u : unitaryGroupOf (splitGram ϱ T)) {S : Type*} [CommSemiring S] (f : R →+* S)
    (d : Fin (ϱ + 1) → Sˣ) {t : S}
    (hd : ∀ a : Fin ϱ, ((d a.castSucc)⁻¹ : Sˣ) * (d a.succ : S) = t) :
    ∑ a : Fin ϱ,
      ((((besselFrameDilation (X := κ) d)⁻¹ : GL (BesselIndex ϱ κ) S) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) *
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f *
        (besselFrameDilation (X := κ) d : GL (BesselIndex ϱ κ) S))
        (besselFrame a.castSucc) (besselFrame a.succ) =
      t * f (besselSimpleRootSum u) := by
  rw [besselSimpleRootSum_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_besselFrameDilation_apply, besselFrameDilation_inv, besselFrameDilation_coe, diagonal_mul,
    Matrix.map_apply, ← hd a]
  simp only [Sum.elim_inl, besselFrame_castSucc]
  ring

/-- The sum of adjacent frame entries of the image of `u` under a ring map, conjugated by the
level dilation with parameter `t`, is the image of the simple-root sum of `u` times `t⁻¹`. The
parameter `t` need not be self-adjoint. -/
theorem sum_inv_levelDilation_mul_mul_apply_besselFrame (u : unitaryGroupOf (splitGram ϱ T))
    {S : Type*} [CommSemiring S] (f : R →+* S) (t : Sˣ) :
    ∑ a : Fin ϱ,
      ((((levelDilation ϱ (κ ⊕ Unit) t)⁻¹ : GL (BesselIndex ϱ κ) S) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S) *
        ((u : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).map f *
        levelDilation ϱ (κ ⊕ Unit) t) (besselFrame a.castSucc) (besselFrame a.succ) =
      (↑t⁻¹ : S) * f (besselSimpleRootSum u) := by
  have h_eq : levelDilation ϱ (κ ⊕ Unit) t =
      besselFrameDilation (X := κ) (fun a : Fin (ϱ + 1) ↦ t ^ (ϱ - (a : ℕ))) := by
    apply Units.ext
    rw [levelDilation_coe, besselFrameDilation_coe]
    congr 1
    funext i
    rcases i with a | (i | ⟨⟩) | a
    · simp only [splitLevel_inl, Sum.elim_inl, Fin.val_castSucc, ← zpow_natCast,
        Nat.cast_sub (le_of_lt a.isLt)]
    · simp [splitLevel_middle]
    · simp [splitLevel_middle]
    · simp only [splitLevel_eStar, Sum.elim_inr, Fin.val_castSucc, ← zpow_natCast,
        ← _root_.zpow_neg]
      congr 2
      omega
  have hd (a : Fin ϱ) :
      (((t ^ (ϱ - (a.castSucc : ℕ)))⁻¹ : Sˣ) : S) * ((t ^ (ϱ - (a.succ : ℕ)) : Sˣ) : S) =
        (↑t⁻¹ : S) := by
    rw [← Units.val_mul]
    congr 1
    have hsub : ϱ - (a : ℕ) = (ϱ - ((a : ℕ) + 1)) + 1 := by omega
    simp [hsub, pow_succ, mul_assoc]
  rw [h_eq]
  exact sum_inv_besselFrameDilation_mul_mul_apply_besselFrame u f _ hd

end TauCeti
