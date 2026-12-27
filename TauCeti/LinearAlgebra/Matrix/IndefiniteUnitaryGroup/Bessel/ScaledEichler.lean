/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.ScaledEichler

/-!
# Scaled Eichler maps of the split form

For the split form of `T`, the scaled Eichler map (`Matrix.unitaryGroupOf.scaledEichler`) lies in
the fixer of the basis vectors of floor below `ϱ` when its data have no coordinates of these floors,
and in the group of integral isometries when its data are integral.

## Main results

* `TauCeti.scaledEichler_mem_floorFixingSubgroup`: for `l ≤ ϱ`, if the coordinates of `u`, `z` and
  `e` of floor below `l` vanish, the scaled Eichler map fixes the basis vectors of floor below `l`.
* `TauCeti.scaledEichler_mem_besselCongruenceSubgroup`: over a star-stable subring that contains
  the entries of the invertible Gram matrix, the data and the inverse of `h(u, e)`, the scaled
  Eichler map lies in `TauCeti.besselCongruenceSubgroup ϱ T 𝒪 1`.

## Attribution

Adapted from `New.topEichler_mem_floorGroup` in
`src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` and
`New.Floors.IntegralPlace.topEichler_mem_unitaryLevel_one` in
`src/New/Spanning/Frames/StandardLevel.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- For `l ≤ ϱ`, if the coordinates of `u`, `z` and `e` of floor below `l` vanish, the scaled
Eichler map fixes the basis vectors of floor below `l`. -/
theorem scaledEichler_mem_floorFixingSubgroup {u z e : BesselIndex ϱ κ → R} {τ : R}
    (hJ : (splitGram ϱ T).IsHermitian) (hJu : IsUnit (splitGram ϱ T))
    (hu : star u ⬝ᵥ splitGram ϱ T *ᵥ u = 0) (huz : star u ⬝ᵥ splitGram ϱ T *ᵥ z = 1)
    (hτ : τ + star τ = 1) {l : ℕ} (hl : l ≤ ϱ) (hu0 : ∀ i, besselFloor i < l → u i = 0)
    (hz0 : ∀ i, besselFloor i < l → z i = 0) (he0 : ∀ i, besselFloor i < l → e i = 0) :
    unitaryGroupOf.scaledEichler hJ hJu hu huz hτ e ∈ floorFixingSubgroup ϱ T l := by
  have h_row {w : BesselIndex ϱ κ → R} (hw : ∀ i, besselFloor i < l → w i = 0)
      (j : BesselIndex ϱ κ) (hj : besselFloor j < l) : (star w ᵥ* splitGram ϱ T) j = 0 :=
    vecMul_splitGram_apply_eq_zero_of_besselFloor_le T (hj.trans_le hl)
      (fun i hi ↦ by rw [Pi.star_apply, hw i (hi.trans_lt hj), star_zero]) le_rfl
  refine (mem_floorFixingSubgroup ϱ T).2 fun i j hj ↦ ?_
  rw [unitaryGroupOf.val_scaledEichler, scaledEichlerMatrix_def, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply, h_row hu0 j hj,
    h_row (w := e - z) (fun i hi ↦ by simp [he0 i hi, hz0 i hi]) j hj]
  simp

/-- The scaled Eichler map lies in the group `K` of integral isometries when the invertible Gram
matrix and the data are integral and `h(u, e)` is a unit of `𝒪`. -/
theorem scaledEichler_mem_besselCongruenceSubgroup {𝒪 : Subring R}
    {u z e : BesselIndex ϱ κ → R} {τ : R}
    (h𝒪 : ∀ x ∈ 𝒪, star x ∈ 𝒪) (hJ : splitGram ϱ T ∈ 𝒪.matrix)
    (hJh : (splitGram ϱ T).IsHermitian)
    (hJu : IsUnit (splitGram ϱ T)) (hu : star u ⬝ᵥ splitGram ϱ T *ᵥ u = 0)
    (huz : star u ⬝ᵥ splitGram ϱ T *ᵥ z = 1) (hτ : τ + star τ = 1) (hτ𝒪 : τ ∈ 𝒪)
    (hu𝒪 : ∀ i, u i ∈ 𝒪) (hz𝒪 : ∀ i, z i ∈ 𝒪) (he𝒪 : ∀ i, e i ∈ 𝒪)
    (hc : Ring.inverse (star u ⬝ᵥ splitGram ϱ T *ᵥ e) ∈ 𝒪) :
    unitaryGroupOf.scaledEichler hJh hJu hu huz hτ e ∈ besselCongruenceSubgroup ϱ T 𝒪 1 := by
  refine mem_besselCongruenceSubgroup_one_of_mem_matrix h𝒪 hJu ?_
  rw [unitaryGroupOf.val_scaledEichler]
  exact scaledEichlerMatrix_mem_matrix h𝒪 hJ hτ𝒪 hu𝒪 hz𝒪 he𝒪 hc

end TauCeti
