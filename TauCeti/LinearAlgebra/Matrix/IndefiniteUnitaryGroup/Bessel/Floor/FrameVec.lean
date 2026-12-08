/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic

/-!
# The isotropic frame of the split form as a flag

On the basis `e₀, …, e_{ϱ-1}, x_i (i ∈ κ), z, e*₀, …, e*_{ϱ-1}` of the split form
`TauCeti.splitGram ϱ T`, the isotropic frame vectors `e_b`, `b < ϱ`, extended by `e_b = 0` for
`b ≥ ϱ`, form the family `TauCeti.splitFrameVec` indexed by `ℕ`. This file records how the floor
groups move vectors relative to the spans `⟨e_c : c < l⟩` of this flag.

## Main definitions

* `TauCeti.splitFrameVec R ϱ κ`: the frame vectors `e_b`, `b : ℕ`.

## Main results

* `TauCeti.star_splitFrameVec_dotProduct_splitGram_mulVec`: the pairing with `e_b` reads off the
  coordinate at `e*_b`.
* `TauCeti.mem_span_splitFrameVec_of_forall`: a vector supported on the rows `e_c`, `c < l`, lies
  in the span of the `e_c`, `c < l`.
* `TauCeti.mulVec_sub_mem_span_splitFrameVec_of_mem_unipotentBelow`: an element `u` of
  `𝒩_{<j}` (`TauCeti.unipotentBelow`) moves a vector orthogonal to the `e_b`, `b < j`, by an
  element of the span of these `e_b`.
* `TauCeti.mulVec_splitFrameVec_sub_mem_span_of_mem_partialUnitriangularSubgroup`: for `v ∈ Q_l`
  (`TauCeti.partialUnitriangularSubgroup`) and `a < l`, `v e_a - e_a` lies in the span of the
  `e_c`, `c < a`.

## Provenance

These lemmas are steps of the bound on the inverse of an element of `𝒩_{<j}`,
`New.Floors.Size.hasMatrixSize_inv_of_mem_unipotentBelow` in
`src/New/Spanning/Frames/TwoGauges.lean` of the Lean project
https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0) at commit `bc0e48a9c6`,
which descends from https://github.com/lsernau/grh-lean.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)

variable (R ϱ κ) in
/-- The isotropic frame vectors `e_b = Pi.single (.inl b) 1`, `b < ϱ`, of the split form, as a
family indexed by `ℕ`. For `b ≥ ϱ`, `e_b = 0`. -/
def splitFrameVec (b : ℕ) : BesselIndex ϱ κ → R :=
  if h : b < ϱ then Pi.single (.inl ⟨b, h⟩) 1 else 0

omit [StarRing R] [Fintype κ] in
/-- Below `ϱ`, the frame vector `e_b` is the basis vector at the index `.inl b`. -/
@[simp]
theorem splitFrameVec_of_lt {b : ℕ} (hb : b < ϱ) :
    splitFrameVec R ϱ κ b = Pi.single (.inl ⟨b, hb⟩) 1 :=
  by simp [splitFrameVec, hb]

omit [StarRing R] [Fintype κ] in
/-- From `ϱ` on, the frame vector `e_b` is `0`. -/
@[simp]
theorem splitFrameVec_of_le {b : ℕ} (hb : ϱ ≤ b) : splitFrameVec R ϱ κ b = 0 := by
  simp [splitFrameVec, not_lt.mpr hb]

/-- The pairing with the frame vector `e_b` reads off the coordinate at `e*_b`. -/
theorem star_splitFrameVec_dotProduct_splitGram_mulVec {b : ℕ} (hb : b < ϱ)
    (v : BesselIndex ϱ κ → R) :
    star (splitFrameVec R ϱ κ b) ⬝ᵥ splitGram ϱ T *ᵥ v = v (.inr (.inr ⟨b, hb⟩)) := by
  rw [splitFrameVec_of_lt hb, star_single_inl_dotProduct_splitGram_mulVec]

omit [StarRing R] [Fintype κ] in
/-- A vector supported on the rows `e_c`, `c < l`, lies in the span of the frame vectors `e_c`,
`c < l`. -/
theorem mem_span_splitFrameVec_of_forall [Finite κ] {l : ℕ} {v : BesselIndex ϱ κ → R}
    (hv : ∀ k, v k ≠ 0 → ∃ c : Fin ϱ, (c : ℕ) < l ∧ k = .inl c) :
    v ∈ Submodule.span R (splitFrameVec R ϱ κ '' Set.Iio l) := by
  have := Fintype.ofFinite κ
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  by_cases hk : v k = 0
  · simp [hk]
  obtain ⟨c, hc, rfl⟩ := hv k hk
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, ?_⟩)
  ext m
  simp [Pi.single_apply, eq_comm]

/-- An element `u` of `𝒩_{<j}` moves a vector `ω` orthogonal to the `e_b`, `b < j`,
by an element of the span of these `e_b`. -/
theorem mulVec_sub_mem_span_splitFrameVec_of_mem_unipotentBelow {j : ℕ}
    {u : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ unipotentBelow ϱ T j)
    {ω : BesselIndex ϱ κ → R} (hω : ∀ b : Fin ϱ, (b : ℕ) < j → ω (.inr (.inr b)) = 0) :
    ⟪u⟫ *ᵥ ω - ω ∈ Submodule.span R (splitFrameVec R ϱ κ '' Set.Iio j) := by
  refine mem_span_splitFrameVec_of_forall fun k hk ↦ by_contra fun hne ↦ hk ?_
  simp only [not_exists, not_and] at hne
  -- Outside the rows `e_c`, `c < j`, the rows of `u` agree with those of `1` on the support of `ω`:
  -- the support lies at modified levels at most `ϱ`, and the row `k` at modified level `≥ ϱ`.
  have hk_lvl : ϱ ≤ if besselFloor k < j then splitLevel k else ϱ := by
    rcases k with c | (x | x) | c <;> simp only [besselFloor_inl, besselFloor_x, besselFloor_z,
      besselFloor_eStar, splitLevel_inl, splitLevel_middle, splitLevel_eStar] <;> split_ifs <;>
      first | omega | exact absurd rfl (hne c (by omega))
  rw [Pi.sub_apply, sub_eq_zero, ← congrFun (one_mulVec ω) k]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : ω m = 0
  · rw [hm, mul_zero, mul_zero]
  have hm_lvl : (if besselFloor m < j then splitLevel m else ϱ) ≤ ϱ := by
    rcases m with c | (x | x) | c <;> simp only [besselFloor_inl, besselFloor_x, besselFloor_z,
      besselFloor_eStar, splitLevel_inl, splitLevel_middle, splitLevel_eStar] <;> split_ifs <;>
      first | omega | exact absurd (hω c (by omega)) hm
  dsimp only
  rw [mem_unipotentBelow.1 hu k m (hm_lvl.trans hk_lvl)]

/-- For `v ∈ Q_l` and `a < l`, `v e_a - e_a` lies in the span of the `e_c`, `c < a`. -/
theorem mulVec_splitFrameVec_sub_mem_span_of_mem_partialUnitriangularSubgroup {l : ℕ}
    {v : unitaryGroupOf (splitGram ϱ T)} (hv : v ∈ partialUnitriangularSubgroup ϱ T l) {a : ℕ}
    (hal : a < l) :
    ⟪v⟫ *ᵥ splitFrameVec R ϱ κ a - splitFrameVec R ϱ κ a ∈
      Submodule.span R (splitFrameVec R ϱ κ '' Set.Iio a) := by
  obtain haϱ | haϱ := le_or_gt ϱ a
  · simp [splitFrameVec_of_le haϱ]
  refine mem_span_splitFrameVec_of_forall fun k hk ↦ ?_
  -- At the rows of level at least `a`, the column `e_a` of `v` is that of `1`.
  by_cases hka : a ≤ splitLevel k
  · refine absurd ?_ hk
    have h := apply_besselFrame_of_mem_partialUnitriangularSubgroup hv
      (b := (⟨a, haϱ⟩ : Fin ϱ).castSucc) hal hka
    rw [besselFrame_castSucc] at h
    simp [splitFrameVec_of_lt haϱ, h, Matrix.one_apply, Pi.single_apply]
  · obtain ⟨c, rfl⟩ := exists_eq_inl_of_splitLevel_lt (not_le.mp hka) haϱ.le
    exact ⟨c, by simpa using not_le.mp hka, rfl⟩

end TauCeti
