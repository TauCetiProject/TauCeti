/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
import TauCeti.Data.Matrix.Mul

/-!
# Near points for the floors of the split unitary group

Let `G` be the unitary group of the split form `TauCeti.splitGram ϱ T`, with frame vectors `f_b`
(`TauCeti.besselFrame`), and write `Q_j`, `H_j` for `TauCeti.partialUnitriangularSubgroup` and
`TauCeti.floorFixingSubgroup`. For a set `K ⊆ G`, a point `g` is **near (for the floor) at `j`**
if its orbit `Q_j g` meets `K`, that is, if `ξ g ∈ K` for some `ξ ∈ Q_j` (`TauCeti.IsFloorNear`,
`TauCeti.isFloorNear_iff`; unrelated to the nearness of filling data). The set `K` is arbitrary.

## Main results

* `TauCeti.isFloorNear_mul_iff`: nearness at `j` is invariant under `Q_j`.
* `TauCeti.IsFloorNear.mono`, `TauCeti.IsFloorNear.anti`: nearness grows with `K` and decreases
  with `j`; `TauCeti.isFloorNear_zero_iff`: at `j = 0`, where `Q_0 = G`
  (`TauCeti.partialUnitriangularSubgroup_zero`), only the nonemptiness of `K` matters.
* `TauCeti.IsFloorNear.of_floorFixingSubgroup_mul`: nearness passes from `x g` to `g` for
  `x ∈ H_j`.
* `TauCeti.apply_eStar_eStar_of_mem_partialUnitriangularSubgroup`,
  `TauCeti.apply_row_of_mem_floorFixingSubgroup`,
  `TauCeti.apply_besselFrame_of_mem_floorFixingSubgroup`: entries of elements of `Q_l` and `H_l`
  used by the Gram-size estimates at near points (`GramSize/Near.lean`); the last one says that
  for `σ ∈ H_b` and `s ∈ Q_{b+1}` the column `f_b` of `σ` vanishes on the floors below `b` and is
  that of `σ s` elsewhere.

## Provenance

These statements follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`: `New.Floors.PlaceData.IsNear` in
`src/New/Spanning/Frames/Levels.lean`, `New.Floors.PlaceData.isNear_mul_iff`,
`New.Floors.PlaceData.IsNear.anti` and `New.Floors.PlaceData.IsNear.of_floorGroup_mul` in
`src/New/Spanning/Frames/Correlations.lean`, and
`New.Floors.FloorGroups.floorGroup_apply_besselFrame` in
`src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean`. There the set `K` is a field of a place
datum; here it is an arbitrary set.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

/-- The group `Q_0` prescribes no entry: it is the whole unitary group. -/
@[simp]
theorem partialUnitriangularSubgroup_zero : partialUnitriangularSubgroup ϱ T 0 = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_partialUnitriangularSubgroup.2 fun _ _ _ h ↦ by omega

/-! ### Near points -/

/-- A point `g` is **near (for the floor) at `j`** for a set `K`: its orbit under `Q_j`, the right
coset `Q_j g` (`MulAction.orbit_subgroup_eq_rightCoset`), meets `K`. This is unrelated to the
nearness of filling data. -/
def IsFloorNear (K : Set (unitaryGroupOf (splitGram ϱ T))) (j : ℕ)
    (g : unitaryGroupOf (splitGram ϱ T)) : Prop :=
  (MulAction.orbit (partialUnitriangularSubgroup ϱ T j) g ∩ K).Nonempty

section IsFloorNear

variable {K K' : Set (unitaryGroupOf (splitGram ϱ T))} {i j : ℕ}
  {g x ξ : unitaryGroupOf (splitGram ϱ T)}

/-- A point `g` is near at `j` for `K` exactly when some `ξ ∈ Q_j` moves it into `K`. -/
theorem isFloorNear_iff :
    IsFloorNear K j g ↔ ∃ ξ ∈ partialUnitriangularSubgroup ϱ T j, ξ * g ∈ K :=
  ⟨fun ⟨_, ⟨ξ, hξ⟩, hK⟩ ↦ ⟨ξ, ξ.property, by subst hξ; exact hK⟩,
    fun ⟨ξ, hξ, hK⟩ ↦ ⟨_, ⟨⟨ξ, hξ⟩, rfl⟩, hK⟩⟩

/-- Nearness at `j` does not change under left multiplication by an element of `Q_j`. -/
@[simp]
theorem isFloorNear_mul_iff (hξ : ξ ∈ partialUnitriangularSubgroup ϱ T j) :
    IsFloorNear K j (ξ * g) ↔ IsFloorNear K j g :=
  Iff.of_eq <| congrArg (fun O ↦ (O ∩ K).Nonempty)
    (MulAction.orbit_smul (⟨ξ, hξ⟩ : partialUnitriangularSubgroup ϱ T j) g)

/-- Nearness for `K` implies nearness for every larger set `K'`. -/
theorem IsFloorNear.mono (h : IsFloorNear K j g) (hKK' : K ⊆ K') : IsFloorNear K' j g :=
  Set.Nonempty.mono (Set.inter_subset_inter_right _ hKK') h

/-- A point near at `i` is near at every `j ≤ i`, since the groups `Q_j` decrease. -/
theorem IsFloorNear.anti (h : IsFloorNear K i g) (hji : j ≤ i) : IsFloorNear K j g :=
  let ⟨ξ, hξ, hK⟩ := isFloorNear_iff.1 h
  isFloorNear_iff.2 ⟨ξ, partialUnitriangularSubgroup_antitone hji hξ, hK⟩

/-- If `x ∈ H_j` and `x g` is near at some `i ≥ j`, then `g` is near at `j`. -/
theorem IsFloorNear.of_floorFixingSubgroup_mul (h : IsFloorNear K i (x * g))
    (hx : x ∈ floorFixingSubgroup ϱ T j) (hji : j ≤ i) : IsFloorNear K j g :=
  (isFloorNear_mul_iff (floorFixingSubgroup_le_partialUnitriangularSubgroup j hx)).mp (h.anti hji)

/-- At floor `0`, where `Q_0` is the whole group, a point is near `K` exactly when `K` is
nonempty. -/
@[simp]
theorem isFloorNear_zero_iff : IsFloorNear K 0 g ↔ K.Nonempty :=
  ⟨fun h ↦ Set.Nonempty.mono Set.inter_subset_right h, fun ⟨y, hy⟩ ↦ isFloorNear_iff.2
    ⟨y * g⁻¹, by simp, by rwa [inv_mul_cancel_right]⟩⟩

end IsFloorNear

/-! ### Entries of the floor groups -/

/-- For `s ∈ Q_l` and `b ≤ a` with `b < l`, the entry `(e*_b, e*_a)` of `s` is that of `1`. -/
theorem apply_eStar_eStar_of_mem_partialUnitriangularSubgroup {l : ℕ}
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ partialUnitriangularSubgroup ϱ T l)
    {a b : Fin ϱ} (hb : (b : ℕ) < l) (hba : b ≤ a) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R)
        (.inr (.inr b)) (.inr (.inr a)) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) (.inr (.inr b)) (.inr (.inr a)) :=
  apply_eStar_of_mem_partialUnitriangularSubgroup hs hb fun _ hc h ↦
    (Fin.lt_def.2 hc).not_ge (Sum.inr_injective (Sum.inr_injective h) ▸ hba)

/-- For `l ≤ ϱ`, the rows of floor below `l` of an element of `H_l` are those of `1`. -/
theorem apply_row_of_mem_floorFixingSubgroup {l : ℕ} (hl : l ≤ ϱ)
    {s : unitaryGroupOf (splitGram ϱ T)} (hs : s ∈ floorFixingSubgroup ϱ T l)
    {k : BesselIndex ϱ κ} (hk : besselFloor k < l) (j : BesselIndex ϱ κ) :
    ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k j =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k j := by
  rcases k with c | (r | ⟨⟩) | c
  · exact apply_inl_row_of_mem_floorFixingSubgroup hs (by simpa using hk) j
  · simp only [besselFloor_x] at hk; omega
  · simp only [besselFloor_z] at hk; omega
  · exact apply_eStar_of_mem_floorFixingSubgroup hs (by simpa using hk) j

/-- For `σ ∈ H_b` and `s ∈ Q_{b+1}`, the column `f_b` of `σ` vanishes in the rows of floor below
`b` and is that of `σ s` in the other rows. -/
theorem apply_besselFrame_of_mem_floorFixingSubgroup {b : Fin (ϱ + 1)}
    {σ s : unitaryGroupOf (splitGram ϱ T)} (hσ : σ ∈ floorFixingSubgroup ϱ T b)
    (hs : s ∈ partialUnitriangularSubgroup ϱ T (b + 1)) (k : BesselIndex ϱ κ) :
    ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k
        (besselFrame b) = if besselFloor k < b then 0 else
      (((σ * s : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) R) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) k (besselFrame b) := by
  have hb := b.is_le
  split_ifs with hk
  · rw [apply_row_of_mem_floorFixingSubgroup (by omega) hσ hk,
      Matrix.one_apply_ne fun h ↦ by rw [h, besselFloor_besselFrame] at hk; omega]
  have hcol {m : BesselIndex ϱ κ} (hm : (b : ℕ) ≤ splitLevel m) :=
    apply_besselFrame_of_mem_partialUnitriangularSubgroup hs (Nat.lt_succ_self b) hm
  -- `v = s f_b - f_b` lives on the `e_c` with `c < b`, whose columns `σ ∈ H_b` fixes
  have hv : ((σ : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) *ᵥ
      (fun m ↦ ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) m
        (besselFrame b) - (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) m (besselFrame b)) =
      fun m ↦ ((s : GL (BesselIndex ϱ κ) R) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) m
        (besselFrame b) - (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R) m (besselFrame b) :=
    mulVec_eq_self_of_forall fun m hm i ↦ by
      have hlt : splitLevel m < b := not_le.1 fun h ↦ hm (sub_eq_zero.2 (hcol h))
      obtain ⟨c, rfl⟩ := exists_eq_inl_of_splitLevel_lt hlt hb
      exact (mem_floorFixingSubgroup ϱ T).1 hσ i _ (by simpa using hlt)
  have h := congrFun hv k
  simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Matrix.mul_apply,
    Matrix.mul_one] at h
  rw [hcol (le_splitLevel_of_forall_inl hb fun c hc ↦ by subst hc; simpa using hk), sub_self,
    sub_eq_zero] at h
  rw [Subgroup.coe_mul, Units.val_mul, h]

end TauCeti
