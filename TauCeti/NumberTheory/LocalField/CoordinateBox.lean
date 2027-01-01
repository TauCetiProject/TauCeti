/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.Data.Fintype.Order
import TauCeti.Order.Filter.Pi

/-!
# Coordinate boxes over a nonarchimedean local field

For a nonarchimedean local field `K`, an index type `ι` and `m : ℤ`, the coordinate box
`TauCeti.valuationBox K ι m = (P ^ m)^ι` is the additive subgroup of `ι → K` of the vectors
whose coordinates all lie in `P ^ m = {a | valuation K a ≤ uniformizer K ^ m}`. The boxes shrink
as `m` grows and are compact. On a finite index type they are open, form a neighbourhood basis
of `0` and exhaust the compact sets.
The name keeps these boxes apart from the real closed boxes `TauCeti.coordinateBox` of the
ACL files.

## Main definitions

* `TauCeti.valuationBox K ι m`: the coordinate box `(P ^ m)^ι`.

## Main results

* `TauCeti.hasBasis_nhds_zero_valuationBox`: the coordinate boxes form a neighbourhood basis
  of `0`.
* `TauCeti.isCompact_valuationBox`: coordinate boxes are compact.
* `IsCompact.exists_subset_valuationBox`: every compact set lies in some coordinate box.
* `TauCeti.smul_mem_valuationBox_iff`: `GL_ι(𝒪[K])` preserves the coordinate boxes.
-/

public section

open Filter Topology ValuativeRel Set

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {ι : Type*}

variable (K ι) in
/-- The **coordinate box** `(P ^ m)^ι` of the vectors in `ι → K` whose coordinates all lie in
`P ^ m = {a | valuation K a ≤ uniformizer K ^ m}`, as an additive subgroup. -/
noncomputable def valuationBox (m : ℤ) : AddSubgroup (ι → K) :=
  AddSubgroup.pi univ fun _ ↦ (valuation K).leAddSubgroup (uniformizer K ^ m)

/-- The coordinate box `(P ^ m)^ι` is the product of copies of `P ^ m`. -/
theorem coe_valuationBox (m : ℤ) :
    (valuationBox K ι m : Set (ι → K)) =
      univ.pi fun _ ↦ {a : K | valuation K a ≤ uniformizer K ^ m} := by
  simp [valuationBox, AddSubgroup.coe_pi, Valuation.coe_leAddSubgroup]

/-- Membership in a coordinate box, coordinate by coordinate. -/
@[simp]
theorem mem_valuationBox {m : ℤ} {x : ι → K} :
    x ∈ valuationBox K ι m ↔ ∀ i, valuation K (x i) ≤ uniformizer K ^ m := by
  simp [valuationBox, AddSubgroup.mem_pi, Valuation.mem_leAddSubgroup_iff]

/-- Coordinate boxes shrink as the level grows. -/
theorem valuationBox_anti : Antitone (valuationBox K ι) :=
  fun _ _ h _ hx ↦ mem_valuationBox.mpr fun i ↦ (mem_valuationBox.mp hx i).trans
    (uniformizer_zpow_anti h)

variable (K ι) in
/-- On a finite index type the coordinate boxes form a neighbourhood basis of `0`. -/
theorem hasBasis_nhds_zero_valuationBox [Finite ι] :
    (𝓝 (0 : ι → K)).HasBasis (fun _ : ℤ ↦ True) fun m ↦ (valuationBox K ι m : Set (ι → K)) := by
  simp_rw [coe_valuationBox]
  rw [nhds_pi]
  exact (hasBasis_nhds_zero_valuation_le_uniformizer_zpow K).pi_self_of_finite

/-- On a finite index type a coordinate box is open. -/
theorem isOpen_valuationBox [Finite ι] (m : ℤ) : IsOpen (valuationBox K ι m : Set (ι → K)) :=
  (valuationBox K ι m).isOpen_of_mem_nhds
    ((hasBasis_nhds_zero_valuationBox K ι).mem_of_mem (i := m) trivial)

/-- A coordinate box is compact. -/
theorem isCompact_valuationBox (m : ℤ) : IsCompact (valuationBox K ι m : Set (ι → K)) := by
  rw [coe_valuationBox]
  exact isCompact_univ_pi fun _ ↦ by
    simpa [Valuation.coe_leAddSubgroup] using isCompact_leAddSubgroup K (uniformizer K ^ m)

/-- On a finite index type every compact set lies in some coordinate box. -/
theorem _root_.IsCompact.exists_subset_valuationBox [Finite ι] {s : Set (ι → K)}
    (hs : IsCompact s) : ∃ m : ℤ, s ⊆ valuationBox K ι m := by
  choose n hn using fun i : ι ↦
    (hs.image (continuous_apply i)).exists_subset_setOf_valuation_le_uniformizer_zpow
  obtain ⟨m, hm⟩ := Finite.exists_ge n
  exact ⟨m, fun x hx ↦ mem_valuationBox.mpr fun i ↦ (hn i (mem_image_of_mem _ hx)).trans
    (uniformizer_zpow_anti (hm i))⟩

/-- The matrices in `GL_ι(𝒪[K])` preserve the coordinate boxes. -/
theorem smul_mem_valuationBox_iff [Fintype ι] [DecidableEq ι] {k : Matrix.GeneralLinearGroup ι K}
    (hk : k ∈ HeckeRing.GLn.integralGL 𝒪[K] K ι) {m : ℤ} {x : ι → K} :
    k • x ∈ valuationBox K ι m ↔ x ∈ valuationBox K ι m := by
  have key {k : Matrix.GeneralLinearGroup ι K} (hk : k ∈ HeckeRing.GLn.integralGL 𝒪[K] K ι)
      {x : ι → K} (hx : x ∈ valuationBox K ι m) : k • x ∈ valuationBox K ι m := by
    obtain ⟨k, rfl⟩ := hk
    refine mem_valuationBox.2 fun i ↦ ?_
    rw [Units.smul_def, Matrix.smul_eq_mulVec]
    refine (valuation K).map_sum_le fun j _ ↦ ?_
    rw [map_mul]
    exact (mul_le_mul' (k i j).property (mem_valuationBox.1 hx j)).trans_eq (one_mul _)
  exact ⟨fun h ↦ by simpa using key (inv_mem hk) h, key hk⟩

end TauCeti
