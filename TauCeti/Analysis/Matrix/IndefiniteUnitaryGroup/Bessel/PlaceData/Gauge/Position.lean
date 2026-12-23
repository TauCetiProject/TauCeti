/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.Gauge
import TauCeti.LinearAlgebra.Matrix.GramSize.StableProducts
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Unipotent

/-!
# Bounds for positions from a gauge

Let `F` be a place datum with a gauge `Γ`, and let `x` and `y` be points such that `x` and `x y`
have translates by the Bessel unipotent group that lie in the box and are close to each other. If
every `e_a` has a unit of bounded inverse among its stable products at `x` and `x y`, that is, no
`e_a` is deep, then `y` is close to `1` modulo the level. For the first `j` of the `e_a` such units
also come from two heads of length `j`.

## Main results

* `TauCeti.PlaceData.Gauge.exists_mem_matsOfSize_of_isFloorNear`: one translate bounds the sizes of
  `g` and `w_p⁻¹ g`.
* `TauCeti.PlaceData.Gauge.lengthsDifferLe_of_mem_besselU`: the lengths read at two points with
  close Bessel translates.
* `TauCeti.PlaceData.Gauge.inv_level_smul_sub_one_mem_matsOfSize_of_forall_stableProducts`,
  `TauCeti.PlaceData.Gauge.inv_level_smul_sub_one_mem_matsOfSize_of_isHead`: the bounds for the
  position.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/New/Spanning/Frames/Depth.lean` (`New.Floors.Gauge.exists_hasMatrixSize_of_isNear`,
`New.Floors.Gauge.gaugesDifferLe_last_quotient_of_close`,
`New.Floors.Gauge.hasMatrixSize_sub_one_of_forall_stableProducts`,
`New.Floors.Gauge.hasMatrixSize_sub_one_of_stableProducts`).
-/

public section

open MeasureTheory Matrix

namespace TauCeti.PlaceData.Gauge

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} {F : PlaceData P ϱ hT ι m} (Γ : F.Gauge) {j : ℕ}
  {p q : ℕ → Aˣ} {g x y : unitaryGroupOf (splitGram ϱ T)}

/-- The matrix of an element of the split unitary group. -/
local notation "⟪" x "⟫" =>
  (((x : unitaryGroupOf (splitGram ϱ T)) : GL (BesselIndex ϱ κ) A) :
    Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) A)

/-- **One translate bounds `g` and `w_p⁻¹ g`.** Let `j ≤ ϱ`, let `p` be a head of length `j`, and
let `g` and `w_p⁻¹ g` be near the box at `j`. Then some `σ` that fixes the basis vectors of floor
below `j` moves `g` to an element of size `60 (ϱ + 1)²` and `w_p⁻¹ g` to one of size
`99 (ϱ + 1)²`. -/
theorem exists_mem_matsOfSize_of_isFloorNear (hj : j ≤ ϱ) (hp : Γ.IsHead j p)
    (hg : IsFloorNear F.box j g)
    (hpg : IsFloorNear F.box j ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g)) :
    ∃ σ ∈ floorFixingSubgroup ϱ T j, ⟪σ * g⟫ ∈ Γ.matsOfSize (60 * (ϱ + 1) ^ 2) ∧
      ⟪σ * ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * g)⟫ ∈
        Γ.matsOfSize (99 * (ϱ + 1) ^ 2) := by
  obtain ⟨ξ, hξ, h_box⟩ := isFloorNear_iff.1 hg
  obtain ⟨σ, hσ, ν, hν, rfl⟩ := exists_mem_floorFixingSubgroup_mul_mem_unipotentBelow hT hξ
  set w := splitWeylElement j (fun a : Fin ϱ ↦ p a) T
  -- `σ` commutes with `w_p` and normalises `𝒩_{<j}`
  have h_comm : σ * (w⁻¹ * g) = w⁻¹ * (σ * g) := by
    rw [← mul_assoc, ← mul_assoc, (commute_splitWeylElement _ hσ).inv_left.eq]
  obtain ⟨η, hη, h_box'⟩ := isFloorNear_iff.1 <|
    (isFloorNear_mul_iff (floorFixingSubgroup_le_partialUnitriangularSubgroup j hσ)).2 hpg
  rw [h_comm, ← mul_assoc] at h_box'
  refine ⟨σ, hσ, ?_⟩
  rw [h_comm]
  refine GramSize.IsHead.mem_matsOfSize_of_splitWeylElement Γ.toGramSize hT F.isUnit_gram hj hp
    hη (Γ.mem_matsOfSize_of_mem_box h_box')
    (conj_mem_unipotentBelow_of_mem_floorFixingSubgroup hσ hν) (Γ.mem_matsOfSize_of_mem_box ?_)
  simpa [mul_assoc] using h_box

/-- **Close Bessel translates have close lengths.** Let `u` and `v` lie in the Bessel unipotent
group, let `v y` lie in the box, and let `(v y - u x) / M` have size `2` for the level `M`. Then the
lengths read at `x` and at `y` differ by at most size `9` on `Y^(ϱ)`, modulo `M`. -/
theorem lengthsDifferLe_of_mem_besselU {u v : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (hv : v ∈ besselU ϱ T) (hy : v * y ∈ F.box)
    (h_close : ((F.level⁻¹ : Aˣ) : A) • (⟪v * y⟫ - ⟪u * x⟫) ∈ Γ.matsOfSize 2) :
    Γ.LengthsDifferLe (GramSize.splitFrameVec A ϱ κ) ϱ F.level (x : GL (BesselIndex ϱ κ) A) y
      9 := by
  -- the lift is `v⁻¹ u ω`, and `x⁻¹ ω - y⁻¹ v⁻¹ u ω = (v y)⁻¹ (v y - u x) x⁻¹ ω`
  refine GramSize.lengthsDifferLe_iff.2 fun i ω hω hω_len ↦ GramSize.agreesWithLift_iff.2
    ⟨⟪v⁻¹ * u⟫ *ᵥ ω, ?_, ?_⟩
  · have h_mem : v⁻¹ * u ∈ unipotentBelow ϱ T ϱ := by
      rw [unipotentBelow_eq_besselU le_rfl]
      exact mul_mem (inv_mem hv) hu
    rw [← neg_sub]
    refine neg_mem (GramSize.mulVec_sub_mem_span_splitFrameVec_of_mem_unipotentBelow h_mem
      fun b hb ↦ ?_)
    rw [← hω b hb, GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec hb]
  · have h_inv : ⟪(v * y)⁻¹⟫ ∈ Γ.matsOfSize 5 :=
      Γ.inv_mem_matsOfSize_of_mem_unitaryGroupOf (isUnit_splitGram ϱ F.isUnit_gram)
        (v * y).property (Γ.mem_matsOfSize_of_mem_box hy)
    have h := Γ.mulVec_mem_vecsOfSize (Γ.mul_mem_matsOfSize h_inv h_close)
      (GramSize.lengthLeAt_iff.1 hω_len)
    have h_eq : ⟪(v * y)⁻¹⟫ * (⟪v * y⟫ - ⟪u * x⟫) * ⟪x⁻¹⟫ = ⟪x⁻¹⟫ - ⟪y⁻¹⟫ * ⟪v⁻¹ * u⟫ := by
      have h₁ : (v * y)⁻¹ * (v * y) * x⁻¹ = x⁻¹ := by group
      have h₂ : (v * y)⁻¹ * (u * x) * x⁻¹ = y⁻¹ * (v⁻¹ * u) := by group
      rw [Matrix.mul_sub, Matrix.sub_mul]
      simp only [← Units.val_mul, ← Subgroup.coe_mul, h₁, h₂]
    refine Γ.vecsOfSize_monotone (show 5 + 2 + 1 + i + 1 ≤ i + 9 by omega) ?_
    convert h using 1
    rw [Matrix.mul_smul, smul_mulVec, mulVec_mulVec]
    congr 1
    simp only [← Subgroup.coe_inv]
    rw [mulVec_mulVec, h_eq, sub_mulVec]

/-- **Units among the stable products bound the position.** Let `u x` and `v x y` lie in the box for
some `u`, `v` in the Bessel unipotent group, and let their difference be the level `M` times a
matrix of size `2`. If for every `a` the stable products of `e_a` at `x` and `x y` contain a unit
whose inverse has size `1`, then `(y - 1) / M` has size `99 (ϱ + 1)`. -/
theorem inv_level_smul_sub_one_mem_matsOfSize_of_forall_stableProducts
    {u v : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) (hv : v ∈ besselU ϱ T)
    (hx : u * x ∈ F.box) (hxy : v * (x * y) ∈ F.box)
    (h_close : ((F.level⁻¹ : Aˣ) : A) • (⟪v * (x * y)⟫ - ⟪u * x⟫) ∈ Γ.matsOfSize 2)
    (h_unit : ∀ a : Fin ϱ, ∃ c : Aˣ, (c : A) ∈ stableProducts (splitGram ϱ T)
      (GramSize.splitFrameVec A ϱ κ) F.closePairs a (x : GL (BesselIndex ϱ κ) A) y ∧
        ((c⁻¹ : Aˣ) : A) ∈ Γ.ofSize 1) :
    ((F.level⁻¹ : Aˣ) : A) • (⟪y⟫ - 1) ∈ Γ.matsOfSize (99 * (ϱ + 1)) := by
  have h_near {u z : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) (hz : u * z ∈ F.box) :
      IsFloorNear F.box ϱ z :=
    isFloorNear_iff.2 ⟨u, besselU_le_partialUnitriangularSubgroup ϱ hu, hz⟩
  have h_len {z : unitaryGroupOf (splitGram ϱ T)} (hz : IsFloorNear F.box ϱ z) {a : ℕ}
      (ha : a < ϱ) : Γ.InducedLengthLe (GramSize.splitFrameVec A ϱ κ) a
        (z : GL (BesselIndex ϱ κ) A) 5 (GramSize.splitFrameVec A ϱ κ a) :=
    (GramSize.isBalanced_iff.1 (Γ.isBalanced_of_isFloorNear hz (a := ⟨a, ha⟩) ha)).1
  have h := GramSize.smul_sub_one_mem_matsOfSize_of_forall_stableProducts (S := Γ.toGramSize)
    (e := GramSize.splitFrameVec A ϱ κ) (C := F.closePairs) (ρ := F.level) (i := 1) (k := 1)
    (m := 5) (isHermitian_hyperbolicGram hT) (isUnit_splitGram ϱ F.isUnit_gram) x.property
    y.property F.star_level Γ.level_mem_ofSize (j := ϱ)
    (fun b hb c hc ↦ by
      rw [GramSize.star_splitFrameVec_dotProduct_splitGram_mulVec hb]
      exact GramSize.apply_eq_zero_of_mem_span_splitFrameVec (l := ϱ)
        (Submodule.subset_span ⟨c, hc, rfl⟩) (by simp))
    (fun ω₁ ω₂ hω ↦ ⟨Γ.fst_mem_vecsOfSize hω, Γ.inv_level_smul_sub_mem_vecsOfSize hω⟩)
    (fun a ha ↦ ⟨h_len (h_near hu hx) ha, h_len (h_near hv hxy) ha⟩)
    (fun a ha ↦ h_unit ⟨a, ha⟩) (Γ.lengthsDifferLe_of_mem_besselU hu hv hxy h_close)
  exact Γ.matsOfSize_monotone (by rw [show max 5 (1 + 1) = 5 from rfl]; omega) h

/-- **Heads and shallow floors bound the position.** Let `u x` and `v x y` lie in the box for some
`u`, `v` in the Bessel unipotent group, and let their difference be the level `M` times a matrix of
size `2`. Let `p` and `q` be heads of length `j` for a second gauge `S`, with `w_p⁻¹ x` and
`w_q⁻¹ x y` near the box at `j`. If `j ≠ 0`, let `1 / M` have size `1` for `S`, and let the numbers
of size `10 (ϱ + 1)` for `S` have size `1` for `Γ`. If for every `a ≥ j` the stable products of
`e_a` at `x` and `x y` contain a unit whose inverse has size `1`, then `(y - 1) / M` has size
`99 (ϱ + 1)`. -/
theorem inv_level_smul_sub_one_mem_matsOfSize_of_isHead (S : F.Gauge)
    (hp : S.IsHead j p) (hq : S.IsHead j q) (hM : j ≠ 0 → ((F.level⁻¹ : Aˣ) : A) ∈ S.ofSize 1)
    (hS : j ≠ 0 → S.ofSize (10 * (ϱ + 1)) ⊆ Γ.ofSize 1)
    {u v : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) (hv : v ∈ besselU ϱ T)
    (hx : u * x ∈ F.box) (hxy : v * (x * y) ∈ F.box)
    (h_close : ((F.level⁻¹ : Aˣ) : A) • (⟪v * (x * y)⟫ - ⟪u * x⟫) ∈ Γ.matsOfSize 2)
    (hxp : IsFloorNear F.box j ((splitWeylElement j (fun a : Fin ϱ ↦ p a) T)⁻¹ * x))
    (hxyq : IsFloorNear F.box j ((splitWeylElement j (fun a : Fin ϱ ↦ q a) T)⁻¹ * (x * y)))
    (h_unit : ∀ a : Fin ϱ, j ≤ a → ∃ c : Aˣ, (c : A) ∈ stableProducts (splitGram ϱ T)
      (GramSize.splitFrameVec A ϱ κ) F.closePairs a (x : GL (BesselIndex ϱ κ) A) y ∧
        ((c⁻¹ : Aˣ) : A) ∈ Γ.ofSize 1) :
    ((F.level⁻¹ : Aˣ) : A) • (⟪y⟫ - 1) ∈ Γ.matsOfSize (99 * (ϱ + 1)) := by
  -- below `j` the heads provide the units, from `j` on the hypothesis `h_unit` does
  refine Γ.inv_level_smul_sub_one_mem_matsOfSize_of_forall_stableProducts hu hv hx hxy h_close
    fun a ↦ ?_
  obtain ha | ha := le_or_gt j a
  · exact h_unit a ha
  have hj : j ≠ 0 := by omega
  obtain ⟨c, hc, hc_size⟩ := S.exists_unit_mem_stableProducts (hM hj) hp hq
    (isFloorNear_iff.2 ⟨u, besselU_le_partialUnitriangularSubgroup j hu, hx⟩)
    (isFloorNear_iff.2 ⟨v, besselU_le_partialUnitriangularSubgroup j hv, hxy⟩) hxp hxyq ha
  exact ⟨c, hc, hS hj hc_size⟩

end TauCeti.PlaceData.Gauge
