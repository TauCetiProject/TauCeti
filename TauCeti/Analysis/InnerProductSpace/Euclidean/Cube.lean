/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Cubical neighbourhoods in orthant charts

A bi-Lipschitz chart in which a domain agrees locally with an open orthant gives arbitrarily
small neighbourhoods whose intersections with the domain are images of the open unit cube.
The empty set of constrained coordinates gives interior neighbourhoods, and one constrained
coordinate gives patches at a flattened Lipschitz boundary. The maps on the cube extend to
ambient homeomorphisms with explicit bounds in both directions.
-/

public section

open Set Filter Topology TopologicalSpace
open scoped NNReal Pointwise

namespace TauCeti

/-- The open unit cube in real Euclidean space, with every coordinate in `(0, 1)`. -/
def openUnitCube (ι : Type*) [Finite ι] : Opens (EuclideanSpace ℝ ι) where
  carrier := {z | ∀ i, z i ∈ Ioo (0 : ℝ) 1}
  is_open' := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)

variable {ι : Type*} [Finite ι]

@[simp]
theorem mem_openUnitCube {z : EuclideanSpace ℝ ι} :
    z ∈ openUnitCube ι ↔ ∀ i, z i ∈ Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- Extend the cube across the faces meeting the orthant corner, keeping the other
coordinates centred at `1/2`. -/
private theorem exists_box_inter_orthant (s : Set ι) :
    ∃ (c : EuclideanSpace ℝ ι) (B : Set (EuclideanSpace ℝ ι)),
      IsOpen B ∧ Bornology.IsBounded B ∧ c ∈ B ∧
      (∀ i ∈ s, c i = 0) ∧ B ∩ {z | ∀ i ∈ s, 0 < z i} = openUnitCube ι := by
  classical
  let := Fintype.ofFinite ι
  let a : ι → ℝ := fun i ↦ if i ∈ s then -1 else 0
  let B : Set (EuclideanSpace ℝ ι) := {z | ∀ i, z i ∈ Ioo (a i) 1}
  refine ⟨WithLp.toLp 2 (fun i ↦ if i ∈ s then 0 else 1 / 2), B, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [B, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  · have h := (EuclideanSpace.equiv ι ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun i ↦ isCompact_Icc (a := a i) (b := 1))
    exact h.isBounded.subset fun z hz ↦ mem_univ_pi.mpr fun i ↦ Ioo_subset_Icc_self (hz i)
  · intro i
    by_cases hi : i ∈ s <;> norm_num [a, hi]
  · intro i hi
    simp [hi]
  · ext z
    simp only [mem_inter_iff, B, mem_ofPred_eq, SetLike.mem_coe, mem_openUnitCube, mem_Ioo]
    constructor
    · rintro ⟨hz, hs⟩ i
      refine ⟨?_, (hz i).2⟩
      by_cases hi : i ∈ s
      · exact hs i hi
      · simpa [a, hi] using (hz i).1
    · intro hz
      have ha (i) : a i ≤ 0 := by unfold a; split <;> norm_num
      exact ⟨fun i ↦ ⟨(ha i).trans_lt (hz i).1, (hz i).2⟩, fun i _ ↦ (hz i).1⟩

end TauCeti

open TauCeti

/-- In a bi-Lipschitz chart `e` where membership in `Ω` near the origin is positivity in
the coordinates of `s`, one can cut out an image of the open unit cube inside any prescribed
neighbourhood of `e 0`. At scale `r`, the forward and inverse bounds are `K * r` and `K' / r`. -/
theorem Homeomorph.exists_image_openUnitCube_of_orthant {ι F : Type*} [Fintype ι]
    [PseudoMetricSpace F] (e : EuclideanSpace ℝ ι ≃ₜ F) {K K' : ℝ≥0}
    (he : LipschitzWith K e) (he' : LipschitzWith K' e.symm) {Ω W : Set F} {s : Set ι}
    (hΩ : ∀ᶠ y in 𝓝 0, e y ∈ Ω ↔ ∀ i ∈ s, 0 < y i) (hW : W ∈ 𝓝 (e 0)) :
    ∃ (U : Set F) (Φ : EuclideanSpace ℝ ι ≃ₜ F) (r : ℝ≥0),
      IsOpen U ∧ Bornology.IsBounded U ∧ e 0 ∈ U ∧ U ⊆ W ∧ 0 < r ∧
      LipschitzWith (K * r) Φ ∧ LipschitzWith (K' / r) Φ.symm ∧
      Φ '' (openUnitCube ι : Set _) = U ∩ Ω := by
  obtain ⟨c, B, hBo, hBb, hc, hcs, hB⟩ := exists_box_inter_orthant s
  have ht := (IsometryEquiv.subRight c).isometry.lipschitzWith
  have hsmall := eventually_singleton_add_smul_subset (𝕜 := ℝ) (ht.isBounded_image hBb)
    (inter_mem hΩ (e.continuous.continuousAt hW))
  obtain ⟨r, hr, hsub⟩ := (eventually_mem_nhdsWithin.and
    (hsmall.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have hr' : 0 < r := hr
  let Φ := ((Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero r hr'.ne')).trans e
  have hΦ : LipschitzWith (K * ‖r‖₊) Φ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Φ, dist_smul₀, mul_assoc] using he.dist_le_mul (r • (x - c)) (r • (y - c))
  have hmem (z) (hz : z ∈ B) :
      (Φ z ∈ Ω ↔ ∀ i ∈ s, 0 < z i) ∧ Φ z ∈ W := by
    have hh := hsub (add_mem_add (mem_singleton (0 : EuclideanSpace ℝ ι))
      (smul_mem_smul_set (mem_image_of_mem (IsometryEquiv.subRight c) hz)))
    rw [zero_add] at hh
    refine ⟨hh.1.trans (forall₂_congr fun i hi ↦ ?_), hh.2⟩
    simp [hcs i hi, mul_pos_iff_of_pos_left hr']
  refine ⟨Φ '' B, Φ, ‖r‖₊, Φ.isOpenMap B hBo, hΦ.isBounded_image hBb,
    ⟨c, hc, by simp [Φ]⟩, image_subset_iff.mpr (fun z hz ↦ (hmem z hz).2),
    nnNorm_pos.mpr hr'.ne', hΦ, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Φ, dist_smul₀, div_eq_inv_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (he'.dist_le_mul x y) (norm_nonneg r⁻¹)
  · rw [← hB, ← image_inter_preimage]
    exact congrArg (Φ '' ·) (inter_congr_left (fun z hz ↦ (hmem z hz.1).1.mp hz.2)
      (fun z hz ↦ (hmem z hz.1).1.mpr hz.2))
