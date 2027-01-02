/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Box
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

open Set Filter Topology TauCeti.PDE
open scoped NNReal Pointwise

namespace TauCeti

variable {ι : Type*} [Finite ι]

/-- Extend the cube across the faces meeting the orthant corner, keeping the other
coordinates centred at `1/2`. -/
private theorem exists_box_inter_orthant (s : Set ι) :
    ∃ (c : EuclideanSpace ℝ ι) (B : Set (EuclideanSpace ℝ ι)),
      IsOpen B ∧ Bornology.IsBounded B ∧ c ∈ B ∧
      (∀ i ∈ s, c i = 0) ∧ B ∩ {z | ∀ i ∈ s, 0 < z i} = boxDomain (ι := ι) 0 1 := by
  classical
  let a : ι → ℝ := fun i ↦ if i ∈ s then -1 else 0
  refine ⟨WithLp.toLp 2 (fun i ↦ if i ∈ s then 0 else 1 / 2), boxDomain a 1,
    (boxDomain a 1).isOpen, isBounded_boxDomain a 1, mem_boxDomain.mpr ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ s <;> norm_num [a, hi]
  · intro i hi
    simp [hi]
  · ext z
    simp only [mem_inter_iff, mem_ofPred_eq, SetLike.mem_coe, mem_boxDomain, mem_Ioo,
      Pi.zero_apply, Pi.one_apply]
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
theorem Homeomorph.exists_image_boxDomain_zero_one_of_orthant {ι F : Type*} [Fintype ι]
    [PseudoMetricSpace F] (e : EuclideanSpace ℝ ι ≃ₜ F) {K K' : ℝ≥0}
    (he : LipschitzWith K e) (he' : LipschitzWith K' e.symm) {Ω W : Set F} {s : Set ι}
    (hΩ : ∀ᶠ y in 𝓝 0, e y ∈ Ω ↔ ∀ i ∈ s, 0 < y i) (hW : W ∈ 𝓝 (e 0)) :
    ∃ (U : Set F) (Φ : EuclideanSpace ℝ ι ≃ₜ F) (r : ℝ≥0),
      IsOpen U ∧ Bornology.IsBounded U ∧ e 0 ∈ U ∧ U ⊆ W ∧ 0 < r ∧
      LipschitzWith (K * r) Φ ∧ LipschitzWith (K' / r) Φ.symm ∧
      Φ '' (boxDomain (ι := ι) 0 1 : Set _) = U ∩ Ω := by
  obtain ⟨c, B, hBo, hBb, hc, hcs, hB⟩ := exists_box_inter_orthant s
  have ht := (IsometryEquiv.subRight c).isometry.lipschitzWith
  have hsmall := eventually_singleton_add_smul_subset (𝕜 := ℝ) (ht.isBounded_image hBb)
    (inter_mem hΩ (e.continuous.continuousAt hW))
  obtain ⟨r, hr, hsub⟩ := (eventually_mem_nhdsWithin.and
    (hsmall.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have hr' : 0 < r := hr
  let Φ := ((Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero r hr'.ne')).trans e
  have hΦ : LipschitzWith (K * ‖r‖₊) (fun z ↦ Φ z) := by
    simpa [Φ, Function.comp_def] using he.comp ((lipschitzWith_smul r).comp ht)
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
  · -- Expose the application so simp can evaluate the inverse of the composite homeomorphism.
    change LipschitzWith _ (fun z ↦ Φ.symm z)
    simpa [Φ, Function.comp_def, div_eq_inv_mul] using
      (IsometryEquiv.subRight c).symm.isometry.lipschitzWith.comp
        ((lipschitzWith_smul r⁻¹).comp he')
  · rw [← hB, ← image_inter_preimage]
    exact congrArg (Φ '' ·) (inter_congr_left (fun z hz ↦ (hmem z hz.1).1.mp hz.2)
      (fun z hz ↦ (hmem z hz.1).1.mpr hz.2))
