/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.NormalGeneration
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.NormBall
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.LocalRing.Module

/-!
# Reduction of theta norm balls and detection by dual-lattice coordinates

Let `D` be a positive Appell–Humbert datum on a full lattice `L ⊆ V`, `v : Valuation ℂ ℝ≥0` a
valuation with valuation ring `O = v.valuationSubring`, and `N : ℕ` a natural number with
`v N = 1` multiplying the dual lattice `L^⊥` into `L`. Given `f ∈ D.thetaSpace` and an `O`-linear
map `ballMap : W →ₗ[O] V → ℂ` with range `D.thetaBall v f`:

* `TauCeti.AppellHumbertData.IsPositive.finrank_reduction_eq`: when `f ≠ 0` has finite theta norm,
  `W` is finitely generated over `O`, `φ : O →+* k` is a surjection onto a field, and
  `reduction : W →ₛₗ[φ] Q` vanishes exactly where
  `thetaNorm L v D.form (ballMap w) < thetaNorm L v D.form f`, the `k`-span of the image of
  `reduction` has dimension `Module.finrank ℂ D.thetaSpace`.
* `TauCeti.AppellHumbertData.IsPositive.thetaNorm_lt_iff_coords`: for points `pt : I → V` meeting
  every class of `L^⊥ ⧸ L` and primitive integral scalings `scaled b` of `w ↦ ballMap w (pt b)`,
  `thetaNorm L v D.form (ballMap w₀) < thetaNorm L v D.form f ↔ ∀ b, v (scaled b w₀) < 1`.

## Provenance

Adapted from `New.ThetaTori.HasGoodReduction.finrank_reduction_eq` and
`New.ThetaTori.HasGoodReduction.thetaNorm_lt_iff_coords` in
`grh/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean` of `grh-lean`
(`https://github.com/lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `HasGoodReduction` and `IsAmpleType` to
`IsPositive` with universe-polymorphic `W`, and dropping `f ≠ 0` and finite-norm assumptions from
`thetaNorm_lt_iff_coords`.
-/

public section

noncomputable section

open Module Submodule Set Valuation IsLocalRing
open scoped ENNReal NNReal

namespace TauCeti.AppellHumbertData

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L] {D : AppellHumbertData L}
  {v : Valuation ℂ ℝ≥0} {N : ℕ} {f : V → ℂ}

/-- **Dimension of the reduction of a theta norm ball**: for a positive datum `D` on a full lattice
`L` with `v N = 1` mapping `L^⊥` into `L`, a nonzero `f ∈ D.thetaSpace` of finite theta norm, an
`O`-linear map `ballMap : W →ₗ[O] V → ℂ` from a finite `O`-module `W` with range `D.thetaBall v f`,
a surjective ring homomorphism `φ : O →+* k` onto a field, and `reduction : W →ₛₗ[φ] Q` vanishing
exactly where `thetaNorm L v D.form (ballMap w) < thetaNorm L v D.form f`, the `k`-span of the
image of `reduction` has dimension `Module.finrank ℂ D.thetaSpace`. -/
theorem IsPositive.finrank_reduction_eq (hD : D.IsPositive) (hN : v N = 1)
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L) (hf : f ∈ D.thetaSpace) (hf0 : f ≠ 0)
    (hf_top : thetaNorm L v D.form f ≠ ∞) {W : Type*} [AddCommGroup W]
    [Module v.valuationSubring W] [Module.Finite v.valuationSubring W]
    {ballMap : W →ₗ[v.valuationSubring] V → ℂ} (h_range : LinearMap.range ballMap = D.thetaBall v f)
    {k Q : Type*} [Field k] [AddCommGroup Q] [Module k Q] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ) {reduction : W →ₛₗ[φ] Q}
    (h_zero : ∀ w : W,
      reduction w = 0 ↔ thetaNorm L v D.form (ballMap w) < thetaNorm L v D.form f) :
    finrank k (span k (range reduction)) = finrank ℂ D.thetaSpace := by
  have h_flat : Flat v.valuationSubring (LinearMap.range ballMap) :=
    Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr (isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  have h_free : Free v.valuationSubring (LinearMap.range ballMap) := free_of_flat_of_isLocalRing
  have h_surj : RingHomSurjective φ := ⟨hφ⟩
  have h_flat_ℂ : Flat v.valuationSubring ℂ :=
    IsLocalization.flat ℂ (nonZeroDivisors v.valuationSubring)
  have hf_pos : 0 < thetaNorm L v D.form f :=
    thetaNorm_pos (differentiable_of_mem_thetaSpace hf).continuous hf0
  let b := finBasis v.valuationSubring (LinearMap.range ballMap)
  have h_span : span ℂ (LinearMap.range ballMap : Set (V → ℂ)) = D.thetaSpace := by
    refine span_eq_of_le _ (fun z hz ↦ (mem_thetaBall.mp (h_range.le hz)).1) fun g hg ↦ ?_
    obtain ⟨c, z, hz, rfl, -⟩ := hD.exists_eq_smul_mem_thetaBall hN hNL hf hf0 hg
    exact smul_mem _ c (subset_span (h_range.ge hz))
  have h_ker : LinearMap.ker ballMap ≤ LinearMap.ker reduction := fun w hw ↦ by
    simp [h_zero, LinearMap.mem_ker.mp hw, hf_pos]
  let red : W ⧸ LinearMap.ker ballMap →ₛₗ[φ] Q := (LinearMap.ker ballMap).liftQ reduction h_ker
  let e := ballMap.quotKerEquivRange.symm
  have h_image : LinearMap.range reduction = span k (range (red ∘ b.map e)) := by
    rw [← (LinearMap.ker ballMap).range_liftQ reduction h_ker, LinearMap.range_eq_map,
      ← (b.map e).span_eq, map_span, ← range_comp]
  have h_coord (t : LinearMap.range ballMap) (ht : red (e t) = 0)
      (i : Fin (finrank v.valuationSubring (LinearMap.range ballMap))) : φ (b.repr t i) = 0 := by
    obtain ⟨_, w, rfl⟩ := t
    have h_e : e ⟨ballMap w, w, rfl⟩ = (LinearMap.ker ballMap).mkQ w :=
      ballMap.quotKerEquivRange_symm_apply_image w ⟨w, rfl⟩
    replace ht : thetaNorm L v D.form (ballMap w) < thetaNorm L v D.form f := by
      simpa [red, h_e, h_zero] using ht
    obtain ⟨a, z, hz, hw, h_norm⟩ :=
      hD.exists_eq_smul_mem_thetaBall hN hNL hf hf0 (mem_thetaBall.mp (h_range.le ⟨w, rfl⟩)).1
    have ha : v a < 1 := ENNReal.coe_lt_one_iff.mp <|
      (ENNReal.mul_lt_mul_iff_left hf_pos.ne' hf_top).mp (by rwa [one_mul, ← h_norm])
    have ha_red : φ ⟨a, ha.le⟩ = 0 := (ker_eq_maximalIdeal φ hφ).ge (v.mem_maximalIdeal_iff.mpr ha)
    have h_repr : b.repr ⟨a • z, w, hw⟩ =
        (⟨a, ha.le⟩ : v.valuationSubring) • b.repr ⟨z, h_range.ge hz⟩ :=
      b.repr.map_smul ⟨a, ha.le⟩ ⟨z, h_range.ge hz⟩
    simp [hw, h_repr, ha_red]
  have h_indep : LinearIndependent k (red ∘ b.map e) := by
    rw [Fintype.linearIndependent_iff]
    refine (hφ.comp_left.comp b.equivFun.surjective).forall.mpr fun t ht i ↦ h_coord t ?_ i
    simpa [← map_smulₛₗ, ← map_smul, ← map_sum] using ht
  calc finrank k (span k (range reduction))
      = finrank v.valuationSubring (LinearMap.range ballMap) := by
        rw [← LinearMap.coe_range, span_eq, h_image, finrank_span_eq_card h_indep, Fintype.card_fin]
    _ = finrank ℂ (span ℂ (LinearMap.range ballMap : Set (V → ℂ))) := by simp
    _ = finrank ℂ D.thetaSpace := by rw [h_span]

/-- If `ballMap` maps onto `D.thetaBall v f` and some `ballMap c` has a unit scaled coordinate at a
point `x`, then `f ≠ 0` and `thetaNorm L v D.form f ≠ ∞`. -/
private theorem ne_zero_and_thetaNorm_ne_top_of_scaled {W : Type*} [AddCommGroup W]
    [Module v.valuationSubring W] {ballMap : W →ₗ[v.valuationSubring] V → ℂ}
    (h_range : LinearMap.range ballMap = D.thetaBall v f) {x : V} {s : ℂ} {c : W}
    (h_int : ∀ y ∈ D.thetaBall v f, v (y x / s) ≤ 1) (hc : v (ballMap c x / s) = 1) :
    f ≠ 0 ∧ thetaNorm L v D.form f ≠ ∞ := by
  have hcb := mem_thetaBall.mp (h_range.le ⟨c, rfl⟩)
  refine ⟨fun hf0 ↦ ?_, fun htop ↦ ?_⟩
  · have hc0 : ballMap c = 0 := by
      by_contra hne
      exact (thetaNorm_pos (differentiable_of_mem_thetaSpace hcb.1).continuous hne).not_ge
        (hcb.2.trans_eq (hf0 ▸ thetaNorm_zero))
    simp [hc0] at hc
  · have hv_nontriv : ∃ a : ℂ, 1 < v a := by
      by_contra hall
      have hle1 : ∀ z : ℂ, v z ≤ 1 := fun z ↦ not_lt.mp fun h ↦ hall ⟨z, h⟩
      have h1 : thetaNorm L v D.form f ≤ 1 := thetaNorm_le_iff.mpr fun t ↦ by
        rw [thetaSize_apply]; exact ENNReal.coe_le_coe.mpr (hle1 _)
      exact ENNReal.one_ne_top (top_le_iff.mp (htop ▸ h1))
    obtain ⟨a, ha⟩ := hv_nontriv
    have h_le := h_int (a • ballMap c)
      (mem_thetaBall.mpr ⟨D.thetaSpace.smul_mem a hcb.1, htop ▸ le_top⟩)
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, map_mul, hc, mul_one] at h_le
    exact ha.not_ge h_le

/-- **Coordinate detection of strict norm drop**: for a positive datum `D` on a full lattice `L`
with `v N = 1` mapping `L^⊥` into `L`, `f ∈ D.thetaSpace`, an `O`-linear map
`ballMap : W →ₗ[O] V → ℂ` with range `D.thetaBall v f`, points `pt : I → V` meeting every class of
`L^⊥ ⧸ L`, and primitive integral scalings `scaled b` of `w ↦ ballMap w (pt b)`, we have
`thetaNorm L v D.form (ballMap w₀) < thetaNorm L v D.form f ↔ ∀ b, v (scaled b w₀) < 1`. -/
theorem IsPositive.thetaNorm_lt_iff_coords (hD : D.IsPositive) (hN : v N = 1)
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L) (hf : f ∈ D.thetaSpace) {W : Type*}
    [AddCommGroup W] [Module v.valuationSubring W] {ballMap : W →ₗ[v.valuationSubring] V → ℂ}
    (h_range : LinearMap.range ballMap = D.thetaBall v f) {I : Sort*} {pt : I → V}
    (hpt_cover : ∀ u ∈ D.riemannForm.dualSubmodule L, ∃ b : I, pt b - u ∈ L)
    {scaled : I → W → v.valuationSubring}
    (h_scaled : ∀ b : I, ∃ s : ℂ,
      (∀ w : W, (scaled b w : ℂ) = ballMap w (pt b) / s) ∧ ∃ c : W, v (scaled b c) = 1)
    (w₀ : W) :
    thetaNorm L v D.form (ballMap w₀) < thetaNorm L v D.form f ↔ ∀ b : I, v (scaled b w₀) < 1 := by
  choose s hp_eq c hc using h_scaled
  have h_ball_mem (i : W) : ballMap i ∈ D.thetaBall v f := h_range.le ⟨i, rfl⟩
  have h_int (b : I) (y : V → ℂ) (hy : y ∈ D.thetaBall v f) : v (y (pt b) / s b) ≤ 1 := by
    obtain ⟨i, rfl⟩ := h_range.ge hy
    simpa [← hp_eq, v.mem_valuationSubring_iff] using (scaled b i).prop
  obtain ⟨b, hb⟩ : ∃ b : I, pt b ∈ L := by simpa using hpt_cover 0 (zero_mem _)
  obtain ⟨hf0, hf_top⟩ := ne_zero_and_thetaNorm_ne_top_of_scaled h_range (h_int b)
    (by rw [← hp_eq, hc])
  have hf_pos : 0 < thetaNorm L v D.form f :=
    thetaNorm_pos (differentiable_of_mem_thetaSpace hf).continuous hf0
  constructor
  · intro h_lt b'
    obtain ⟨γ, y, hy, h_eq, hγ⟩ :=
      hD.exists_eq_smul_mem_thetaBall hN hNL hf hf0 (mem_thetaBall.mp (h_ball_mem w₀)).1
    have hγ_lt : v γ < 1 := ENNReal.coe_lt_one_iff.mp <|
      (ENNReal.mul_lt_mul_iff_left hf_pos.ne' hf_top).mp (by rwa [one_mul, ← hγ])
    rw [show (scaled b' w₀ : ℂ) = γ * (y (pt b') / s b') by simp [hp_eq, h_eq, mul_div_assoc],
      map_mul]
    exact mul_lt_one_of_lt_of_le hγ_lt (h_int b' y hy)
  intro h_small
  by_contra h_norm
  let M : Submodule v.valuationSubring (V → ℂ) :=
    comap (((LinearMap.proj (R := ℂ) (pt b)).smulRight (s b)⁻¹).restrictScalars v.valuationSubring)
      (v.ltSubmodule 1)
  have h_mem_M (y : V → ℂ) : y ∈ M ↔ v (y (pt b) / s b) < 1 := Iff.rfl
  have h_shift_mem (u : V) (hu : u ∈ D.riemannForm.dualSubmodule L) :
      D.twistedTranslate u (ballMap w₀) ∈ M := by
    obtain ⟨d, hd⟩ := hpt_cover (pt b + u) (add_mem (D.le_dualSubmodule hb) hu)
    set l : L := ⟨pt d - (pt b + u), hd⟩
    have h_quasi (i : W) : ballMap i (pt d) = D.factor l (pt b + u) * ballMap i (pt b + u) := by
      simpa [l, add_sub_cancel] using
        apply_add_of_mem_thetaSpace (mem_thetaBall.mp (h_ball_mem i)).1 l (pt b + u)
    have h_cross : (scaled d (c d) : ℂ) * (D.twistedTranslate u (ballMap w₀) (pt b) / s b) =
        (scaled d w₀ : ℂ) * (D.twistedTranslate u (ballMap (c d)) (pt b) / s b) := by
      simp only [hp_eq, h_quasi, twistedTranslate_apply]; ring
    rw [h_mem_M]
    calc v (D.twistedTranslate u (ballMap w₀) (pt b) / s b)
        = v (scaled d w₀) * v (D.twistedTranslate u (ballMap (c d)) (pt b) / s b) := by
          rw [← map_mul, ← h_cross, map_mul, hc, one_mul]
      _ < 1 := mul_lt_one_of_lt_of_le (h_small d) (h_int b _ (twistedTranslate_mem_thetaBall hu
          (dualSubmodule_le_torsionPoints hN hNL hu) (h_ball_mem (c d))))
  obtain ⟨hw₀_th, hw₀_le⟩ := mem_thetaBall.mp (h_ball_mem w₀)
  obtain ⟨hcb_th, hcb_le⟩ := mem_thetaBall.mp (h_ball_mem (c b))
  have h_mem : ballMap (c b) ∈ M := mem_of_mem_normBall hD hN hNL hw₀_th
    (ne_top_of_le_ne_top hf_top hw₀_le) h_shift_mem
    (mem_normBall.mpr ⟨hcb_th, hcb_le.trans (not_lt.mp h_norm)⟩)
  exact ((h_mem_M _).mp h_mem).ne (by rw [← hp_eq, hc])

end TauCeti.AppellHumbertData
