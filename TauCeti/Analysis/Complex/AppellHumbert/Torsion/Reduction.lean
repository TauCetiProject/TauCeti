/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.NormBall
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Valuation.ValuationRing.Free

/-!
# Dimension of the reduction of a theta norm ball

Let `D` be a positive Appell–Humbert datum on a full lattice `L ⊆ V`, `v : Valuation ℂ ℝ≥0` a
valuation with valuation ring `O = v.valuationSubring`, and `N : ℕ` a natural number with
`v N = 1` multiplying the dual lattice `L^⊥` into `L`. Given a nonzero `f ∈ D.thetaSpace` and an
`O`-linear map `ballMap : W →ₗ[O] V → ℂ` from a finite `O`-module `W` onto `D.normBall v f`:

* `TauCeti.AppellHumbertData.IsPositive.finrank_span_range_eq_finrank_thetaSpace`: when
  `φ : O →+* k` is a surjection onto a field and `reduction : W →ₛₗ[φ] Q` vanishes exactly where
  `thetaNorm L v D.form (ballMap w) < thetaNorm L v D.form f`, the `k`-span of the image of
  `reduction` has dimension `Module.finrank ℂ D.thetaSpace`.

The companion detection of a strict norm drop by residues of normalised coordinates at points
meeting every class of `L^⊥ ⧸ L` is
`TauCeti.AppellHumbertData.IsPositive.thetaNorm_lt_iff_forall_valuation_lt_one` in
`TauCeti.Analysis.Complex.AppellHumbert.Torsion.NormBall`.

## Provenance

Adapted from `New.ThetaTori.HasGoodReduction.finrank_reduction_eq` in
`grh/src/Lib/Shimura/ThetaNormality/NormalGeneration.lean` of `grh-lean`
(`https://github.com/lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `HasGoodReduction` and `IsAmpleType` to
`IsPositive` with universe-polymorphic `W`, and dropping the finite-norm assumption on `f`.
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
`L` with `v N = 1` mapping `L^⊥` into `L`, a nonzero `f ∈ D.thetaSpace`, an `O`-linear map
`ballMap : W →ₗ[O] V → ℂ` from a finite `O`-module `W` with range `D.normBall v f`, a surjective
ring homomorphism `φ : O →+* k` onto a field, and `reduction : W →ₛₗ[φ] Q` vanishing exactly where
`thetaNorm L v D.form (ballMap w) < thetaNorm L v D.form f`, the `k`-span of the image of
`reduction` has dimension `Module.finrank ℂ D.thetaSpace`. -/
theorem IsPositive.finrank_span_range_eq_finrank_thetaSpace (hD : D.IsPositive) (hN : v N = 1)
    (hNL : ∀ a ∈ D.riemannForm.dualSubmodule L, N • a ∈ L) (hf : f ∈ D.thetaSpace) (hf0 : f ≠ 0)
    {W : Type*} [AddCommGroup W] [Module v.valuationSubring W] [Module.Finite v.valuationSubring W]
    {ballMap : W →ₗ[v.valuationSubring] V → ℂ} (h_range : LinearMap.range ballMap = D.normBall v f)
    {k Q : Type*} [Field k] [AddCommGroup Q] [Module k Q] {φ : v.valuationSubring →+* k}
    (hφ : Function.Surjective φ) {reduction : W →ₛₗ[φ] Q}
    (h_zero : ∀ w : W,
      reduction w = 0 ↔ thetaNorm L v D.form (ballMap w) < thetaNorm L v D.form f) :
    finrank k (span k (range reduction)) = finrank ℂ D.thetaSpace := by
  have h_surj : RingHomSurjective φ := ⟨hφ⟩
  have h_flat_ℂ : Flat v.valuationSubring ℂ :=
    IsLocalization.flat ℂ (nonZeroDivisors v.valuationSubring)
  have hf_pos : 0 < thetaNorm L v D.form f :=
    thetaNorm_pos (differentiable_of_mem_thetaSpace hf).continuous hf0
  -- The range of `ballMap` is free by `Module.free_of_finite_of_isTorsionFree_of_valuationRing`.
  let b := finBasis v.valuationSubring (LinearMap.range ballMap)
  have h_span : span ℂ (LinearMap.range ballMap : Set (V → ℂ)) = D.thetaSpace := by
    refine span_eq_of_le _ (fun z hz ↦ (mem_normBall.mp (h_range.le hz)).1) fun g hg ↦ ?_
    obtain ⟨c, z, hz, rfl, -⟩ := exists_eq_smul_normBall hD hN hNL hf hf0 hg
    exact smul_mem _ c (subset_span (h_range.ge hz))
  have h_ker : LinearMap.ker ballMap ≤ LinearMap.ker reduction := fun w hw ↦ by
    simp [h_zero, LinearMap.mem_ker.mp hw, hf_pos]
  let red : W ⧸ LinearMap.ker ballMap →ₛₗ[φ] Q := (LinearMap.ker ballMap).liftQ reduction h_ker
  let e := ballMap.quotKerEquivRange.symm
  -- The image of `reduction` is spanned by the images of the basis vectors `b i`.
  have h_image : LinearMap.range reduction = span k (range (red ∘ b.map e)) := by
    rw [← (LinearMap.ker ballMap).range_liftQ reduction h_ker, LinearMap.range_eq_map,
      ← (b.map e).span_eq, map_span, ← range_comp]
  -- An element of the range whose reduction vanishes has all coordinates in `ker φ`: its theta
  -- norm drops strictly, so it is `a • z` with `z` in the ball and `v a < 1`.
  have h_coord (t : LinearMap.range ballMap) (ht : red (e t) = 0)
      (i : Fin (finrank v.valuationSubring (LinearMap.range ballMap))) : φ (b.repr t i) = 0 := by
    obtain ⟨_, w, rfl⟩ := t
    have h_e : e ⟨ballMap w, w, rfl⟩ = (LinearMap.ker ballMap).mkQ w :=
      ballMap.quotKerEquivRange_symm_apply_image w ⟨w, rfl⟩
    replace ht : thetaNorm L v D.form (ballMap w) < thetaNorm L v D.form f := by
      simpa [red, h_e, h_zero] using ht
    obtain ⟨a, ha, z, hz, hw⟩ :=
      exists_eq_smul_normBall_of_thetaNorm_lt hD hN hNL hf
        (mem_normBall.mp (h_range.le ⟨w, rfl⟩)).1 ht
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

end TauCeti.AppellHumbertData
