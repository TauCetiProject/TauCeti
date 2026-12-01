/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.SmoothChart
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Smoothness from all Sobolev orders near a smooth boundary graph

At a point of a smooth boundary graph a smooth coordinate change sends a smaller patch
to a half-ball. All-order Sobolev readings on the original chart then have a common
representative smooth up to the boundary on the smaller patch.
-/

public section

open Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff InnerProductSpace Topology

namespace TauCeti.Wkp

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {Ω W : Opens X} {e : X ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Y)} {γ : Y → ℝ} {h r : ℝ}

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem preimage_inter_of_image_inter (Φ : X ≃ₜ X) {S T U U' B : Set X}
    (hB : B ⊆ U') (hΦ : MapsTo Φ U' U) (himage : Φ '' (T ∩ U') = S ∩ U) :
    Φ ⁻¹' (S ∩ Φ.symm ⁻¹' B) = T ∩ B := by
  ext x
  simp only [mem_preimage, mem_inter_iff, Φ.symm_apply_apply]
  constructor
  · rintro ⟨hxS, hxB⟩
    have hx : Φ x ∈ S ∩ U := ⟨hxS, hΦ (hB hxB)⟩
    obtain ⟨y, hy, hyx⟩ := himage.symm ▸ hx
    exact ⟨Φ.injective hyx ▸ hy.1, hxB⟩
  · rintro ⟨hxT, hxB⟩
    have hxS : Φ x ∈ S ∩ U := himage ▸ mem_image_of_mem Φ ⟨hxT, hB hxB⟩
    exact ⟨hxS.1, hxB⟩

/-- On a smooth curved boundary chart, membership at all Sobolev orders gives a single
representative smooth on the closure of a smaller patch around the boundary point. -/
theorem exists_contDiffOn_closure_ae_eq_of_forall_wkp_of_contDiff_graph
    (hh : 0 < h) (hr : 0 < r) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ ∞ γ)
    (hgraph : ∀ z ∈ normalCylinder h r, e.symm z ∈ Ω ↔ γ z.snd < z.fst)
    (hW : e.symm 0 ∈ W) {u : X → ℝ}
    (hu : ∀ k, ∃ w : Wkp volume (Ω ⊓ W) 2 k,
      Wkp.value k w =ᵐ[volume.restrict (Ω ⊓ W : Opens X)] u) :
    ∃ V : Opens X, e.symm 0 ∈ V ∧ V ≤ W ∧ ∃ g : X → ℝ,
      ContDiffOn ℝ ∞ g (closure ((Ω ⊓ V : Opens X) : Set X)) ∧
        u =ᵐ[volume.restrict (Ω ⊓ V : Opens X)] g := by
  let G := graphFlattening γ hγ.continuous
  let Φ : X ≃ₜ X := (e.toHomeomorph.trans G.symm).trans e.symm.toHomeomorph
  let x₀ := e.symm 0
  have he : ContDiff ℝ ∞ e := e.toContinuousAffineEquiv.toContinuousAffineMap.contDiff
  have he' : ContDiff ℝ ∞ e.symm := e.symm.toContinuousAffineEquiv.toContinuousAffineMap.contDiff
  have hΦs : ContDiff ℝ ∞ Φ := he'.comp ((contDiff_graphFlattening_symm hγ).comp he)
  have hΨs : ContDiff ℝ ∞ Φ.symm := he'.comp ((contDiff_graphFlattening hγ).comp he)
  obtain ⟨U', U, L, ν, c₀, hΦ, -, -, himage, hx₀U', -, hΦ₀⟩ :=
    exists_isChangeOfVariables_halfSpace_of_contDiff_graph (k := 1) le_rfl hh hr hγ0
      (hγ.of_le (by simp)) hgraph
  -- The flattening theorem spells out the composite homeomorphism and its centre.
  -- Fold them to the local names `Φ` and `x₀` so subsequent rewrites use the same expressions.
  change Wkp.IsChangeOfVariables 1 U' U Φ L 1 at hΦ
  change Φ '' ({x | c₀ < ⟪x, ν⟫_ℝ} ∩ U') = (Ω : Set X) ∩ U at himage
  change Φ x₀ = x₀ at hΦ₀
  obtain ⟨ρ, hρ, hρB⟩ := nhds_basis_closedBall.mem_iff.1
    ((U'.isOpen.inter (W.isOpen.preimage Φ.continuous)).mem_nhds
      ⟨hx₀U', by rwa [mem_preimage, hΦ₀]⟩)
  let B := ball x₀ ρ
  let V : Opens X := ⟨Φ.symm ⁻¹' B, isOpen_ball.preimage Φ.symm.continuous⟩
  have hV : V ≤ W := fun y hy ↦ by
    have hyB : Φ.symm y ∈ B := hy
    have hy' := (hρB (ball_subset_closedBall hyB)).2
    -- Express open-set membership as set membership so `simp` matches the preimage conclusion.
    change y ∈ (W : Set X)
    simpa only [mem_preimage, Φ.apply_symm_apply] using hy'
  have hx₀V : x₀ ∈ V := by
    -- Unfold membership in the local preimage open set `V` to rewrite the fixed-point identity.
    change Φ.symm x₀ ∈ B
    rw [← hΦ₀, Φ.symm_apply_apply]
    exact mem_ball_self hρ
  have hcl : closure (V : Set X) ⊆ Φ '' closedBall x₀ ρ := by
    refine closure_minimal (fun y hy ↦ ⟨Φ.symm y, ball_subset_closedBall hy, Φ.apply_symm_apply y⟩)
      ((isCompact_closedBall x₀ ρ).image Φ.continuous).isClosed
  have hΩc : IsCompact (closure ((Ω ⊓ V : Opens X) : Set X)) :=
    ((isCompact_closedBall x₀ ρ).image Φ.continuous).of_isClosed_subset isClosed_closure
      ((closure_mono inter_subset_right).trans hcl)
  have heq : Φ ⁻¹' ((Ω ⊓ V : Opens X) : Set X) = {x | c₀ < ⟪x, ν⟫_ℝ} ∩ B :=
    preimage_inter_of_image_inter Φ (fun _ hx ↦ (hρB (ball_subset_closedBall hx)).1)
      hΦ.mapsTo himage
  have hconvH : Convex ℝ {x : X | c₀ < ⟪x, ν⟫_ℝ} := by
    simpa only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_comm] using
      convex_halfSpace_gt (innerSL ℝ ν).toLinearMap.isLinear c₀
  refine ⟨V, hx₀V, hV, exists_contDiffOn_closure_ae_eq_of_forall_wkp_of_smooth_chart hΩc
    Φ hΦs hΨs (heq ▸ hconvH.inter (convex_ball _ _)) fun k ↦ ?_⟩
  obtain ⟨w, hw⟩ := hu k
  have hs : Ω ⊓ V ≤ Ω ⊓ W := inf_le_inf_left Ω hV
  exact ⟨Wkp.restrictL hs k w, (Wkp.value_restrictL_ae hs k w).trans
    (ae_restrict_of_ae_restrict_of_subset hs hw)⟩

end TauCeti.Wkp
