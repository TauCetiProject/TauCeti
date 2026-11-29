/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Isothermal.Boundary
public import TauCeti.Geometry.Manifold.Complex.ClosedUpperHalfPlane
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Restriction of an isothermal chart to the closed upper half-plane

An ambient coordinate change that preserves membership in the closed upper half-plane restricts
to an open partial homeomorphism of the native boundary model, with both directions smooth up
to the boundary. Its open source and target in that model are the respective preimages of the
ambient source and target.
-/

public noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti.Beltrami

private theorem contMDiffOn_of_eq_ambient {f : ClosedUpperHalfPlane → ClosedUpperHalfPlane}
    {g : ℂ → ℂ} {S : Set ClosedUpperHalfPlane} {V : Set ℂ} (hg : ContDiffOn ℝ ∞ g V)
    (hm : MapsTo Subtype.val S V) (hf : ContinuousOn f S)
    (heq : ∀ z ∈ S, (f z : ℂ) = g (z : ℂ)) :
    ContMDiffOn closedUpperHalfPlaneModel closedUpperHalfPlaneModel ∞ f S := by
  refine contMDiffOn_iff.2 ⟨hf, fun x y ↦ ?_⟩
  have hv (z : ℂ) (hz : z ∈ (extChartAt closedUpperHalfPlaneModel x).target) :
      ((extChartAt closedUpperHalfPlaneModel x).symm z : ℂ) = z := by
    have h := (extChartAt closedUpperHalfPlaneModel x).right_inv hz
    simpa only [extChartAt_self_apply, closedUpperHalfPlaneModel_apply] using h
  refine (hg.mono fun z hz ↦ ?_).congr fun z hz ↦ ?_
  · have hzS : (extChartAt closedUpperHalfPlaneModel x).symm z ∈ S := hz.2.1
    exact hv z hz.1 ▸ hm hzS
  · simp only [Function.comp_apply, extChartAt_self_apply, closedUpperHalfPlaneModel_apply]
    rw [heq _ hz.2.1, hv z hz.1]

/-- A smooth ambient partial homeomorphism preserving the closed upper half-plane restricts
to a smooth partial homeomorphism of the native boundary model, with smooth inverse. -/
theorem exists_closedUpperHalfPlane_restriction (Θ : OpenPartialHomeomorph ℂ ℂ)
    (hΘ : ContDiffOn ℝ ∞ Θ Θ.source) (hΘsymm : ContDiffOn ℝ ∞ Θ.symm Θ.target)
    (hside : ∀ z ∈ Θ.source, 0 ≤ (Θ z).im ↔ 0 ≤ z.im) :
    ∃ e : OpenPartialHomeomorph ClosedUpperHalfPlane ClosedUpperHalfPlane,
      e.source = Subtype.val ⁻¹' Θ.source ∧ e.target = Subtype.val ⁻¹' Θ.target ∧
      (∀ z ∈ e.source, (e z : ℂ) = Θ (z : ℂ)) ∧
      (∀ z ∈ e.target, (e.symm z : ℂ) = Θ.symm (z : ℂ)) ∧
      ContMDiffOn closedUpperHalfPlaneModel closedUpperHalfPlaneModel ∞ e e.source ∧
      ContMDiffOn closedUpperHalfPlaneModel closedUpperHalfPlaneModel ∞ e.symm e.target := by
  let H := {z : ℂ | 0 ≤ z.im}
  let π := closedUpperHalfPlaneModel.symm
  have hι {z : ClosedUpperHalfPlane} (hz : (z : ℂ) ∈ Θ.target) : Θ.symm z ∈ H :=
    (hside _ (Θ.map_target hz)).1 (by rw [Θ.right_inv hz]; exact z.property)
  have hslice {z : ℂ} (hz : z ∈ Θ.source) (hzH : z ∈ H) : (π (Θ z) : ℂ) = Θ z :=
    coe_closedUpperHalfPlaneModel_symm_of_im_nonneg ((hside z hz).2 hzH)
  have hπ : LeftInvOn π Subtype.val (Subtype.val ⁻¹' Θ.target) :=
    fun z _ ↦ closedUpperHalfPlaneModel_symm_coe z
  let e := Θ.subtypeCoord H ⟨0, by simp [H]⟩ Subtype.val π hι hslice hπ continuous_subtypeVal
    closedUpperHalfPlaneModel.continuous_symm.continuousOn
  have hsource : e.source = Subtype.val ⁻¹' Θ.source := by simp [e]
  have htarget : e.target = Subtype.val ⁻¹' Θ.target := by simp [e]
  have he (z : ClosedUpperHalfPlane) (hz : z ∈ e.source) : (e z : ℂ) = Θ (z : ℂ) :=
    OpenPartialHomeomorph.subtypeCoord_parametrization_apply Θ H _ _ _ _ _ _ _ _ hz
  have hes (z : ClosedUpperHalfPlane) (hz : z ∈ e.target) : (e.symm z : ℂ) = Θ.symm (z : ℂ) := by
    have hz' : z ∈ Subtype.val ⁻¹' Θ.target := htarget ▸ hz
    exact OpenPartialHomeomorph.coe_subtypeCoord_symm_apply Θ H _ _ _ _ _ _ _ _ hz'
  exact ⟨e, hsource, htarget, he, hes,
    contMDiffOn_of_eq_ambient hΘ (hsource ▸ mapsTo_preimage _ _) e.continuousOn he,
    contMDiffOn_of_eq_ambient hΘsymm (htarget ▸ mapsTo_preimage _ _) e.continuousOn_symm hes⟩

end TauCeti.Beltrami
