/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Containment in a Hilbert space graph chart

An open graph chart contains a preconnected set meeting it whenever the image of that set lies
in the ambient ball of the horizontal coordinate radius.
-/

public noncomputable section

open Metric Set
open scoped InnerProductSpace

/-- Suppose an open image of a parametrization `σ` is mapped by `f` to the graph over a horizontal
ball of radius `ρ`. A preconnected set meeting the chart is contained in the chart if `f` is
continuous on that set and maps it into the ambient ball of radius `ρ` about `f p`. -/
theorem IsPreconnected.subset_image_of_euclideanGraph
    {X : Type*} [TopologicalSpace X] [T2Space X]
    {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U : Set X} (hU : IsPreconnected U) {f : X → F} {p : X} {ρ : ℝ}
    (hf : ContinuousOn f U) (hfball : MapsTo f U (ball (f p) ρ))
    {σ : V → X} (hσ : ContinuousOn σ (ball 0 ρ)) (hopen : IsOpen (σ '' ball 0 ρ))
    (hmeets : (U ∩ σ '' ball 0 ρ).Nonempty)
    {L : V →ₗᵢ[ℝ] F} {w : V → F}
    (horth : ∀ y ∈ ball 0 ρ, w y ∈ (LinearMap.range L.toLinearMap)ᗮ)
    (hgraph : ∀ y ∈ ball 0 ρ, f (σ y) = f p + L y + w y) :
    U ⊆ σ '' ball 0 ρ := by
  let B := L.equivRange
  have : CompleteSpace (LinearMap.range L.toLinearMap) := B.toIsometryEquiv.completeSpace_iff.1
    inferInstance
  let Q := (LinearMap.range L.toLinearMap).orthogonalProjectionOnto
  let P : F →L[ℝ] V := B.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Q
  let a (x : X) := P (f x - f p)
  have hPL (y : V) : P (L y) = y := by
    change B.symm ((LinearMap.range L.toLinearMap).orthogonalProjectionOnto (B y : F)) = y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, B.symm_apply_apply]
  have haD : MapsTo a U (ball 0 ρ) := by
    intro x hx
    apply mem_ball_zero_iff.2
    change ‖B.symm (Q (f x - f p))‖ < ρ
    rw [B.symm.norm_map]
    exact ((LinearMap.range L.toLinearMap).norm_orthogonalProjectionOnto_apply_le _).trans_lt
      (by simpa only [mem_ball, dist_eq_norm] using hfball hx)
  have hleft : LeftInvOn a σ (ball 0 ρ) := by
    intro y hy
    have hw : P (w y) = 0 := by
      change B.symm ((LinearMap.range L.toLinearMap).orthogonalProjectionOnto (w y)) = 0
      rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (horth y hy), map_zero]
    dsimp [a]
    rw [hgraph y hy, show f p + L y + w y - f p = L y + w y by abel, map_add, hPL, hw, add_zero]
  let S : Set U := Subtype.val ⁻¹' (σ '' ball 0 ρ)
  have ha : ContinuousOn a U := P.continuous.comp_continuousOn (hf.sub continuousOn_const)
  have hc : Continuous (fun x : U ↦ σ (a x)) :=
    continuousOn_iff_continuous_domRestrict.1 (hσ.comp ha haD)
  have hclosed : IsClosed S := by
    convert isClosed_eq hc continuous_subtypeVal using 1
    ext x
    change (x : X) ∈ σ '' ball 0 ρ ↔ σ (a x) = x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rw [← hxy, hleft hy]
    · intro hx
      exact ⟨a x, haD x.property, hx⟩
  have := isPreconnected_iff_preconnectedSpace.1 hU
  obtain ⟨x, hxU, hxW⟩ := hmeets
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen.preimage continuous_subtypeVal⟩
    ⟨⟨x, hxU⟩, hxW⟩
  exact fun y hy ↦ show (⟨y, hy⟩ : U) ∈ S from hS.symm ▸ mem_univ _
