/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.TargetChange
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Reversing a change of target coordinates depending on the source

The graph chain rule for a weak Cauchy–Riemann solution gives a reversible coordinate
change when the graph map is a local diffeomorphism preserving the first coordinate. The
derivative of its inverse recovers the old fibre derivative, and its source derivatives
cancel the source derivatives of the forward map. The same closed or open source set is
used in both weak equations.
-/

public section

open Complex Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff

namespace OpenPartialHomeomorph

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem fderiv_graph_apply
    (e : OpenPartialHomeomorph (ℂ × V) (ℂ × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : ℂ × V} (hx : x ∈ e.source) (he : DifferentiableAt ℝ e x) (v : ℂ × V) :
    fderiv ℝ e x v = (v.1, fderiv ℝ (Prod.snd ∘ e) x v) := by
  apply Prod.ext
  · have hx' : ∀ᶠ q in 𝓝 x, q ∈ e.source := e.open_source.mem_nhds hx
    have hEq : Prod.fst ∘ e =ᶠ[𝓝 x] (Prod.fst : ℂ × V → ℂ) :=
      hx'.mono fun q hq ↦ hfst q hq
    have hD := hEq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ differentiableAt_fst he, fderiv_fst, fderiv_fst] at hD
    exact DFunLike.congr_fun hD v
  · rw [fderiv_comp _ differentiableAt_snd he, fderiv_snd]
    rfl

private theorem fderiv_snd_symm_apply_fderiv
    (e : OpenPartialHomeomorph (ℂ × V) (ℂ × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : ℂ × V} (hx : x ∈ e.source)
    (he : DifferentiableAt ℝ e x) (hes : DifferentiableAt ℝ e.symm (e x)) (v : ℂ × V) :
    fderiv ℝ (Prod.snd ∘ e.symm) (e x) (v.1, fderiv ℝ (Prod.snd ∘ e) x v) = v.2 := by
  have hEd : DifferentiableAt ℝ e (e.symm (e x)) := by simpa only [e.left_inv hx] using he
  have hComp := e.fderiv_symm_comp_fderiv (e.map_source hx) hEd hes
  rw [e.left_inv hx] at hComp
  have h := DFunLike.congr_fun hComp v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
  rw [e.fderiv_graph_apply hfst hx he] at h
  rw [fderiv_comp _ differentiableAt_snd hes, fderiv_snd, ContinuousLinearMap.comp_apply]
  exact congrArg Prod.snd h

private theorem inverse_graph_intertwining
    (e : OpenPartialHomeomorph (ℂ × V) (ℂ × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : ℂ × V} (hx : x ∈ e.source)
    (he : DifferentiableAt ℝ e x) (hes : DifferentiableAt ℝ e.symm (e x))
    {J : V →L[ℝ] V} {J' : W →L[ℝ] W} {η : V} {η' : W} :
    let D := fderiv ℝ (Prod.snd ∘ e) x
    let H := fderiv ℝ (Prod.snd ∘ e.symm) (e x)
    let A := D.comp (ContinuousLinearMap.inr ℝ ℂ V)
    let B := H.comp (ContinuousLinearMap.inr ℝ ℂ W)
    J'.comp A = A.comp J → η' = A η + D (1, 0) + J' (D (I, 0)) →
      J.comp B = B.comp J' ∧ η = B η' + H (1, 0) + J (H (I, 0)) := by
  intro D H A B hJ hη
  have hInv := e.fderiv_snd_symm_apply_fderiv hfst hx he hes
  have hBA (v : V) : B (A v) = v := hInv (0, v)
  have hfst' : ∀ q ∈ e.symm.source, (e.symm q).1 = q.1 :=
    fun q hq ↦ e.fst_symm_of_fst_eq hfst hq
  have hInv' := e.symm.fderiv_snd_symm_apply_fderiv hfst' (e.map_source hx) hes
    (by simpa only [e.left_inv hx, e.symm_symm] using he)
  rw [e.left_inv hx, e.symm_symm] at hInv'
  have hAB (w : W) : A (B w) = w := hInv' (0, w)
  have hIntertwine (w : W) : B (J' w) = J (B w) := by
    have h := DFunLike.congr_fun hJ (B w)
    simp only [ContinuousLinearMap.comp_apply, hAB] at h
    simpa only [hBA] using congrArg B h
  refine ⟨ContinuousLinearMap.ext fun w ↦ (hIntertwine w).symm, ?_⟩
  have hSource (v : ℂ) : H (v, 0) + B (D (v, 0)) = 0 := by
    change H (v, 0) + H (0, D (v, 0)) = 0
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact hInv (v, 0)
  rw [hη, map_add, map_add, hBA, hIntertwine]
  calc
    η = η + (H (1, 0) + B (D (1, 0))) + J (H (I, 0) + B (D (I, 0))) := by
      rw [hSource 1, hSource I, map_zero, add_zero, add_zero]
    _ = _ := by rw [map_add]; abel

/-- A source-preserving `C¹` graph coordinate change preserves and reflects the weak
Cauchy–Riemann equation under the forward intertwining and forcing identities. The inverse
forcing recovers the original forcing by cancelling both source derivative terms. -/
theorem isWeakCauchyRiemannOn_comp_graph_iff_of_intertwine
    [CompleteSpace V] [CompleteSpace W] (e : OpenPartialHomeomorph (ℂ × V) (ℂ × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    {p : ENNReal} {U : Set ℂ} {u : ℂ → V}
    {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V}
    {J' : ℂ → W → W →L[ℝ] W} {η' : ℂ → W → W}
    (hu : ∀ z ∈ U, (z, u z) ∈ e.source)
    (hJ : ∀ᵐ z ∂volume.restrict (interior U),
      let D := fderiv ℝ (Prod.snd ∘ e) (z, u z)
      let A := D.comp (ContinuousLinearMap.inr ℝ ℂ V)
      (J' z (e (z, u z)).2).comp A = A.comp (J z (u z)))
    (hη : ∀ᵐ z ∂volume.restrict (interior U),
      let D := fderiv ℝ (Prod.snd ∘ e) (z, u z)
      η' z (e (z, u z)).2 = D (0, η z (u z)) + D (1, 0) +
        J' z (e (z, u z)).2 (D (I, 0))) :
    IsWeakCauchyRiemannOn p U J η u ↔
      IsWeakCauchyRiemannOn p U J' η' (fun z ↦ (e (z, u z)).2) := by
  let w : ℂ → W := fun z ↦ (e (z, u z)).2
  have hw (z) (hz : z ∈ U) : e (z, u z) = (z, w z) := Prod.ext (hfst _ (hu z hz)) rfl
  have hwU (z) (hz : z ∈ U) : (z, w z) ∈ e.target := hw z hz ▸ e.map_source (hu z hz)
  have hBack (z) (hz : z ∈ U) : e.symm (z, w z) = (z, u z) := by
    rw [← hw z hz, e.left_inv (hu z hz)]
  constructor
  · intro h
    exact h.contDiffOn_comp_graph_of_intertwine e.open_source he.snd hu hJ hη
  · intro h
    have hInv : ∀ᵐ z ∂volume.restrict (interior U),
        let H := fderiv ℝ (Prod.snd ∘ e.symm) (z, w z)
        let B := H.comp (ContinuousLinearMap.inr ℝ ℂ W)
        (J z (u z)).comp B = B.comp (J' z (w z)) ∧
        η z (u z) = H (0, η' z (w z)) + H (1, 0) + J z (u z) (H (I, 0)) := by
      filter_upwards [hJ, hη, ae_restrict_mem measurableSet_interior] with z hzJ hzη hz
      have hzU := interior_subset hz
      have hq := hu z hzU
      have hEd := (he.differentiableOn one_ne_zero).differentiableAt (e.open_source.mem_nhds hq)
      have hEs := (hes.differentiableOn one_ne_zero).differentiableAt
        (e.open_target.mem_nhds (e.map_source hq))
      have hLocal := e.inverse_graph_intertwining hfst hq hEd hEs hzJ hzη
      rw [hw z hzU] at hLocal
      exact hLocal
    have hOld : IsWeakCauchyRiemannOn p U J η (fun z ↦ (e.symm (z, w z)).2) := by
      refine h.contDiffOn_comp_graph_of_intertwine e.open_target hes.snd hwU ?_ ?_
      · filter_upwards [hInv, ae_restrict_mem measurableSet_interior] with z hz hzu
        rw [hBack z (interior_subset hzu)]
        exact hz.1
      · filter_upwards [hInv, ae_restrict_mem measurableSet_interior] with z hz hzu
        rw [hBack z (interior_subset hzu)]
        exact hz.2
    exact hOld.congr fun z hz ↦ congrArg Prod.snd (hBack z hz)

end OpenPartialHomeomorph
