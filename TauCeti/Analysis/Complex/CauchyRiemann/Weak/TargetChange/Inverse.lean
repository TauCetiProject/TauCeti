/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.TargetChange
import TauCeti.Analysis.Calculus.FDeriv.Equiv.Prod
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

private theorem inverse_graph_intertwining
    (e : OpenPartialHomeomorph (ℂ × V) (ℂ × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    {x : ℂ × V} (hx : x ∈ e.source)
    (he : DifferentiableAt ℝ e x) (hes : DifferentiableAt ℝ e.symm (e x))
    {J : V →L[ℝ] V} {J' : W →L[ℝ] W} {η : V} {η' : W} :
    let D := fderiv ℝ (fun q ↦ (e q).2) x
    let H := fderiv ℝ (fun q ↦ (e.symm q).2) (e x)
    let A := D.comp (ContinuousLinearMap.inr ℝ ℂ V)
    let B := H.comp (ContinuousLinearMap.inr ℝ ℂ W)
    J'.comp A = A.comp J → η' = D (0, η) + D (1, 0) + J' (D (I, 0)) →
      J.comp B = B.comp J' ∧ η = H (0, η') + H (1, 0) + J (H (I, 0)) := by
  intro D H A B hJ hη
  -- Restricting the derivatives to the fibre is evaluation at `(0, ·)`.
  have hA (v : V) : A v = D (0, v) := by
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  have hB (w : W) : B w = H (0, w) := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [← hA] at hη
  rw [← hB]
  have hInv := e.fderiv_snd_symm_apply_fderiv_of_fst_eq hfst hx he hes
  have hBA (v : V) : B (A v) = v := hInv (0, v)
  have hfst' : ∀ q ∈ e.symm.source, (e.symm q).1 = q.1 :=
    fun q hq ↦ e.fst_symm_of_fst_eq hfst hq
  have hInv' := e.symm.fderiv_snd_symm_apply_fderiv_of_fst_eq hfst' (e.map_source hx) hes
    (by simpa only [e.left_inv hx, e.symm_symm] using he)
  rw [e.left_inv hx, e.symm_symm] at hInv'
  have hAB (w : W) : A (B w) = w := hInv' (0, w)
  have hIntertwine (w : W) : B (J' w) = J (B w) := by
    have h := DFunLike.congr_fun hJ (B w)
    simp only [ContinuousLinearMap.comp_apply, hAB] at h
    simpa only [hBA] using congrArg B h
  refine ⟨ContinuousLinearMap.ext fun w ↦ (hIntertwine w).symm, ?_⟩
  have hSource (v : ℂ) : H (v, 0) + B (D (v, 0)) = 0 := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact hInv (v, 0)
  rw [hη, map_add, map_add, hBA, hIntertwine]
  calc
    η = η + (H (1, 0) + B (D (1, 0))) + J (H (I, 0) + B (D (I, 0))) := by
      rw [hSource 1, hSource I, map_zero, add_zero, add_zero]
    _ = _ := by rw [map_add]; abel

/-- A source-preserving `C¹` graph coordinate change preserves and reflects the weak
Cauchy–Riemann equation under the forward intertwining and forcing identities. The graph of `u`
over `U` must lie in the source of `e`; the intertwining and forcing identities are only required
almost everywhere on `interior U`. The exponent `p` and the set `U` are the same on both sides. -/
theorem isWeakCauchyRiemannOn_iff_comp_graph_of_intertwine
    [CompleteSpace V] [CompleteSpace W] (e : OpenPartialHomeomorph (ℂ × V) (ℂ × W))
    (hfst : ∀ q ∈ e.source, (e q).1 = q.1)
    (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    {p : ENNReal} {U : Set ℂ} {u : ℂ → V}
    {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V}
    {J' : ℂ → W → W →L[ℝ] W} {η' : ℂ → W → W}
    (hu : ∀ z ∈ U, (z, u z) ∈ e.source)
    (hJ : ∀ᵐ z ∂volume.restrict (interior U),
      let D := fderiv ℝ (fun q ↦ (e q).2) (z, u z)
      let A := D.comp (ContinuousLinearMap.inr ℝ ℂ V)
      (J' z (e (z, u z)).2).comp A = A.comp (J z (u z)))
    (hη : ∀ᵐ z ∂volume.restrict (interior U),
      let D := fderiv ℝ (fun q ↦ (e q).2) (z, u z)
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
        let H := fderiv ℝ (fun q ↦ (e.symm q).2) (z, w z)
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
