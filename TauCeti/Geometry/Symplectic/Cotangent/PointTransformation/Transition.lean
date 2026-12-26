/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.PointTransformation.Derivative
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import TauCeti.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Cotangent transitions on open chart overlaps

A change of field coordinates lifts over its full source, with no restriction on
the momentum. A nonzero change of density coordinate is allowed. The lift of
a C¹ change of coordinates is continuous, and its derivative is invertible
where the derivative of the inverse field chart is differentiable.
-/

public section

noncomputable section

open TauCeti Topology
open scoped ContDiff

namespace OpenPartialHomeomorph

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  (e : OpenPartialHomeomorph E F) (r : ℝ)

theorem contDiffOn_cotangentPointTransform {m n : ℕ∞ω} (he : ContDiffOn ℝ m e e.source)
    (hes : ContDiffOn ℝ n e.symm e.target) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (cotangentPointTransform e e.symm r) (Prod.fst ⁻¹' e.source) :=
  fun _ hz ↦ (contDiffAt_cotangentPointTransform r
    (he.contDiffAt (e.open_source.mem_nhds hz))
    (hes.contDiffAt (e.open_target.mem_nhds (e.map_source hz))) hmn).contDiffWithinAt

private theorem left_inv_cotangentPointTransform (hr : r ≠ 0)
    (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)
    {z : E × StrongDual ℝ E} (hz : z.1 ∈ e.source) :
    cotangentPointTransform e.symm e r⁻¹ (cotangentPointTransform e e.symm r z) = z := by
  obtain ⟨hf, hg⟩ := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn
    he hes one_ne_zero hz
  exact cotangentPointTransform_inverse r hr hf hg (e.eventually_left_inverse hz)

/-- Lift a field chart change to the corresponding cotangent-density coordinates. -/
def cotangentLift (hr : r ≠ 0) (he : ContDiffOn ℝ 1 e e.source)
    (hes : ContDiffOn ℝ 1 e.symm e.target) :
    OpenPartialHomeomorph (E × StrongDual ℝ E) (F × StrongDual ℝ F) where
  toFun := cotangentPointTransform e e.symm r
  invFun := cotangentPointTransform e.symm e r⁻¹
  source := Prod.fst ⁻¹' e.source
  target := Prod.fst ⁻¹' e.target
  map_source' _ hz := e.map_source hz
  map_target' _ hz := e.map_target hz
  left_inv' _ hz := e.left_inv_cotangentPointTransform r hr he hes hz
  right_inv' y hy := by
    simpa only [inv_inv, symm_symm] using
      e.symm.left_inv_cotangentPointTransform r⁻¹ (inv_ne_zero hr) hes he (z := y) hy
  open_source := e.open_source.preimage continuous_fst
  open_target := e.open_target.preimage continuous_fst
  continuousOn_toFun := (e.contDiffOn_cotangentPointTransform r
    (he.of_le zero_le_one) hes (by simp)).continuousOn
  continuousOn_invFun := (e.symm.contDiffOn_cotangentPointTransform r⁻¹
    (hes.of_le zero_le_one) he (by simp)).continuousOn

variable (hr : r ≠ 0) (he : ContDiffOn ℝ 1 e e.source) (hes : ContDiffOn ℝ 1 e.symm e.target)

theorem coe_cotangentLift :
    ⇑(e.cotangentLift r hr he hes) = cotangentPointTransform e e.symm r :=
  (rfl)

theorem coe_cotangentLift_symm :
    ⇑(e.cotangentLift r hr he hes).symm = cotangentPointTransform e.symm e r⁻¹ :=
  (rfl)

theorem cotangentLift_source :
    (e.cotangentLift r hr he hes).source = Prod.fst ⁻¹' e.source :=
  (rfl)

theorem cotangentLift_target :
    (e.cotangentLift r hr he hes).target = Prod.fst ⁻¹' e.target :=
  (rfl)

/-- On a triple overlap the two successive transitions agree with the direct one. -/
theorem cotangentLift_trans_apply (d : OpenPartialHomeomorph F G) (s : ℝ) (hs : s ≠ 0)
    (hd : ContDiffOn ℝ 1 d d.source) (hds : ContDiffOn ℝ 1 d.symm d.target)
    {z : E × StrongDual ℝ E} (hz : z.1 ∈ (e.trans d).source) :
    d.cotangentLift s hs hd hds (e.cotangentLift r hr he hes z) =
      cotangentPointTransform (e.trans d) (e.trans d).symm (s * r) z := by
  rw [trans_source] at hz
  rw [coe_cotangentLift, coe_cotangentLift, coe_trans, coe_trans_symm]
  exact cotangentPointTransform_comp r s
    ((hes.differentiableOn one_ne_zero).differentiableAt
      (e.open_target.mem_nhds (e.map_source hz.1)))
    ((hds.differentiableOn one_ne_zero).differentiableAt
      (d.open_target.mem_nhds (d.map_source hz.2))) (d.left_inv hz.2)

/-- Invert the triangular derivative at a single point. Only the inverse chart needs
a second derivative, and only at the transformed configuration. -/
theorem isInvertible_fderiv_cotangentPointTransform (hr : r ≠ 0)
    {z : E × StrongDual ℝ E} (hz : z.1 ∈ e.source) (hf : DifferentiableAt ℝ e z.1)
    (hg : DifferentiableAt ℝ e.symm (e z.1)) (hA : DifferentiableAt ℝ (fderiv ℝ e.symm) (e z.1)) :
    (fderiv ℝ (cotangentPointTransform e e.symm r) z).IsInvertible := by
  let A := fderiv ℝ e z.1
  let B := fderiv ℝ e.symm (e z.1)
  let L := ContinuousLinearEquiv.ofContinuousLinearMap A B
    (e.fderiv_comp_fderiv_symm_of_mem_source hz hf hg)
    (e.fderiv_symm_comp_fderiv_of_mem_source hz hf hg)
  let C := (ContinuousLinearMap.compL ℝ F E ℝ z.2).comp
    (fderiv ℝ (fderiv ℝ e.symm) (e z.1))
  let D := Units.mk0 r hr • L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  refine ⟨L.skewProd D (r • C.comp A), ContinuousLinearMap.ext fun v ↦ ?_⟩
  rw [fderiv_cotangentPointTransform_apply r hf hA, smul_add, add_comm]
  rfl

theorem isInvertible_fderiv_cotangentLift {z : E × StrongDual ℝ E} (hz : z.1 ∈ e.source)
    (hA : DifferentiableAt ℝ (fderiv ℝ e.symm) (e z.1)) :
    (fderiv ℝ (e.cotangentLift r hr he hes) z).IsInvertible := by
  obtain ⟨hf, hg⟩ := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn
    he hes one_ne_zero hz
  rw [coe_cotangentLift]
  exact e.isInvertible_fderiv_cotangentPointTransform r hr hz hf hg hA

end OpenPartialHomeomorph
