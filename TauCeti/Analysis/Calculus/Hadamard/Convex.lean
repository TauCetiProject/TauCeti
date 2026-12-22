/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Hadamard.Basic
public import TauCeti.Analysis.Calculus.ParametricIntegral.Segment
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Affine

/-!
# The Hadamard factor on open convex domains

The derivative along a segment between two points of an open convex set can be averaged
to express a difference of values. The average depends continuously on the endpoints.
-/

public noncomputable section

open AffineMap MeasureTheory Set

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set V} {g : V → F}

/-- The derivative of a continuously differentiable function is continuous along an admissible
segment in an open convex domain. -/
theorem continuousOn_fderiv_lineMap
    (ho : IsOpen S) (hc : Convex ℝ S) (hd : ContDiffOn ℝ 1 g S) {A B : V}
    (hA : A ∈ S) (hB : B ∈ S) :
    ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (lineMap A B t)) (Icc 0 1) :=
  (hd.continuousOn_fderiv_of_isOpen ho le_rfl).comp lineMap_continuous.continuousOn
    fun _ ht ↦ hc.segment_subset hA hB (lineMap_mem_segment ℝ A B ht)

/-- The Hadamard factor evaluates on the segment displacement as the difference of values. -/
theorem hadamardFactor_sub_on [CompleteSpace F] (ho : IsOpen S) (hc : Convex ℝ S)
    (hd : ContDiffOn ℝ 1 g S) {A B : V} (hA : A ∈ S) (hB : B ∈ S) :
    hadamardFactor g A B (B - A) = g B - g A := by
  have hdc := hd.continuousOn_fderiv_of_isOpen ho le_rfl
  have hi := (continuousOn_fderiv_lineMap ho hc hd hA hB).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  rw [hadamardFactor_eq_intervalIntegral_lineMap, ContinuousLinearMap.intervalIntegral_apply hi]
  exact ((hc.starConvex hA).sub_eq_intervalIntegral_lineMap_apply hdc (fun C hC ↦
    (((hd.contDiffAt (ho.mem_nhds hC)).differentiableAt one_ne_zero).hasFDerivAt).hasFDerivWithinAt)
    hB).symm

/-- The Hadamard factor of a continuously differentiable function depends continuously on both
endpoints in an open convex domain. -/
theorem continuousOn_hadamardFactor_on
    (ho : IsOpen S) (hc : Convex ℝ S) (hd : ContDiffOn ℝ 1 g S) :
    ContinuousOn (fun p : V × V ↦ hadamardFactor g p.1 p.2) (S ×ˢ S) := by
  simp only [hadamardFactor_eq_intervalIntegral_lineMap]
  apply continuousOn_parametric_intervalIntegral_of_continuousOn
  have hprod : Continuous (fun p : (V × V) × ℝ ↦ (p.1.1, p.1.2, p.2)) := by fun_prop
  have hcont : Continuous (fun p : (V × V) × ℝ ↦ lineMap p.1.1 p.1.2 p.2) :=
    lineMap_continuous_uncurry.comp hprod
  refine (hd.continuousOn_fderiv_of_isOpen ho le_rfl).comp hcont.continuousOn
    fun p hp ↦ hc.segment_subset hp.1.1 hp.1.2 ?_
  exact lineMap_mem_segment ℝ _ _ (by simpa only [uIcc_of_le zero_le_one] using hp.2)

end TauCeti
