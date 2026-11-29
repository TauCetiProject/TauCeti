/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Integrability of Hermitian resolvents

At a fixed nonreal spectral parameter, the resolvent norm bound gives integrability of the
resolvent, its entries, their pairwise products, and its trace for continuous Hermitian
families under finite measures.
-/

public section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- At a fixed nonreal spectral parameter, the resolvent of a continuous Hermitian
family is integrable with respect to any finite measure. -/
theorem Continuous.integrable_inv_sub_smul_one {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) : Integrable (fun x ↦ (H x - z • 1)⁻¹) ρ :=
  Integrable.of_bound (hc.matrix_inv_sub_smul_one hH hz).aestronglyMeasurable _
    (.of_forall fun x ↦ (hH x).l2_opNorm_inv_sub_smul_one_le hz)

/-- At a nonreal spectral parameter, each resolvent entry of a continuous Hermitian family
is integrable with respect to a finite measure. -/
theorem Continuous.integrable_inv_sub_smul_one_apply {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) (i j : n) :
    Integrable (fun x ↦ (H x - z • 1)⁻¹ i j) ρ :=
  (entryLinearMap 𝕜 𝕜 i j).toContinuousLinearMap.integrable_comp
    (hc.integrable_inv_sub_smul_one hH hz)

/-- The product of any two entries of the resolvent of a continuous Hermitian family at a
nonreal spectral parameter is integrable with respect to a finite measure. -/
theorem Continuous.integrable_inv_sub_smul_one_apply_mul_apply {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) (i j k l : n) :
    Integrable (fun x ↦ (H x - z • 1)⁻¹ i j * (H x - z • 1)⁻¹ k l) ρ := by
  have hR := hc.matrix_inv_sub_smul_one hH hz
  refine (hc.integrable_inv_sub_smul_one_apply hH hz i j).mul_bdd (c := |RCLike.im z|⁻¹)
    (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun x ↦ ?_)
  exact (((H x - z • 1)⁻¹).norm_apply_le_l2_opNorm k l).trans
    ((hH x).l2_opNorm_inv_sub_smul_one_le hz)

/-- At a fixed nonreal spectral parameter, the resolvent trace of a continuous Hermitian
family is integrable with respect to any finite measure. -/
theorem Continuous.integrable_trace_inv_sub_smul_one {X n 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [RCLike 𝕜] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
    {H : X → Matrix n n 𝕜} (hc : Continuous H) (hH : ∀ x, (H x).IsHermitian)
    {z : 𝕜} (hz : RCLike.im z ≠ 0) : Integrable (fun x ↦ (H x - z • 1)⁻¹.trace) ρ :=
  (traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.integrable_comp
    (hc.integrable_inv_sub_smul_one hH hz)
