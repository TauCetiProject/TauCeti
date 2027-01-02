/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.Analysis.Normed.Operator.Dense.Range
import TauCeti.MeasureTheory.Function.SimpleFunc.PrescribedRange

/-!
# Simple approximation of operator fields on a separable subspace

Fix a separable subspace and assume that for each vector `x` in it, the orbit `ω ↦ A ω x`
is a.e. strongly measurable and satisfies `‖A ω x‖ ≤ K * ‖x‖` almost everywhere, with one
constant `K` for all vectors. The exceptional sets may depend on `x`. Simple operator fields
then converge to `A` almost everywhere simultaneously on the entire subspace. They act on
the original space and have operator norm at most `|K|` on the subspace everywhere.

The construction uses countably many evaluations to select whole operators. It needs neither
measurability in operator norm nor an extension theorem for operators on subspaces.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Simple operator fields approximating an orbitwise measurable field on a separable subspace.
All the approximants satisfy the same bound on the subspace, and almost surely convergence
holds simultaneously at every vector in the subspace. -/
theorem Submodule.exists_simpleFunc_tendsto_clm_apply
    {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (V : Submodule 𝕜 E) (hV : IsSeparable (V : Set E)) {A : Ω → E →L[𝕜] Y}
    (hA : ∀ x ∈ V, AEStronglyMeasurable[m] (fun ω ↦ A ω x) μ)
    {K : ℝ} (hK : ∀ x ∈ V, ∀ᵐ ω ∂μ, ‖A ω x‖ ≤ K * ‖x‖) :
    ∃ B : ℕ → @SimpleFunc Ω m (E →L[𝕜] Y), (∀ n ω, ‖(B n ω).comp V.subtypeL‖ ≤ |K|) ∧
      ∀ᵐ ω ∂μ, ∀ x ∈ V, Tendsto (fun n ↦ B n ω x) atTop (𝓝 (A ω x)) := by
  have : SeparableSpace V := hV.separableSpace
  obtain ⟨d, hd⟩ := exists_dense_seq V
  let s := {T : E →L[𝕜] Y | ‖T.comp V.subtypeL‖ ≤ |K|}
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  have hmem : ∀ᵐ ω ∂μ, A ω ∈ s := by
    filter_upwards [ae_all_iff.mpr fun j ↦ hK _ (d j).property] with ω hω
    refine ((A ω).comp V.subtypeL).opNorm_le_of_denseRange hd (abs_nonneg K) fun j ↦ ?_
    exact (hω j).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
  obtain ⟨B, hB, hlim⟩ := exists_simpleFunc_tendsto_of_forall_aestronglyMeasurable hs hmem
    (fun T j ↦ T (d j)) fun j ↦ hA _ (d j).property
  refine ⟨B, hB, ?_⟩
  filter_upwards [hlim] with ω hω x hx
  refine ContinuousLinearMap.tendsto_apply_of_dense (f := fun n ↦ (B n ω).comp V.subtypeL)
    (g := (A ω).comp V.subtypeL) (C := |K|) hd (.of_forall fun n ↦ hB n ω) ?_ ⟨x, hx⟩
  rintro _ ⟨j, rfl⟩
  exact hω j
