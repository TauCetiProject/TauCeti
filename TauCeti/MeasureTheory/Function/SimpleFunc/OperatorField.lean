/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Topology.UniformSpace.Pi
import TauCeti.Analysis.Normed.Operator.Dense.Basic

/-!
# Simple approximation of operator fields on a separable subspace

An operator field with a.e. strongly measurable, essentially bounded orbits admits simple
approximants converging in the strong operator topology on any fixed separable subspace.
The approximants act on the original space and satisfy the bound on the subspace everywhere.
The exceptional sets for the original orbits may depend on the vector.

The construction uses countably many evaluations to select whole operators. It needs neither
measurability in operator norm nor an extension theorem for operators on subspaces.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace MeasureTheory

/-- Approximate a field by simple functions taking values in a prescribed nonempty set,
simultaneously for countably many a.e. strongly measurable tests. The tests need no regularity
as functions of the field value. -/
theorem exists_simpleFunc_tendsto_of_forall_aestronglyMeasurable
    {ι Z Y : Type*} [Countable ι] [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {f : Ω → Z} {s : Set Z} (hs : s.Nonempty) (hf : ∀ᵐ ω ∂μ, f ω ∈ s)
    (g : Z → ι → Y) (hg : ∀ i, AEStronglyMeasurable[m] (fun ω ↦ g (f ω) i) μ) :
    ∃ a : ℕ → @SimpleFunc Ω m Z, (∀ n ω, a n ω ∈ s) ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n ↦ g (a n ω) i) atTop (𝓝 (g (f ω) i)) := by
  classical
  obtain ⟨z, hz⟩ := hs
  have : Nonempty Z := ⟨z⟩
  let := pseudoMetrizableSpacePseudoMetric Y
  let u (ω : Ω) (i : ι) := (hg i).mk _ ω
  have hu : StronglyMeasurable[m] u := by
    let := m
    borelize Y
    let R (i : ι) := range fun ω ↦ u ω i
    have (i : ι) : SecondCountableTopology (R i) :=
      (hg i).stronglyMeasurable_mk.isSeparable_range.secondCountableTopology
    have h : Measurable (fun (ω : Ω) (i : ι) ↦ (⟨u ω i, mem_range_self ω⟩ : R i)) :=
      Measurable.of_eval fun i ↦ (hg i).stronglyMeasurable_mk.measurable.subtype_mk
    have hc : Continuous (fun x : ∀ i, R i ↦ fun i ↦ (x i : Y)) := by fun_prop
    exact hc.comp_stronglyMeasurable h.stronglyMeasurable
  let := pseudoMetrizableSpacePseudoMetric (ι → Y)
  borelize (ι → Y)
  -- Only use tuples that come from an admissible field value. The extra point
  -- guarantees a default value even when the measure vanishes.
  let S := {g z} ∪ (range u ∩ g '' s)
  have hzS : g z ∈ S := mem_union_left _ rfl
  have : SeparableSpace S := ((countable_singleton _).isSeparable.union
    (hu.isSeparable_range.mono inter_subset_left)).separableSpace
  have hS : S ⊆ g '' s :=
    union_subset (singleton_subset_iff.mpr (mem_image_of_mem g hz)) inter_subset_right
  choose! r hr heq using fun y (hy : y ∈ S) ↦
    show ∃ x ∈ s, g x = y from hS hy
  let := m
  let a := SimpleFunc.approxOn u hu.measurable S (g z) hzS
  have ha (n : ℕ) (ω : Ω) : a n ω ∈ S := SimpleFunc.approxOn_mem hu.measurable hzS n ω
  refine ⟨fun n ↦ (a n).map r, fun n ω ↦ hr _ (ha n ω), ?_⟩
  filter_upwards [hf, ae_all_iff.mpr fun i ↦ (hg i).ae_eq_mk] with ω hω hω'
  have huω : g (f ω) = u ω := funext hω'
  have hmem : u ω ∈ S := Or.inr ⟨mem_range_self ω, f ω, hω, huω⟩
  refine tendsto_pi_nhds.mp (show Tendsto (fun n ↦ g (r (a n ω))) atTop (𝓝 (g (f ω))) from ?_)
  rw [huω]
  exact (SimpleFunc.tendsto_approxOn hu.measurable hzS (subset_closure hmem)).congr
    fun n ↦ (heq _ (ha n ω)).symm

end MeasureTheory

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
    refine ((A ω).comp V.subtypeL).opNorm_le_bound (abs_nonneg K) fun x ↦ ?_
    refine hd.induction_on (p := fun v : V ↦ ‖A ω v‖ ≤ |K| * ‖v‖) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun j ↦ ?_
    exact (hω j).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _))
  obtain ⟨B, hB, hlim⟩ := exists_simpleFunc_tendsto_of_forall_aestronglyMeasurable hs hmem
    (fun T j ↦ T (d j)) fun j ↦ hA _ (d j).property
  refine ⟨B, hB, ?_⟩
  filter_upwards [hlim] with ω hω x hx
  refine ContinuousLinearMap.tendsto_apply_of_dense (f := fun n ↦ (B n ω).comp V.subtypeL)
    (g := (A ω).comp V.subtypeL) (C := |K|) hd (.of_forall fun n ↦ hB n ω) ?_ ⟨x, hx⟩
  rintro _ ⟨j, rfl⟩
  exact hω j
