/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Geometry.Manifold.ExtChartAt.WrittenInModelSpace
import TauCeti.Geometry.Manifold.Lipschitz.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Locally Lipschitz sections of fibre bundles

A section `x ↦ (x, s x)` of a fibre bundle with a normed model fibre `F` is locally Lipschitz at
`x₀`, in the sense of `TauCeti.ContMDiffHolderAt` of order `0` and exponent `1`, exactly when its
fibre coordinate in the preferred trivialization at `x₀` is. In the preferred chart of the total
space the section reads as the graph `y ↦ (y, g y)` of the chart representative `g` of that fibre
coordinate, and a graph is Lipschitz on a set exactly when the map is.

This is the Lipschitz counterpart of Mathlib's `Bundle.contMDiffAt_section_iff`. It applies in
particular to vector fields, the sections of a tangent bundle, and reduces the Lipschitz regularity
of a vector field on a manifold to an estimate in a single trivialization.
-/

public section

open Bundle Filter Set
open scoped Manifold NNReal Topology

namespace TauCeti

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- **Locally Lipschitz sections.** A section of a fibre bundle is locally Lipschitz at `x₀`
exactly when its fibre coordinate in the preferred trivialization at `x₀` is. -/
theorem contMDiffHolderAt_zero_one_section_iff {s : ∀ x, V x} {x₀ : B} :
    ContMDiffHolderAt IB (IB.prod 𝓘(ℝ, F)) 0 1 (fun x ↦ TotalSpace.mk' F x (s x)) x₀ ↔
      ContMDiffHolderAt IB 𝓘(ℝ, F) 0 1 (fun x ↦ (trivializationAt F V x₀ ⟨x, s x⟩).2) x₀ := by
  set φ := extChartAt IB x₀
  set e := trivializationAt F V x₀
  -- Near the chart point of `x₀`, the section reads as the graph of its fibre coordinate.
  have hU : φ.target ∩ φ.symm ⁻¹' e.baseSet ∈ 𝓝[range IB] (φ x₀) :=
    inter_mem (extChartAt_target_mem_nhdsWithin x₀) <| mem_nhdsWithin_of_mem_nhds <|
      extChartAt_preimage_mem_nhds <| e.open_baseSet.mem_nhds <| mem_baseSet_trivializationAt F V x₀
  have hrep : EqOn
      (writtenInExtChartAt IB (IB.prod 𝓘(ℝ, F)) x₀ (fun x ↦ TotalSpace.mk' F x (s x)))
      (fun y ↦ (y, writtenInExtChartAt IB 𝓘(ℝ, F) x₀ (fun x ↦ (e ⟨x, s x⟩).2) y))
      (φ.target ∩ φ.symm ⁻¹' e.baseSet) := by
    rintro y ⟨hy, hye⟩
    rw [writtenInExtChartAt_modelWithCornersSelf]
    simp only [writtenInExtChartAt, FiberBundle.extChartAt, Function.comp_apply,
      PartialEquiv.trans_apply, PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq,
      OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe]
    rw [e.coe_fst' (x := TotalSpace.mk' F (φ.symm y) (s (φ.symm y))) hye, φ.right_inv hy]
  rw [contMDiffHolderAt_zero_one_iff, contMDiffHolderAt_zero_one_iff,
    FiberBundle.continuousAt_section F x₀]
  refine and_congr_right fun _ ↦ ⟨fun ⟨K, t, ht, hK⟩ ↦ ⟨K, t ∩ _, inter_mem ht hU, ?_⟩,
    fun ⟨K, t, ht, hK⟩ ↦ ⟨max 1 K, t ∩ _, inter_mem ht hU, ?_⟩⟩
  · simpa only [one_mul] using (LipschitzWith.prod_snd.comp_lipschitzOnWith
      (hK.mono inter_subset_left)).congr fun y hy ↦ by
        simp only [Function.comp_apply, hrep hy.2]
  · exact (LipschitzWith.id.lipschitzOnWith.prodMk (hK.mono inter_subset_left)).congr
      fun y hy ↦ hrep hy.2

end TauCeti
