/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.PostcompOn
public import TauCeti.Geometry.Manifold.Instances.Icc

/-!
# Interval-valued maps in the weak Whitney topology

A `C^n` map into a closed interval `[a, b]`, `a < b`, is determined by its composite with the
inclusion `[a, b] → ℝ` (`ContMDiffMap.subtypeValIcc`), and the weak Whitney topology sees nothing
beyond that composite: when the model space `E` of the source manifold is locally compact,
composition with the inclusion is an embedding of `C^n⟮I, M; 𝓡∂ 1, Icc a b⟯` into the space of real
`C^n` functions (`ContMDiffMap.isEmbedding_subtypeValIcc_comp`). So continuity of a family of
interval-valued maps can be checked on the real functions, where the linear structure is available.

## Main declarations

* `ContMDiffMap.isEmbedding_subtypeValIcc_comp`: composition with the inclusion `[a, b] → ℝ` is a
  topological embedding, for a locally compact source model.

The reason is that both preferred charts of the interval are affine functions of the real
coordinate, `x ↦ x - a` on `[a, b)` and `x ↦ b - x` on `(a, b]`, with sources cut out by an
inequality on the same affine function. So every preferred chart is the restriction of a smooth
map of `ℝ` to an open set, and `ContMDiffMap.isInducing_comp_of_eqOn_comp_extChartAt` applies.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {n : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]
  {a b : ℝ} [Fact (a < b)]

/-- The real coordinate `r ↦ r - a` or `r ↦ b - r` of the preferred chart of `[a, b]` at `y`. -/
private noncomputable def chartCoordIcc (y : Icc a b) (r : ℝ) : ℝ :=
  if (y : ℝ) < b then r - a else b - r

omit [Fact (a < b)] in
/-- The chart coordinate of `[a, b]` is an affine, hence smooth, function of `ℝ`. -/
private theorem contDiff_chartCoordIcc (y : Icc a b) : ContDiff ℝ n (chartCoordIcc y) := by
  by_cases h : (y : ℝ) < b
  · rw [show chartCoordIcc y = fun r ↦ r - a from funext fun _ ↦ ite_eq_left h]
    exact contDiff_id.sub contDiff_const
  · rw [show chartCoordIcc y = fun r ↦ b - r from funext fun _ ↦ ite_eq_right h]
    exact contDiff_const.sub contDiff_id

/-- The embedding of the real line as the coordinate line of `EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def toEuclideanFinOne : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toContinuousLinearMap

/-- Both preferred charts of `[a, b]` are the coordinate `chartCoordIcc y`, as a point of the
model line. -/
private theorem extChartAt_Icc_eq (y p : Icc a b) :
    extChartAt (𝓡∂ 1) y p = toEuclideanFinOne (chartCoordIcc y p) := by
  rw [TauCeti.extChartAt_Icc_apply]
  split_ifs with h <;> ext <;> simp [toEuclideanFinOne, chartCoordIcc, h, uniqueElim_const]

/-- The source of a preferred chart of `[a, b]` is cut out by its coordinate. -/
private theorem mem_extChartAt_Icc_source_iff_chartCoordIcc_lt (y p : Icc a b) :
    p ∈ (extChartAt (𝓡∂ 1) y).source ↔ chartCoordIcc y p < b - a := by
  rw [TauCeti.mem_extChartAt_Icc_source_iff_apply_zero_lt, extChartAt_Icc_eq]
  simp [toEuclideanFinOne]

/-- **Interval-valued maps embed in real functions.** For `a < b` and a locally compact model
space `E` of the source manifold, composition with the inclusion `[a, b] → ℝ` is an embedding of
the weak Whitney space of `C^n` maps into `[a, b]` into that of real `C^n` functions. -/
theorem isEmbedding_subtypeValIcc_comp [LocallyCompactSpace E] :
    IsEmbedding fun f : C^n⟮I, M; 𝓡∂ 1, Icc a b⟯ ↦ (subtypeValIcc (n := n)).comp f := by
  refine ⟨isInducing_comp_of_eqOn_comp_extChartAt _ fun y ↦
    ⟨toEuclideanFinOne ∘ chartCoordIcc y, {r | chartCoordIcc y r < b - a},
      isOpen_lt (contDiff_chartCoordIcc (n := 0) y).continuous continuous_const,
      (toEuclideanFinOne.contDiff.comp (contDiff_chartCoordIcc y)).contDiffOn, ?_, fun p _ ↦ ?_⟩,
    fun f g hfg ↦ ContMDiffMap.ext fun p ↦ Subtype.val_injective (by
      simpa only [ContMDiffMap.comp_apply, coe_subtypeValIcc] using congrArg (· p) hfg)⟩
  · ext p
    rw [mem_preimage, coe_subtypeValIcc, mem_ofPred_eq,
      mem_extChartAt_Icc_source_iff_chartCoordIcc_lt]
  · rw [Function.comp_apply, coe_subtypeValIcc, extChartAt_Icc_eq, Function.comp_apply]

end ContMDiffMap
