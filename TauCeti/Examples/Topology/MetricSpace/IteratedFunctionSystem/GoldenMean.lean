/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Examples.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.OpenSetCondition

import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.MauldinWilliams

/-!
# The dimension of the golden-mean graph-directed system

The golden-mean system `TauCeti.Examples.goldenMean` satisfies the open set condition with the open
sets `(0, 1)` at the vertex `0` and `(0, 1/2)` at the vertex `1`: the two edges leaving `0` give the
disjoint images `(0, 1/2)` and `(1/2, 3/4)`, and the edge leaving `1` gives `(0, 1/2)`.

The system is strongly connected. Let `φ` be the golden ratio and `s = log φ / log 2`, the exponent
at which the Perron root `(1/2) ^ s * φ` is `1`. By the theorem of Mauldin and Williams both sets of
the attractor have Hausdorff dimension `s ≈ 0.694` and positive and finite `s`-dimensional Hausdorff
measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal goldenRatio

namespace TauCeti.Examples

/-- The golden-mean system satisfies the open set condition, with the open sets `(0, 1)` and
`(0, 1/2)`. -/
theorem openSetCondition_goldenMean : goldenMean.OpenSetCondition := by
  refine GraphIFS.openSetCondition_iff.2 ⟨![Ioo 0 1, Ioo 0 (1 / 2)],
    Fin.forall_fin_two.2 ⟨isOpen_Ioo, isOpen_Ioo⟩,
    Fin.forall_fin_two.2 ⟨by simp, by simp⟩, fun e x hx ↦ ?_, fun e e' he hsrc ↦ ?_⟩
  · fin_cases e <;> simp at hx ⊢ <;> constructor <;> linarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    fin_cases e <;> fin_cases e' <;> simp at he hsrc hx hy hxy <;> linarith

/-- The golden-mean system is strongly connected: the vertex `0` has a loop, and there are edges
`0 → 1` and `1 → 0`. -/
theorem isSStronglyConnected_goldenMean : goldenMean.IsSStronglyConnected :=
  MultiDigraph.isSStronglyConnected_iff_forall_transGen.2 <| Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨.single ⟨0, by simp⟩, .single ⟨1, by simp⟩⟩,
      Fin.forall_fin_two.2
        ⟨.single ⟨2, by simp⟩, .tail (b := 0) (.single ⟨2, by simp⟩) ⟨1, by simp⟩⟩⟩

/-- Both sets of the attractor of the golden-mean system have positive `s`-dimensional Hausdorff
measure for `s = log φ / log 2`, where `φ` is the golden ratio. -/
theorem hausdorffMeasure_pos_of_isAttractor_goldenMean {K : Fin 2 → Set ℝ}
    (hK : goldenMean.IsAttractor K) (v : Fin 2) : 0 < μH[Real.logb 2 φ] (K v) :=
  hK.hausdorffMeasure_pos_of_one_le_perronRoot isSimilarity_goldenMean openSetCondition_goldenMean
    isSStronglyConnected_goldenMean (perronRoot_goldenMean_eq_one_iff.2 rfl).ge v

/-- Both sets of the attractor of the golden-mean system have finite `s`-dimensional Hausdorff
measure for `s = log φ / log 2`, where `φ` is the golden ratio. -/
theorem hausdorffMeasure_lt_top_of_isAttractor_goldenMean {K : Fin 2 → Set ℝ}
    (hK : goldenMean.IsAttractor K) (v : Fin 2) : μH[Real.logb 2 φ] (K v) < ∞ :=
  hK.hausdorffMeasure_lt_top_of_perronRoot_le_one isSStronglyConnected_goldenMean
    (perronRoot_goldenMean_eq_one_iff.2 rfl).le v

/-- Both sets of the attractor of the golden-mean system have Hausdorff dimension `log φ / log 2`,
where `φ` is the golden ratio. -/
theorem dimH_eq_of_isAttractor_goldenMean {K : Fin 2 → Set ℝ} (hK : goldenMean.IsAttractor K)
    (v : Fin 2) : dimH (K v) = ENNReal.ofReal (Real.logb 2 φ) :=
  hK.dimH_eq_of_perronRoot_eq_one isSimilarity_goldenMean openSetCondition_goldenMean
    isSStronglyConnected_goldenMean (perronRoot_goldenMean_eq_one_iff.2 rfl) v

end TauCeti.Examples
