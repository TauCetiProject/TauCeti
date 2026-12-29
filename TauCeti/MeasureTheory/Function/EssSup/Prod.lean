/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Measure.Prod.Diagonal

/-!
# The essential supremum of a function of the difference

For measures `μ` and `ν` on a topological additive group that charge every nonempty open set, with
`ν` giving no mass to points, the essential supremum over `μ.prod ν` of `(x, y) ↦ g (x - y)` is the
supremum of `g` off the origin, as long as `g` is continuous there
(`TauCeti.essSup_comp_fst_sub_snd`). The diagonal, where `x - y = 0`, is null.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

/-- **The essential supremum of `g (x - y)`**: for `μ` and `ν` positive on open sets and `ν`
without atoms, the essential supremum of `(x, y) ↦ g (x - y)` over `μ.prod ν` is the supremum of `g`
off the origin, for `g` continuous there. -/
theorem essSup_comp_fst_sub_snd {E : Type*} [TopologicalSpace E] [AddGroup E]
    [IsTopologicalAddGroup E] [MeasurableSpace E] [MeasurableEq E] {μ ν : Measure E}
    [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] [SFinite ν] [NullSingletonClass ν]
    {g : E → ℝ≥0∞} (hg : ∀ ξ ≠ 0, ContinuousAt g ξ) :
    essSup (fun q : E × E ↦ g (q.1 - q.2)) (μ.prod ν) = ⨆ (ξ : E) (_ : ξ ≠ 0), g ξ := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun ξ hξ ↦ ?_)
  · filter_upwards [Measure.ae_fst_ne_snd_prod μ ν] with q hq
    exact le_iSup₂_of_le (q.1 - q.2) (sub_ne_zero.2 hq) le_rfl
  · have hg₀ : ContinuousAt g (ξ - 0) := by
      rw [sub_zero]
      exact hg ξ hξ
    have hc : ContinuousAt (fun q : E × E ↦ g (q.1 - q.2)) (ξ, 0) :=
      ContinuousAt.comp (f := fun q : E × E ↦ q.1 - q.2) hg₀ (by fun_prop)
    simpa using le_essSup_of_lowerSemicontinuousAt (μ := μ.prod ν) hc.lowerSemicontinuousAt
      (by simp only [Measure.support_eq_univ, Set.mem_univ])

end TauCeti
