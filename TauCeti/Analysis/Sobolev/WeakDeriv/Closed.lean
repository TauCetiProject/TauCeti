/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Weak differentiability is a closed relation

For exponents `1 ≤ q, p ≤ ∞`, the pairs `(u, D) ∈ L^q × Lᵖ` such that `D` is a weak Fréchet
derivative of `u` on an open set `Ω` form a closed set. The two exponents are independent, and
`Ω` may have infinite measure: weak derivatives are local, and on a relatively compact open set
convergence in `L^q` and in `Lᵖ` both imply convergence in `L¹`, under which weak derivatives pass
to the limit (`TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub`).

## Main declarations

* `TauCeti.isClosed_setOf_hasWeakFDerivOn`: weak differentiability is closed in `L^q × Lᵖ`.
-/

public section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

/-- **Weak differentiability is closed in `L^q × Lᵖ`**, for any `1 ≤ q, p ≤ ∞`: if `uₙ → u` in
`L^q`, `Dₙ → D` in `Lᵖ` and `Dₙ` is a weak derivative of `uₙ` on `Ω`, then `D` is a weak derivative
of `u` on `Ω`. Both spaces are those of the restriction of `μ` to `Ω`. -/
theorem isClosed_setOf_hasWeakFDerivOn (Ω : Opens E) :
    IsClosed {z : Lp V q (μ.restrict Ω) × Lp (E →L[ℝ] V) p (μ.restrict Ω) |
      HasWeakFDerivOn μ Ω z.1 z.2} := by
  refine IsSeqClosed.isClosed fun z w hz hzw ↦ ?_
  rw [Prod.tendsto_iff] at hzw
  refine hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun U hU hUΩ ↦ ?_
  have hUΩ' : (U : Set E) ⊆ Ω := subset_closure.trans hUΩ
  have hμU : μ.restrict Ω U < ∞ := (measure_mono subset_closure).trans_lt hU.measure_lt_top
  have hr : (μ.restrict Ω).restrict U = μ.restrict U := Measure.restrict_restrict_of_subset hUΩ'
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    ((locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp w.1).locallyIntegrable Fact.out)).mono_set hUΩ')
    (fun v ↦ (locallyIntegrableOn_of_locallyIntegrable_restrict
      (((Lp.memLp w.2).continuousLinearMap_comp
        (ContinuousLinearMap.apply ℝ V v)).locallyIntegrable Fact.out)).mono_set hUΩ')
    (fun n ↦ (hz n).mono hUΩ')
    (hr ▸ tendsto_setLIntegral_enorm_sub_of_tendsto_Lp hμU hzw.1 (fun _ ↦ .rfl) .rfl)
    (hr ▸ tendsto_setLIntegral_enorm_sub_of_tendsto_Lp hμU hzw.2 (fun _ ↦ .rfl) .rfl)

end TauCeti
