/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Elementary tail bounds

## Main results

* `TauCeti.measureReal_le_abs_le_add`: the tail event of an absolute value is the union of the
  upper and lower tails, so its measure is at most the sum of their measures.
* `TauCeti.tendsto_measure_natCast_lt_of_ae_lt_top`: if some tail `μ {n < X}` is finite, the tail
  `μ {n < X}` of an almost everywhere measurable, almost everywhere finite `ℕ∞`-valued
  function `X` tends to `0`.
-/

public section

open MeasureTheory Filter Topology

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The measure of the event `ε ≤ |f|` is at most the sum of the measures of the upper tail
`ε ≤ f` and the lower tail `ε ≤ -f`. -/
theorem measureReal_le_abs_le_add {f : Ω → ℝ} {ε : ℝ} :
    μ.real {ω | ε ≤ |f ω|} ≤
      μ.real {ω | ε ≤ f ω} + μ.real {ω | ε ≤ -f ω} := by
  have hset : {ω | ε ≤ |f ω|} = {ω | ε ≤ f ω} ∪ {ω | ε ≤ -f ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_abs'.1 h with h' | h'
      · exact Or.inr (by linarith)
      · exact Or.inl h'
    · rintro (h | h)
      · exact le_abs'.2 (Or.inr h)
      · exact le_abs'.2 (Or.inl (by linarith))
  rw [hset]
  exact measureReal_union_le _ _

/-- For an almost everywhere measurable `X : Ω → ℕ∞` that is almost everywhere finite and has
one tail `μ {n < X}` of finite measure, the measure of the event `n < X` tends to `0` as `n`
tends to infinity. -/
theorem tendsto_measure_natCast_lt_of_ae_lt_top {X : Ω → ℕ∞}
    (hfin : ∃ n : ℕ, μ {ω | (n : ℕ∞) < X ω} ≠ ⊤) (hX : AEMeasurable X μ)
    (h : ∀ᵐ ω ∂μ, X ω < ⊤) :
    Tendsto (fun n : ℕ => μ {ω | (n : ℕ∞) < X ω}) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => {ω | (n : ℕ∞) < X ω})
    (fun n => hX.nullMeasurable (MeasurableSet.of_discrete : MeasurableSet (Set.Ioi (n : ℕ∞))))
    (fun _ _ hmn _ hω => (ENat.natCast_le_natCast.2 hmn).trans_lt hω) hfin
  rwa [measure_mono_null (fun ω hω => (ENat.eq_top_iff_forall_gt.2
    (Set.mem_iInter.1 hω)).not_lt) (ae_iff.1 h)] at hlim

end TauCeti
