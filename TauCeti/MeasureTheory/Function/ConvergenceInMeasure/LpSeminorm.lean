/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.PosPart

/-!
# Convergence in measure of Lᵖ errors

If random functions share a lower bound and their Lᵖ errors converge to zero in measure,
the deterministic limit inherits the bound. The two-event estimate combines error controls
without requiring measurable events.
-/

public section

namespace MeasureTheory

open Filter Topology
open scoped ENNReal

/-- An almost sure lower bound passes to a deterministic limit when the Lᵖ errors
converge to zero in measure over the sample space. -/
theorem _root_.AEMeasurable.ae_le_of_tendsto_measure_eLpNorm_sub
    {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {Q : Measure α} {μ : Measure Ω}
    [NeZero μ] {l : Filter ι} [l.NeBot] {f : α → ℝ} {g : ι → Ω → α → ℝ} {δ : ℝ} {p : ℝ≥0∞}
    (hf : AEMeasurable f Q) (hp : p ≠ 0) (hg : ∀ i ω, ∀ᵐ x ∂Q, δ ≤ g i ω x)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ μ {ω | ε ≤
      eLpNorm (fun x ↦ g i ω x - f x) p Q}) l (𝓝 0)) :
    ∀ᵐ x ∂Q, δ ≤ f x := by
  refine ae_le_of_eLpNorm_max_sub_eq_zero hp (by_contra fun hne ↦ ?_)
  obtain ⟨i, hi⟩ := ((h _ (pos_iff_ne_zero.2 hne)).eventually_lt_const
    (Measure.measure_univ_pos.2 (NeZero.ne μ))).exists
  exact hi.ne (congrArg μ (Set.eq_univ_of_forall fun ω ↦ hf.eLpNorm_max_sub_le (hg i ω)))

/-- An event eventually covered by two events of vanishing measure has vanishing measure. -/
theorem tendsto_measure_of_subset_union {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} {l : Filter ι}
    {A B C : (i : ι) → Set (Ω i)}
    (hA : Tendsto (fun i ↦ P i (A i)) l (𝓝 0)) (hB : Tendsto (fun i ↦ P i (B i)) l (𝓝 0))
    (hC : ∀ᶠ i in l, C i ⊆ A i ∪ B i) : Tendsto (fun i ↦ P i (C i)) l (𝓝 0) := by
  refine tendsto_measure_of_subset_biUnion_finset (Finset.univ : Finset Bool)
    (A := fun b i ↦ if b then B i else A i) (fun b _ ↦ Bool.rec hA hB b)
    (hC.mono fun i hi x hx ↦ ?_)
  rcases hi hx with h | h
  · exact Set.mem_biUnion (Finset.mem_univ false) h
  · exact Set.mem_biUnion (Finset.mem_univ true) h

end MeasureTheory
