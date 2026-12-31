/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Convergence in measure of Lᵖ errors

If random functions eventually share a lower bound and their Lᵖ errors converge to zero in measure,
the deterministic limit inherits the bound.
-/

public section

namespace MeasureTheory

open Filter Topology
open scoped ENNReal

/-- An eventual almost sure lower bound passes to a deterministic limit when the Lᵖ errors
converge to zero in measure over the sample space. -/
theorem ae_le_of_tendsto_measure_eLpNorm_sub
    {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {Q : Measure α} {μ : Measure Ω}
    [NeZero μ] {l : Filter ι} [l.NeBot]
    {E : Type*} [NormedAddCommGroup E] [Preorder E] [ClosedIciTopology E]
    {f : α → E} {g : ι → Ω → α → E} {δ : E} {p : ℝ≥0∞}
    (hp : p ≠ 0) (hg : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ∀ᵐ x ∂Q, δ ≤ g i ω x)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ μ {ω | ε ≤
      eLpNorm (fun x ↦ g i ω x - f x) p Q}) l (𝓝 0)) :
    ∀ᵐ x ∂Q, δ ≤ f x := by
  obtain ⟨u, -, hu, hu0⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  have hex (n : ℕ) : ∃ v : α → E, (∀ᵐ x ∂Q, δ ≤ v x) ∧ eLpNorm (v - f) p Q ≤ u n := by
    obtain ⟨i, hgi, hi⟩ := (hg.and ((h _ (hu n).1).eventually_lt_const
      (Measure.measure_univ_pos.2 (NeZero.ne μ)))).exists
    by_contra! hbad
    apply hi.not_ge
    exact measure_mono_ae (hgi.mono fun ω hω _ ↦ (hbad (g i ω) hω).le)
  choose v hv hvu using hex
  have hlim : TendstoInMeasure Q v atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm hp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hu0 (fun _ ↦ zero_le) hvu)
  obtain ⟨s, -, hs⟩ := hlim.exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.2 hv, hs] with x hx hxs
  exact ge_of_tendsto hxs (.of_forall fun n ↦ hx (s n))

end MeasureTheory
