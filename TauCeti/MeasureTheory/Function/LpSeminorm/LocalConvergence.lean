/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Almost everywhere convergence from local `Lᵖ` convergence

Along a measurable exhaustion we can make the `Lᵖ` error small on successively larger sets
and apply the subsequence theorem for convergence in measure to the truncated errors.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-- If the `Lᵖ` error tends to zero on each set of an increasing exhaustion, a single
subsequence converges almost everywhere. No global integrability is needed. -/
theorem exists_subseq_tendsto_ae_of_tendsto_eLpNorm_restrict
    {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : p ≠ 0) {s : ℕ → Set α} (hs : ∀ n, NullMeasurableSet (s n) μ)
    (hmono : Monotone s) (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ s n)
    {u : ℕ → α → F} {f : α → F}
    (hu : ∀ n, Tendsto (fun k ↦ eLpNorm (u k - f) p (μ.restrict (s n))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, Tendsto (fun n ↦ u (φ n) x) atTop (𝓝 (f x)) := by
  have hsmall (n : ℕ) : ∀ᶠ k in atTop, eLpNorm (u k - f) p (μ.restrict (s n)) ≤ (n : ℝ≥0∞)⁻¹ :=
    (hu n).eventually_le_const (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n))
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_eventually hsmall
  let v (n : ℕ) := (s n).indicator (u (φ n) - f)
  have hv : TendstoInMeasure μ v atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) fun n ↦ ?_
    simpa only [v, sub_zero, eLpNorm_indicator_eq_eLpNorm_restrict (hs n)] using h n
  obtain ⟨ψ, hψ, hae⟩ := hv.exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
  filter_upwards [hae, hcover] with x hx hxs
  obtain ⟨m, hm⟩ := hxs
  have ht : Tendsto (fun n ↦ v (ψ n) x + f x) atTop (𝓝 (f x)) := by
    simpa using hx.add_const (f x)
  refine ht.congr' ?_
  filter_upwards [hψ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hn
  simp [v, indicator_of_mem (hmono hn hm)]

end MeasureTheory
