/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Topology.Order.Monotone.Convergence

/-!
# Integrating finite extrema along a dense sequence

For real processes with continuous paths and an integrable envelope, a bound on the expected
maximum over every finite sample passes to the expected supremum. The parameter space need not
be compact, nor does the supremum have to be attained. The dual result treats minima.

The expected maximum of finitely many integrable real functions is at least the integral of
each of them (`TauCeti.integral_le_integral_finset_sup'`); in particular it is nonnegative when
one of them has nonnegative integral.
-/

public section

open MeasureTheory Filter Topology Finset

/-- The expected maxima over the first `k + 1` terms of a dense sequence converge to the
expected supremum of a process with almost surely continuous paths and an integrable envelope. -/
theorem DenseRange.tendsto_integral_sup'_ciSup {T Ω : Type*} [TopologicalSpace T]
    [MeasurableSpace Ω] {μ : Measure Ω} {u : ℕ → T} (hu : DenseRange u)
    {f : Ω → T → ℝ} (hf : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x)) {b : Ω → ℝ} (hb : Integrable b μ)
    (hbound : ∀ᵐ x ∂μ, ∀ t, ‖f x t‖ ≤ b x) :
    Tendsto (fun k : ℕ ↦ ∫ x, univ.sup' univ_nonempty (fun i : Fin (k + 1) ↦ f x (u i)) ∂μ)
      atTop (𝓝 (∫ x, ⨆ t, f x t ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence b (fun k ↦ ?_) hb (fun k ↦ ?_) ?_
  · refine Integrable.aestronglyMeasurable (integrable_finset_sup' _ fun i _ ↦ ?_)
    exact hb.mono' (hf (u i)) (hbound.mono fun x hx ↦ hx _)
  · filter_upwards [hbound] with x hx
    obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i : Fin (k + 1) ↦ f x (u i))
    rw [hi]
    exact hx _
  filter_upwards [hc, hbound] with x hcx hx
  rw [← Dense.ciSup' hu hcx, iSup_range']
  have heq (k : ℕ) : univ.sup' univ_nonempty (fun i : Fin (k + 1) ↦ f x (u i)) =
      (range (k + 1)).sup' nonempty_range_add_one (fun i ↦ f x (u i)) := by
    simp only [sup'_eq_csSup_image, coe_univ, Set.image_univ, coe_range]
    rw [← Fin.range_val, ← Set.range_comp]
    rfl
  simp only [heq]
  exact TauCeti.tendsto_finset_sup'_ciSup (fun _ _ h ↦ range_mono (Nat.succ_le_succ h))
    (fun _ ↦ nonempty_range_add_one) (fun i ↦ ⟨i, mem_range.mpr i.lt_succ_self⟩)
    ⟨b x, by rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (hx _)⟩

/-- The expected minima over the first `k + 1` terms of a dense sequence converge to the
expected infimum of a process with almost surely continuous paths and an integrable envelope. -/
theorem DenseRange.tendsto_integral_inf'_ciInf {T Ω : Type*} [TopologicalSpace T]
    [MeasurableSpace Ω] {μ : Measure Ω} {u : ℕ → T} (hu : DenseRange u)
    {f : Ω → T → ℝ} (hf : ∀ t, AEStronglyMeasurable (fun x ↦ f x t) μ)
    (hc : ∀ᵐ x ∂μ, Continuous (f x)) {b : Ω → ℝ} (hb : Integrable b μ)
    (hbound : ∀ᵐ x ∂μ, ∀ t, ‖f x t‖ ≤ b x) :
    Tendsto (fun k : ℕ ↦ ∫ x, univ.inf' univ_nonempty (fun i : Fin (k + 1) ↦ f x (u i)) ∂μ)
      atTop (𝓝 (∫ x, ⨅ t, f x t ∂μ)) := by
  have h := hu.tendsto_integral_sup'_ciSup (f := fun x t ↦ -f x t) (fun t ↦ (hf t).neg)
    (hc.mono fun _ hx ↦ hx.neg) hb (by simpa only [norm_neg] using hbound)
  simpa only [sup'_univ_eq_ciSup, inf'_univ_eq_ciInf, ← sSup_range, ← sInf_range,
    ← Set.neg_range, Real.sSup_neg, integral_neg, neg_neg] using h.neg

namespace TauCeti

/-- The expected maximum of finitely many integrable real functions is at least the integral of
each of them. -/
theorem integral_le_integral_finset_sup' {X κ : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Finset κ} (hs : s.Nonempty) {f : κ → X → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) {i : κ}
    (hi : i ∈ s) : ∫ x, f i x ∂μ ≤ ∫ x, s.sup' hs (fun j ↦ f j x) ∂μ :=
  integral_mono (hf i hi) (integrable_finset_sup' hs hf) fun x ↦ le_sup' (fun j ↦ f j x) hi

end TauCeti
