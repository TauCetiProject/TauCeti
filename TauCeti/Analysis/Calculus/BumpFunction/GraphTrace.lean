/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Test-function traces on the graph of a smooth curve

Given a `C^n` curve `x = s t` in `ℝ × ℝ` and an open set `W ⊆ ℝ × ℝ`, every `C^n` compactly
supported function `ψ : ℝ → ℝ` whose graph image `{(t, s t) | t ∈ tsupport ψ}` lies in `W` is
the trace on the graph of a `C^n` compactly supported function `φ : ℝ × ℝ → ℝ` supported in `W`,
constructed by multiplying `ψ t` by a smooth bump in `x - s t`; when `ψ ≥ 0`, so is `φ`. This
yields the fundamental lemma of the calculus of variations along the graph.

## Main statements

* `TauCeti.exists_contDiff_hasCompactSupport_graph_trace_eq`: extending a compactly supported `C^n`
  function from the graph of a `C^n` curve to a compactly supported `C^n` function on `ℝ × ℝ`
  supported in `W`, preserving nonnegativity.
* `TauCeti.eq_zero_of_forall_integral_mul_graph_trace_eq_zero`: a continuous function on
  `{t | (t, s t) ∈ W}` orthogonal to the graph trace of every `C^n` test function supported in `W`
  vanishes there.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace TauCeti

/-- A `C^n` compactly supported function `ψ : ℝ → ℝ` whose graph image
`{(t, s t) | t ∈ tsupport ψ}` along a `C^n` curve `x = s t` lies in an open set `W ⊆ ℝ × ℝ` is
the trace on the graph of a `C^n` compactly supported function `φ : ℝ × ℝ → ℝ` with
`tsupport φ ⊆ W`. If `ψ` is nonnegative everywhere, then so is `φ`. -/
theorem exists_contDiff_hasCompactSupport_graph_trace_eq {n : ℕ∞} {W : Set (ℝ × ℝ)}
    {s ψ : ℝ → ℝ} (hW : IsOpen W) (hs : ContDiff ℝ n s) (hψ : ContDiff ℝ n ψ)
    (hψc : HasCompactSupport ψ) (hψW : ∀ t ∈ tsupport ψ, (t, s t) ∈ W) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ n φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ W ∧
      (∀ t, φ (t, s t) = ψ t) ∧ ((∀ t, 0 ≤ ψ t) → ∀ p, 0 ≤ φ p) := by
  have := hs.continuous
  have hγ : Continuous fun t ↦ (t, s t) := by fun_prop
  have hK := hψc.isCompact.image hγ
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW (image_subset_iff.2 hψW)
  let β : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hβ0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  -- The support lies in the closed `δ`-neighbourhood of the curve over `tsupport ψ`.
  have hS : tsupport (fun p : ℝ × ℝ ↦ ψ p.1 * β (p.2 - s p.1)) ⊆
      {p | p.1 ∈ tsupport ψ ∧ |p.2 - s p.1| ≤ δ} := by
    refine closure_minimal (fun p hp ↦ ?_) (((isClosed_tsupport ψ).preimage continuous_fst).inter
      (isClosed_le (f := fun p : ℝ × ℝ ↦ |p.2 - s p.1|) (by fun_prop) continuous_const))
    have hψp : ψ p.1 ≠ 0 := left_ne_zero_of_mul hp
    have hβp : p.2 - s p.1 ∈ Function.support β := right_ne_zero_of_mul hp
    rw [β.support_eq, Metric.mem_ball, Real.dist_0_eq_abs] at hβp
    exact ⟨subset_tsupport _ hψp, hβp.le⟩
  have hSδ : {p : ℝ × ℝ | p.1 ∈ tsupport ψ ∧ |p.2 - s p.1| ≤ δ} ⊆ Metric.cthickening δ
      ((fun t ↦ (t, s t)) '' tsupport ψ) := fun p hp ↦
    Metric.mem_cthickening_of_dist_le p (p.1, s p.1) δ _ ⟨p.1, hp.1, rfl⟩ (by
      simpa [Prod.dist_eq, Real.dist_eq] using hp.2)
  refine ⟨fun p ↦ ψ p.1 * β (p.2 - s p.1), (hψ.comp contDiff_fst).mul
    ((β.contDiff.of_le (by exact_mod_cast le_top)).comp (contDiff_snd.sub (hs.comp contDiff_fst))),
    (hK.cthickening).of_isClosed_subset (isClosed_tsupport _) (hS.trans hSδ),
    hS.trans (hSδ.trans hδW), fun t ↦ by simp [hβ0],
    fun hψ0 p ↦ mul_nonneg (hψ0 p.1) β.nonneg⟩

/-- **Fundamental lemma along a `C^n` graph.** A function `J` continuous on `{t | (t, s t) ∈ W}`,
whose integral against the trace `t ↦ φ (t, s t)` vanishes for every `C^n` compactly supported
`φ : ℝ × ℝ → ℝ` with `tsupport φ ⊆ W`, vanishes at every `t` with `(t, s t) ∈ W`. -/
theorem eq_zero_of_forall_integral_mul_graph_trace_eq_zero {n : ℕ∞} {W : Set (ℝ × ℝ)}
    {s J : ℝ → ℝ} (hW : IsOpen W) (hs : ContDiff ℝ n s)
    (hJ : ContinuousOn J {t | (t, s t) ∈ W})
    (h : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ n φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ t, J t * φ (t, s t) = 0) {t : ℝ} (ht : (t, s t) ∈ W) : J t = 0 := by
  have hT : IsOpen {t | (t, s t) ∈ W} :=
    hW.preimage (continuous_id.prodMk hs.continuous)
  have hae := hT.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hJ.locallyIntegrableOn hT.measurableSet) fun ψ hψ hψc hψT ↦ by
      obtain ⟨φ, hφ, hφc, hφW, htr, -⟩ :=
        exists_contDiff_hasCompactSupport_graph_trace_eq hW hs (hψ.of_le (by exact_mod_cast le_top))
          hψc fun t ht ↦ hψT ht
      simpa [htr, mul_comm] using h φ hφ hφc hφW
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hT.measurableSet).2 hae) hT hJ
    continuousOn_const ht

end TauCeti
