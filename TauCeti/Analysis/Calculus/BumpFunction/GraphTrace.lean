/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Integral

/-!
# Test-function traces on the graph of a continuous curve

Given a continuous curve `x = s t` in `ℝ × ℝ` and an open set `W ⊆ ℝ × ℝ`, every `C^n` compactly
supported function `ψ : ℝ → ℝ` whose graph image `{(t, s t) | t ∈ tsupport ψ}` lies in `W` is
the trace on the graph of a `C^n` compactly supported function `φ : ℝ × ℝ → ℝ` supported in `W`,
constructed by multiplying `ψ t` by a smooth cutoff equal to `1` near the compact graph image;
when `ψ ≥ 0`, so is `φ`. This
yields the fundamental lemma of the calculus of variations along the graph.

## Main statements

* `TauCeti.exists_contDiff_hasCompactSupport_graph_trace_eq`: extending a compactly supported `C^n`
  function from the graph of a continuous curve to a compactly supported `C^n` function on `ℝ × ℝ`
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
`{(t, s t) | t ∈ tsupport ψ}` along a continuous curve `x = s t` lies in an open set
`W ⊆ ℝ × ℝ` is the trace on the graph of a `C^n` compactly supported function
`φ : ℝ × ℝ → ℝ` with `tsupport φ ⊆ W`. If `ψ` is nonnegative everywhere, then so is `φ`. -/
theorem exists_contDiff_hasCompactSupport_graph_trace_eq {n : ℕ∞} {W : Set (ℝ × ℝ)}
    {s ψ : ℝ → ℝ} (hW : IsOpen W) (hs : Continuous s) (hψ : ContDiff ℝ n ψ)
    (hψc : HasCompactSupport ψ) (hψW : ∀ t ∈ tsupport ψ, (t, s t) ∈ W) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ n φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ W ∧
      (∀ t, φ (t, s t) = ψ t) ∧ ((∀ t, 0 ≤ ψ t) → ∀ p, 0 ≤ φ p) := by
  have hγ : Continuous fun t ↦ (t, s t) := by fun_prop
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχW⟩ :=
    (hψc.isCompact.image hγ).exists_contDiff_cutoff hW (image_subset_iff.2 hψW)
  have hχ1' (t : ℝ) (ht : t ∈ tsupport ψ) : χ (t, s t) = 1 :=
    interior_subset (hχ1 ⟨t, ht, rfl⟩)
  refine ⟨fun p ↦ ψ p.1 * χ p, (hψ.comp contDiff_fst).mul (hχ.of_le (by exact_mod_cast le_top)),
    hχc.mul_left, (tsupport_mul_subset_right).trans hχW, fun t ↦ ?_,
    fun hψ0 p ↦ mul_nonneg (hψ0 p.1) (hχr (mem_range_self p)).1⟩
  by_cases ht : t ∈ tsupport ψ
  · simp [hχ1' t ht]
  · simp [image_eq_zero_of_notMem_tsupport ht]

/-- **Fundamental lemma along a continuous graph.** A function `J` continuous on
`{t | (t, s t) ∈ W}`, whose integral against the trace `t ↦ φ (t, s t)` vanishes for every `C^n`
compactly supported `φ : ℝ × ℝ → ℝ` with `tsupport φ ⊆ W`, vanishes at every `t` with
`(t, s t) ∈ W`. -/
theorem eq_zero_of_forall_integral_mul_graph_trace_eq_zero {n : ℕ∞} {W : Set (ℝ × ℝ)}
    {s J : ℝ → ℝ} (hW : IsOpen W) (hs : Continuous s)
    (hJ : ContinuousOn J {t | (t, s t) ∈ W})
    (h : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ n φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ t, J t * φ (t, s t) = 0) {t : ℝ} (ht : (t, s t) ∈ W) : J t = 0 := by
  have hT : IsOpen {t | (t, s t) ∈ W} :=
    hW.preimage (continuous_id.prodMk hs)
  refine hT.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hJ
    (fun ψ hψ hψc hψT ↦ ?_) ht
  obtain ⟨φ, hφ, hφc, hφW, htr, -⟩ :=
    exists_contDiff_hasCompactSupport_graph_trace_eq hW hs (hψ.of_le (by exact_mod_cast le_top))
      hψc fun t ht ↦ hψT ht
  simpa [htr, mul_comm] using h φ hφ hφc hφW

end TauCeti
