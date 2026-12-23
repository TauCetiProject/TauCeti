/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Polynomials are dense in `Lᵖ` of a compact interval

For a measure `μ` on `ℝ` that is finite on compact sets and an exponent `p < ∞`, every function in
`Lᵖ([a, b], μ)` is approximated by polynomials in the `Lᵖ` seminorm. This is Weierstrass'
theorem combined with the density of the continuous functions in `Lᵖ`.

## Main results

* `MeasureTheory.MemLp.exists_polynomial_eLpNorm_sub_lt`: the approximation by polynomials.
-/

public section

open Set Polynomial
open scoped ENNReal

namespace MeasureTheory

/-- Every function in `Lᵖ([a, b], μ)`, `p < ∞`, is within every `ε > 0` of a polynomial in the
`Lᵖ` seminorm. -/
theorem MemLp.exists_polynomial_eLpNorm_sub_lt {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {a b : ℝ} {f : ℝ → ℝ} (hf : MemLp f p (μ.restrict (Icc a b)))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ P : ℝ[X], eLpNorm (fun x ↦ f x - P.eval x) p (μ.restrict (Icc a b)) < ε := by
  obtain ⟨η, hη, hadd⟩ := exists_Lp_half ℝ (μ.restrict (Icc a b)) p hε
  obtain ⟨g, -, hfg, hg, -⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp hη.ne'
  -- A uniform bound `δ` on `[a, b]` gives the `Lᵖ` bound `μ [a, b] ^ (1 / p) * δ ≤ η`.
  have : IsFiniteMeasure (μ.restrict (Icc a b)) := ⟨by simp [isCompact_Icc.measure_lt_top]⟩
  have hC : (μ.restrict (Icc a b)) univ ^ p.toReal⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  obtain ⟨δ, hδ, hδη⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hη.ne'
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn a b g hg.continuousOn δ hδ
  refine ⟨P, ?_⟩
  have hgP : eLpNorm (fun x ↦ g x - P.eval x) p (μ.restrict (Icc a b)) ≤ η := by
    refine (eLpNorm_le_of_ae_bound (C := δ) (by fun_prop) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hP x hx).le
    · rw [ENNReal.ofReal_coe_nnreal, mul_comm]
      exact hδη.le
  have h := hadd (f - g) (fun x ↦ g x - P.eval x) hfg hgP
  simpa [Pi.add_def] using h

end MeasureTheory
