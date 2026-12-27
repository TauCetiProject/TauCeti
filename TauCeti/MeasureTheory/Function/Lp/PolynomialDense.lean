/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.PolynomialMemLp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Density of polynomials in `Lᵖ` of a measure on a compact interval

Let `μ` be a finite measure on `ℝ` concentrated on a compact interval `[a, b]`, and let
`p < ∞`. Then every function in `Lᵖ(μ)` is approximated by real polynomials in the `Lᵖ` seminorm:
continuous functions approximate it because `μ` is weakly regular, and on `[a, b]` every continuous
function is a uniform limit of polynomials by Weierstrass' theorem, while uniform convergence on
`[a, b]` implies convergence in `Lᵖ(μ)` because `μ` is finite and lives on `[a, b]`. For `1 ≤ p`
this says that the classes of real polynomials are dense in `Lᵖ(μ)`.

This is the step that reduces a density statement in `Lᵖ` of an interval, such as the Müntz
theorems, to the approximation of the monomials `x ^ m`.

## Main results

* `MeasureTheory.MemLp.exists_polynomial_eLpNorm_sub_lt`: for a measure `μ` finite on `[a, b]` and
  `p < ∞`, every function in `Lᵖ([a, b], μ)` is within every `ε > 0` of a polynomial in the `Lᵖ`
  seminorm.
* `TauCeti.denseRange_polynomialEvalLp`: for a finite measure `μ` on `ℝ` with
  `∀ᵐ x ∂μ, x ∈ Icc a b` and `1 ≤ p < ∞`, the real polynomials are dense in `Lᵖ(μ)`; finiteness
  of `μ` is the hypothesis that the constant `1` lies in `Lᵖ(μ)`.
* `TauCeti.topologicalClosure_span_range_toLp_pow_eq_top`: under the same hypotheses, the closed
  linear span of the monomials `x ^ k` in `Lᵖ(μ)` is the whole space.
-/

public section

noncomputable section

open MeasureTheory Set Polynomial
open scoped ENNReal

namespace MeasureTheory

/-- If `μ` is finite on `[a, b]`, every function in `Lᵖ([a, b], μ)`, `p < ∞`, is within every
`ε > 0` of a polynomial in the `Lᵖ` seminorm. -/
theorem MemLp.exists_polynomial_eLpNorm_sub_lt {μ : Measure ℝ} {a b : ℝ}
    [IsFiniteMeasure (μ.restrict (Icc a b))] {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ℝ → ℝ}
    (hf : MemLp f p (μ.restrict (Icc a b))) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ P : ℝ[X], eLpNorm (fun x ↦ f x - P.eval x) p (μ.restrict (Icc a b)) < ε := by
  obtain ⟨η, hη, hadd⟩ := exists_Lp_half ℝ (μ.restrict (Icc a b)) p hε
  obtain ⟨g, -, hfg, hg, -⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp hη.ne'
  -- A uniform bound `δ` on `[a, b]` gives the `Lᵖ` bound `μ [a, b] ^ (1 / p) * δ ≤ η`.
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

namespace TauCeti

/-- **Polynomials are dense in `Lᵖ` of a measure on a compact interval.** For a measure `μ` on
`ℝ` that is concentrated on `[a, b]` and for `1 ≤ p < ∞`, the classes in `Lᵖ(μ)` of the real
polynomials are dense. The monomials lie in `Lᵖ(μ)` exactly when `μ` is finite. -/
theorem denseRange_polynomialEvalLp {μ : Measure ℝ} {a b : ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hmom : ∀ k : ℕ, MemLp (fun x : ℝ ↦ x ^ k) p μ) :
    DenseRange (polynomialEvalLp ℝ hmom) := by
  -- The constant `1 = x ^ 0` lies in `Lᵖ(μ)` with `p < ∞`, so `μ` is finite.
  have : IsFiniteMeasure μ :=
    ⟨((memLp_const_iff hp).1 (by simpa using hmom 0)).resolve_left one_ne_zero⟩
  have hres : μ.restrict (Icc a b) = μ := Measure.restrict_eq_self_of_ae_mem hμ
  refine Metric.denseRange_iff.2 fun u ε hε ↦ ?_
  obtain ⟨q, hq⟩ := MemLp.exists_polynomial_eLpNorm_sub_lt (a := a) (b := b) hp
    (by rw [hres]; exact Lp.memLp u) (ENNReal.ofReal_pos.2 hε).ne'
  refine ⟨q, ?_⟩
  rw [hres] at hq
  rw [Lp.dist_def, polynomialEvalLp_apply,
    eLpNorm_congr_ae ((ae_eq_refl _).sub (MemLp.coeFn_toLp _))]
  exact ENNReal.toReal_lt_of_lt_ofReal (by simpa [Pi.sub_def] using hq)

/-- **The monomials span a dense subspace of `Lᵖ` of a measure on a compact interval.** For a
measure `μ` on `ℝ` that is concentrated on `[a, b]` and for `1 ≤ p < ∞`, the closure of the linear
span of the classes of the monomials `x ^ k` in `Lᵖ(μ)` is the whole space. -/
theorem topologicalClosure_span_range_toLp_pow_eq_top {μ : Measure ℝ} {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hmom : ∀ k : ℕ, MemLp (fun x : ℝ ↦ x ^ k) p μ) :
    (Submodule.span ℝ (range fun k ↦ (hmom k).toLp (fun x : ℝ ↦ x ^ k))).topologicalClosure =
      ⊤ := by
  set K := Submodule.span ℝ (range fun k ↦ (hmom k).toLp (fun x : ℝ ↦ x ^ k))
  have hrange : range (polynomialEvalLp ℝ hmom) ⊆ K := by
    rintro _ ⟨q, rfl⟩
    induction q using Polynomial.induction_on' with
    | add q r hq hr => exact (map_add (polynomialEvalLp ℝ hmom) q r).symm ▸ K.add_mem hq hr
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, polynomialEvalLp_apply,
        MemLp.toLp_congr _ (hmom n) (ae_of_all _ fun x ↦ by simp)]
      exact K.smul_mem c (Submodule.subset_span (mem_range_self n))
  refine Submodule.eq_top_iff'.2 fun u ↦ ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact closure_mono hrange ((denseRange_polynomialEvalLp hμ hp hmom).closure_range ▸ mem_univ u)

end TauCeti
