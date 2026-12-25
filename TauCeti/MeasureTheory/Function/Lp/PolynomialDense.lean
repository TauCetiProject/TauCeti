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
`1 ≤ p < ∞`. Then the classes of real polynomials are dense in `Lᵖ(μ)`: bounded continuous
functions are dense in `Lᵖ(μ)` because `μ` is weakly regular, and on `[a, b]` every continuous
function is a uniform limit of polynomials by Weierstrass' theorem, while uniform convergence on
`[a, b]` implies convergence in `Lᵖ(μ)` because `μ` is finite and lives on `[a, b]`.

This is the step that reduces a density statement in `Lᵖ` of an interval, such as the Müntz
theorems, to the approximation of the monomials `x ^ m`.

## Main results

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
  refine Metric.denseRange_iff.2 fun u ε hε ↦ ?_
  -- Approximate `u` by a bounded continuous `g`, and `g` uniformly on `[a, b]` by a polynomial.
  obtain ⟨g, hg, hgmem⟩ := (Lp.memLp u).exists_boundedContinuous_eLpNorm_sub_le hp
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  set M := (μ univ ^ p.toReal⁻¹).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b g g.continuous.continuousOn
    (ε / (4 * (M + 1))) (by positivity)
  have hgq : eLpNorm (⇑g - fun x ↦ q.eval x) p μ ≤ ENNReal.ofReal (ε / 4) := by
    refine (eLpNorm_le_of_ae_bound (C := ε / (4 * (M + 1)))
      ((map_continuous g).sub q.continuous).aestronglyMeasurable ?_).trans ?_
    · filter_upwards [hμ] with x hx
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      exact (hq x hx).le
    · rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (measure_ne_top μ univ)), ← ENNReal.ofReal_mul hM]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) four_pos]
      nlinarith
  have h₁ : dist u (hgmem.toLp g) ≤ ε / 2 := by
    rw [Lp.dist_def, eLpNorm_congr_ae ((ae_eq_refl _).sub hgmem.coeFn_toLp)]
    exact ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hg
  have h₂ : dist (hgmem.toLp g) (polynomialEvalLp ℝ hmom q) ≤ ε / 4 := by
    rw [polynomialEvalLp_apply, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_eq_of_le ?_ hgq)
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  exact ⟨q, (dist_triangle _ _ _).trans_lt (by linarith)⟩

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
