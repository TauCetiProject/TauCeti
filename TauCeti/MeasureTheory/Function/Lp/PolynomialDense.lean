/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.PolynomialMemLp
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.Lp.UniformApproximation

/-!
# Density of polynomials in `Lᵖ` of a measure on a compact interval

Let `μ` be a finite measure on `ℝ` concentrated on a compact interval `[a, b]`, and let
`p < ∞`. Then every function in `Lᵖ(μ)` is approximated by polynomials in the `Lᵖ` seminorm.
For real and complex scalars, continuous functions approximate it because `μ` is weakly regular.
Weierstrass approximation applies to the real and imaginary parts, and uniform convergence on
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
theorem MemLp.exists_polynomial_eLpNorm_sub_lt {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure ℝ} {a b : ℝ}
    [IsFiniteMeasure (μ.restrict (Icc a b))] {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ℝ → 𝕜}
    (hf : MemLp f p (μ.restrict (Icc a b))) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ P : 𝕜[X], eLpNorm (fun x ↦ f x - P.eval (x : 𝕜)) p (μ.restrict (Icc a b)) < ε := by
  obtain ⟨-, ⟨P, rfl⟩, hP⟩ := hf.exists_mem_eLpNorm_sub_lt_of_forall_ae_dist_lt
    (S := Set.range fun (P : 𝕜[X]) (x : ℝ) ↦ P.eval (x : 𝕜))
    (by
      rintro - ⟨P, rfl⟩
      exact (P.continuous.comp RCLike.continuous_ofReal).aestronglyMeasurable)
    (fun g δ hδ ↦ by
      obtain ⟨u, hu⟩ := exists_polynomial_near_of_continuousOn a b (fun x ↦ RCLike.re (g x))
        (RCLike.continuous_re.comp g.continuous).continuousOn _ (half_pos hδ)
      obtain ⟨v, hv⟩ := exists_polynomial_near_of_continuousOn a b (fun x ↦ RCLike.im (g x))
        (RCLike.continuous_im.comp g.continuous).continuousOn _ (half_pos hδ)
      let φ := algebraMap ℝ 𝕜
      refine ⟨_, ⟨u.map φ + v.map φ * C RCLike.I, rfl⟩,
        ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_⟩
      have hev (r : ℝ[X]) : (r.map φ).eval (x : 𝕜) = ((r.eval x : ℝ) : 𝕜) := by
        rw [← RCLike.algebraMap_eq_ofReal, eval_map, eval₂_at_apply]
      dsimp only
      rw [dist_comm, dist_eq_norm, eval_add, eval_mul, eval_C, hev, hev]
      conv_lhs => arg 1; rhs; rw [← RCLike.re_add_im (g x)]
      rw [add_sub_add_comm, ← sub_mul, ← RCLike.ofReal_sub, ← RCLike.ofReal_sub]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
      have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split <;> simp
      exact (add_lt_add (hu x hx) ((mul_le_of_le_one_right (abs_nonneg _) hI).trans_lt
        (hv x hx))).trans_eq (add_halves δ)) hp hε
  exact ⟨P, hP⟩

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
  obtain ⟨q, hq⟩ := MemLp.exists_polynomial_eLpNorm_sub_lt (𝕜 := ℝ) (a := a) (b := b) hp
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
