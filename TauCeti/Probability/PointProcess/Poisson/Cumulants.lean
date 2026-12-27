/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.ComplexMGF
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.MeasureTheory.Function.StronglyMeasurable.DominatedApproximation
import TauCeti.MeasureTheory.Integral.Exp.SubOne
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.PointProcess.Poisson.Intensity
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cumulants of Poisson integrals

For a Poisson random measure `N` with intensity `Λ` and an essentially bounded integrable
function `f`, the cumulant generating function of `∫ f dN` is `t ↦ ∫ (exp (t f) - 1) dΛ`.
Its cumulant of order `n ≥ 1` is `∫ fⁿ dΛ`. The support of `f` may have infinite intensity
and `Λ` need not be σ-finite.

As in `IsPoissonRandomMeasure.integral_cexp_integral`, approximate by simple functions of
finite-measure support dominated by `|f|`. The finite-window formula
`IsPoissonRandomMeasure.mgf_integral` at twice the parameter gives a convergent sequence of
second moments. Thus `TauCeti.tendsto_integral_of_integral_norm_sq_le` applies even though
the exponentials are no longer bounded by one.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace TauCeti.Probability.IsPoissonRandomMeasure

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} {f : X → ℝ} {C : ℝ}

/-- The exponential formula for an essentially bounded integrable function, without a
finite-intensity support restriction. In particular all real exponential moments exist. -/
theorem mgf_integral_of_integrable (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) (t : ℝ) :
    mgf (fun ω ↦ ∫ x, f x ∂N ω) P t = exp (∫ x, (exp (t * f x) - 1) ∂Λ) := by
  have := h.isProbabilityMeasure
  obtain ⟨s, hs, hlim⟩ := hf.aefinStronglyMeasurable.exists_simpleFunc_norm_le
  let Y (k : ℕ) (ω : Ω) := ∫ x, s k x ∂N ω
  have hmgf (u : ℝ) : Tendsto (fun k ↦ mgf (Y k) P u) atTop
      (𝓝 (exp (∫ x, (exp (u * f x) - 1) ∂Λ))) := by
    have heq (k : ℕ) : mgf (Y k) P u = exp (∫ x, (exp (u * s k x) - 1) ∂Λ) := by
      obtain ⟨B, hB⟩ := (s k).exists_forall_norm_le
      exact h.mgf_integral (s k).measurable hB (hs k) u
    simp_rw [heq]
    refine Tendsto.rexp (tendsto_integral_of_dominated_convergence
      (fun x ↦ |u * f x| * exp (|u| * C)) (fun k ↦ ?_)
      ((hf.const_mul u).abs.mul_const _) (fun k ↦ ?_) ?_)
    · exact (by fun_prop : Continuous fun y : ℝ ↦ exp (u * y) - 1
        ).comp_aestronglyMeasurable (s k).aestronglyMeasurable
    · filter_upwards [hlim, hC] with x hx hCx
      have hle : |s k x| ≤ |f x| := hx.1 k
      rw [Real.norm_eq_abs]
      refine (abs_exp_sub_one_le_mul_exp_abs _).trans ?_
      simp only [abs_mul]
      gcongr
      exact hle.trans hCx
    · exact hlim.mono fun x hx ↦ (hx.2.const_mul u).rexp.sub_const 1
  -- At twice the parameter the same limit controls the second moments.
  have h₂ (k : ℕ) : MemLp (fun ω ↦ exp (t * Y k ω)) 2 P := by
    obtain ⟨B, hB⟩ := (s k).exists_forall_norm_le
    have hi := h.integrable_exp_mul_integral (s k).measurable hB (hs k) (2 * t)
    simpa only [ENNReal.ofReal_ofNat] using
      (memLp_exp_iff_integrable_exp_mul (Z := fun ω ↦ t * Y k ω) two_pos).mpr
        (by simpa only [Y, mul_assoc] using hi)
  obtain ⟨B, hB⟩ := (hmgf (2 * t)).isBoundedUnder_le
  refine tendsto_nhds_unique (tendsto_integral_of_integral_norm_sq_le
    (.of_forall h₂) (B := B) ?_
    (tendstoInMeasure_of_tendsto_ae (fun k ↦ (h₂ k).aestronglyMeasurable) ?_)) (hmgf t)
  · simpa only [eventually_map, mgf, Real.norm_eq_abs, sq_abs, ← exp_natCast_mul 2, Nat.cast_ofNat,
      mul_assoc] using hB
  · filter_upwards [h.ae_integrable hf, h.ae_ae_of_ae hlim] with ω hω hlimω
    exact ((tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun k ↦ (s k).aestronglyMeasurable) hω.norm (fun k ↦ hlimω.mono fun _ hx ↦ hx.1 k)
      (hlimω.mono fun _ hx ↦ hx.2)).const_mul t).rexp

/-- The cumulant generating function of a Poisson integral at any real parameter. -/
theorem cgf_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) (t : ℝ) :
    cgf (fun ω ↦ ∫ x, f x ∂N ω) P t = ∫ x, (exp (t * f x) - 1) ∂Λ := by
  rw [cgf, h.mgf_integral_of_integrable hf hC, log_exp]

/-- The cumulant of order `n ≥ 1` of a Poisson integral is the integral of the `n`-th
power of its integrand against the intensity. -/
theorem iteratedDeriv_cgf_integral_zero (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv n (cgf (fun ω ↦ ∫ x, f x ∂N ω) P) 0 = ∫ x, f x ^ n ∂Λ := by
  rw [funext (h.cgf_integral hf hC), MeasureTheory.iteratedDeriv_integral_exp_mul_sub_one hf hC hn]
  simp

end TauCeti.Probability.IsPoissonRandomMeasure
