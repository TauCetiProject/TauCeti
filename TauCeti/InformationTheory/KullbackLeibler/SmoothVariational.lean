/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The Donsker–Varadhan formula over smooth compactly supported functions

On a finite-dimensional real normed space the supremum in the Donsker–Varadhan variational formula
for the relative entropy of two probability measures,

  `klDiv μ ν = sup_f (∫ f dμ - log ∫ exp f dν)`,

is already reached along smooth compactly supported functions `f`. An inequality between relative
entropies that is dual to an inequality for functions can therefore be proved by testing it on
smooth compactly supported functions only, with no regularity assumption on the measures.

A bounded continuous function is the pointwise limit of a uniformly bounded sequence of smooth
compactly supported functions, obtained by smoothing it and cutting it off outside large balls,
and both integrals pass to the limit by dominated convergence.

## Main statements

* `Continuous.exists_seq_contDiff_hasCompactSupport_tendsto`: a continuous function bounded by `C`
  is the pointwise limit of smooth compactly supported functions bounded by `C + 1`.
* `TauCeti.klDiv_eq_iSup_contDiff_hasCompactSupport_integral_sub_log_integral_exp`: the
  Donsker–Varadhan formula over smooth compactly supported functions.

## References

* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time. IV*, Comm. Pure Appl. Math. 36 (1983), 183–212.
-/

public section

open Filter InformationTheory MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous function bounded by `C` on a finite-dimensional real normed space is the pointwise
limit of a sequence of smooth compactly supported functions bounded by `C + 1`. -/
theorem Continuous.exists_seq_contDiff_hasCompactSupport_tendsto {f : E → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    ∃ g : ℕ → E → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n x, |g n x| ≤ C + 1) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  choose h hh hfh using fun n : ℕ ↦ hf.exists_contDiff_approx (n := ⊤)
    (ε := fun _ ↦ 1 / ((n : ℝ) + 1)) continuous_const fun _ ↦ by positivity
  choose χ hχ hχr hχ1 hχc _ using fun n : ℕ ↦
    (isCompact_closedBall (0 : E) n).exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
      (subset_univ _)
  refine ⟨fun n x ↦ χ n x * h n x, fun n ↦ (hχ n).mul (hh n), fun n ↦ (hχc n).mul_right,
    fun n x ↦ ?_, fun x ↦ ?_⟩
  · have h1 : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    have h2 : |h n x| ≤ C + 1 := by
      have h3 := (hfh n).1 x
      rw [Real.dist_eq] at h3
      linarith [abs_sub_abs_le_abs_sub (h n x) (f x), hC x]
    obtain ⟨h4, h5⟩ := hχr n (mem_range_self x)
    rw [abs_mul, abs_of_nonneg h4]
    exact (mul_le_of_le_one_left (abs_nonneg _) h5).trans h2
  · have hlim : Tendsto (fun n ↦ h n x) atTop (𝓝 (f x)) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ ((hfh n).1 x).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
    rw [(hχ1 n x (mem_closedBall_zero_iff.2 (Nat.ceil_le.1 hn))).self_of_nhds, one_mul]

namespace TauCeti

variable [MeasurableSpace E] [BorelSpace E]

/-- The **Donsker–Varadhan variational formula over smooth compactly supported functions**: for
probability measures on a finite-dimensional real normed space, `klDiv μ ν` is the supremum of
`∫ f dμ - log ∫ exp f dν` over smooth compactly supported functions `f`. -/
theorem klDiv_eq_iSup_contDiff_hasCompactSupport_integral_sub_log_integral_exp
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv μ ν = ⨆ (f : E → ℝ) (_ : ContDiff ℝ ∞ f) (_ : HasCompactSupport f),
      ENNReal.ofReal (∫ x, f x ∂μ - Real.log (∫ x, Real.exp (f x) ∂ν)) := by
  have := FiniteDimensional.proper_real E
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun hfc ↦ ?_)
  · rw [klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp]
    refine iSup_le fun f ↦ ?_
    obtain ⟨g, hg, hgc, hgC, hlim⟩ :=
      f.continuous.exists_seq_contDiff_hasCompactSupport_tendsto f.norm_coe_le_norm
    have h1 : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
      tendsto_integral_of_dominated_convergence _
        (fun n ↦ (hg n).continuous.aestronglyMeasurable) (integrable_const (‖f‖ + 1))
        (fun n ↦ ae_of_all _ (hgC n)) (ae_of_all _ hlim)
    have h2 : Tendsto (fun n ↦ ∫ x, Real.exp (g n x) ∂ν) atTop (𝓝 (∫ x, Real.exp (f x) ∂ν)) :=
      tendsto_integral_of_dominated_convergence _
        (fun n ↦ (hg n).continuous.rexp.aestronglyMeasurable)
        (integrable_const (Real.exp (‖f‖ + 1)))
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 (le_of_abs_le (hgC n x)))
        (ae_of_all _ fun x ↦ (Real.continuous_exp.tendsto _).comp (hlim x))
    have hpos : 0 < ∫ x, Real.exp (f x) ∂ν := integral_exp_pos <|
      .of_mem_Icc 0 (Real.exp ‖f‖) f.continuous.measurable.exp.aemeasurable (ae_of_all _ fun x ↦
        ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (le_of_abs_le (f.norm_coe_le_norm x))⟩)
    refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp
      (h1.sub (h2.log hpos.ne'))) fun n ↦ ?_
    exact le_iSup₂_of_le (g n) (hg n) (le_iSup_of_le (hgc n) le_rfl)
  · obtain ⟨C, hC⟩ := hf.continuous.norm.bddAbove_range_of_hasCompactSupport hfc.norm
    have hC' (x : E) : |f x| ≤ C := hC (mem_range_self x)
    exact ofReal_integral_sub_log_integral_exp_le_klDiv
      (.of_mem_Icc (-C) C hf.continuous.aemeasurable (ae_of_all _ fun x ↦ abs_le.1 (hC' x)))
      (.of_mem_Icc 0 (Real.exp C) hf.continuous.measurable.exp.aemeasurable (ae_of_all _ fun x ↦
        ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (le_of_abs_le (hC' x))⟩))

end TauCeti
