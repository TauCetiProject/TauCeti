/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Analysis.Polynomial.RootMeasure
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Moments
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Roots
import TauCeti.Probability.Moments.WeakConvergence
import TauCeti.RingTheory.Polynomial.Chebyshev.Basis

/-!
# The zeros of the Chebyshev polynomials and the arcsine law

The arcsine law on `[-1, 1]` is `π⁻¹ • Polynomial.Chebyshev.measureT`, the normalized Chebyshev
weight `dx / (π √(1 - x²))`. This file relates it to the root-counting measures
`Polynomial.rootMeasure` and proves that the zeros of `T ℝ n` are distributed by it in the limit.

* `Polynomial.Chebyshev.integral_eval_rootMeasure_T`: Chebyshev–Gauss quadrature, the content of
  Mathlib's `Polynomial.Chebyshev.integral_eq_sumZeroes`, stated for the root-counting measure.
  For `n ≠ 0` the average of a polynomial of degree `< 2 n` over the zeros of `T ℝ n` is its
  integral against the arcsine law.
* `Polynomial.Chebyshev.tendsto_integral_measureT_iff`: Weyl's criterion in Chebyshev form.
  Probability measures carried by `[-1, 1]` converge to the arcsine law, tested against functions
  continuous on `[-1, 1]`, exactly when their integrals of `T ℝ k` tend to zero for every `k ≠ 0`.
  Under `x = cos θ` the functions `T ℝ k` become the characters `cos (k θ)`.
* `Polynomial.Chebyshev.tendsto_integral_rootMeasure_T`: the root-counting measures of `T ℝ n`
  converge to the arcsine law.

Since every measure involved is carried by `[-1, 1]`, convergence is stated on test functions
continuous on `[-1, 1]`. The passage from polynomial test functions to continuous ones is the
compactly supported method of moments,
`MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow`.

## References

* G. Szegő, *Orthogonal Polynomials*, Theorem 12.7.2, the case `α = β = -1/2`.
* L. Kuipers and H. Niederreiter, *Uniform Distribution of Sequences*, Chapter 1, Theorem 2.1.
-/

public section

open MeasureTheory Filter Topology Real
open scoped BoundedContinuousFunction

namespace Polynomial.Chebyshev

open TauCeti (chebyshevRoot chebyshevRoot_mem_Icc roots_T_real_eq_map_chebyshevRoot
  sum_range_eval_T_real_chebyshevRoot integrable_eval_measureT)

/-- The root-counting measure of `T ℝ n` is carried by `[-1, 1]`. -/
theorem rootMeasure_T_compl_Icc_eq_zero (n : ℕ) :
    (T ℝ n).rootMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  simp only [rootMeasure_apply, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero, Multiset.card_eq_zero,
    Multiset.filter_eq_nil]
  refine Or.inl fun x hx ↦ ?_
  rw [roots_T_real_eq_map_chebyshevRoot, Multiset.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact fun h ↦ h (chebyshevRoot_mem_Icc n i)

/-- Chebyshev–Gauss quadrature as a statement about the root-counting measure: for `n ≠ 0`, the
average of a polynomial of degree `< 2 n` over the zeros of `T ℝ n` equals its integral against
the arcsine law `π⁻¹ • measureT`. -/
theorem integral_eval_rootMeasure_T {n : ℕ} (hn : n ≠ 0) {P : ℝ[X]} (hP : P.degree < 2 * n) :
    ∫ x, P.eval x ∂(T ℝ n).rootMeasure = π⁻¹ * ∫ x, P.eval x ∂measureT := by
  have hmem : P ∈ degreeLT ℝ (2 * n) := mem_degreeLT.mpr hP
  rw [← Sequence.span_degreeLT (chebyshevTSequence ℝ) (by simp)] at hmem
  clear hP
  rw [integral_rootMeasure, roots_T_real_eq_map_chebyshevRoot, Multiset.card_map,
    Multiset.card_range]
  induction hmem using Submodule.span_induction with
  | mem P hP =>
    -- Mathlib's `sumZeroes` does not unfold outside its module, so the quadrature is checked
    -- directly on `T k`, `k < 2 n`, by discrete orthogonality.
    obtain ⟨k, hk, rfl⟩ := hP
    simp only [chebyshevTSequence]
    rw [Multiset.map_map, ← Finset.range_val, ← Finset.sum_eq_multiset_sum]
    rcases eq_or_ne k 0 with rfl | hk₀
    · rw [Nat.cast_zero, integral_eval_T_real_measureT_zero, inv_mul_cancel₀ pi_ne_zero]
      simp [hn]
    · rw [integral_eval_T_real_measureT_of_ne_zero (Int.natCast_ne_zero.mpr hk₀), mul_zero]
      simp only [Function.comp_apply]
      rw [sum_range_eval_T_real_chebyshevRoot hk₀ (Set.mem_Iio.mp hk), zero_div]
  | zero => simp
  | add P Q _ _ hP hQ =>
    simp only [eval_add, Multiset.sum_map_add, add_div]
    rw [integral_add (integrable_eval_measureT P) (integrable_eval_measureT Q), hP, hQ, mul_add]
  | smul c P _ hP =>
    simp only [eval_smul, smul_eq_mul, Multiset.sum_map_mul_left, mul_div_assoc,
      integral_const_mul, hP]
    ring

/-- The arcsine law `π⁻¹ • measureT` on `[-1, 1]` is a probability measure. -/
instance isProbabilityMeasure_inv_smul_measureT :
    IsProbabilityMeasure ((ENNReal.ofReal π)⁻¹ • measureT) := by
  constructor
  rw [smul_apply, TauCeti.chebyshevMeasureT_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr pi_pos).ne' ENNReal.ofReal_ne_top]

/-- Integrals against the arcsine law `π⁻¹ • measureT` are `π⁻¹` times integrals against
`measureT`. -/
theorem integral_inv_smul_measureT (f : ℝ → ℝ) :
    ∫ x, f x ∂((ENNReal.ofReal π)⁻¹ • measureT) = π⁻¹ * ∫ x, f x ∂measureT := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul]

/-- A polynomial is integrable against a finite measure carried by `[-1, 1]`. -/
private lemma integrable_eval_of_compl_Icc_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (Q : ℝ[X]) : Integrable (fun x ↦ Q.eval x) μ := by
  have := Q.continuous.continuousOn.integrableOn_compact (μ := μ)
    (isCompact_Icc (a := -1) (b := 1))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ)] at this

/-- If the integrals of `T ℝ k`, `k ≠ 0`, against probability measures carried by `[-1, 1]` tend
to zero, then the integral of every polynomial tends to its integral against the arcsine law. -/
private lemma tendsto_integral_eval_of_tendsto_integral_eval_T {ι : Type*} {l : Filter ι}
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (h : ∀ k : ℕ, k ≠ 0 → Tendsto (fun i ↦ ∫ x, (T ℝ k).eval x ∂μ i) l (𝓝 0)) (P : ℝ[X]) :
    Tendsto (fun i ↦ ∫ x, P.eval x ∂μ i) l (𝓝 (π⁻¹ * ∫ x, P.eval x ∂measureT)) := by
  -- Both sides are linear in `P`, so it suffices to check the Chebyshev basis.
  have hP : P ∈ Submodule.span ℝ (Set.range (chebyshevTBasis (R := ℝ))) := by
    rw [Module.Basis.span_eq]
    exact Submodule.mem_top
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨k, rfl⟩ := hP
    rw [chebyshevTBasis_apply]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [Nat.cast_zero, integral_eval_T_real_measureT_zero, inv_mul_cancel₀ pi_ne_zero]
      simpa using tendsto_const_nhds
    · rw [integral_eval_T_real_measureT_of_ne_zero (Int.natCast_ne_zero.mpr hk), mul_zero]
      exact h k hk
  | zero => simpa using tendsto_const_nhds
  | add P Q _ _ hP hQ =>
    simp only [eval_add]
    simp_rw [integral_add (integrable_eval_of_compl_Icc_eq_zero (hμ _) P)
      (integrable_eval_of_compl_Icc_eq_zero (hμ _) Q)]
    rw [integral_add (integrable_eval_measureT P) (integrable_eval_measureT Q), mul_add]
    exact hP.add hQ
  | smul c P _ hP =>
    simp only [eval_smul, smul_eq_mul, integral_const_mul, mul_left_comm π⁻¹ c]
    exact hP.const_mul c

/-- **Weyl's criterion in Chebyshev form.** Probability measures `μ i` carried by `[-1, 1]`
converge to the arcsine law `π⁻¹ • measureT`, tested against every function continuous on
`[-1, 1]`, if and only if `∫ T ℝ k ∂μ i → 0` for every `k ≠ 0`. -/
theorem tendsto_integral_measureT_iff {ι : Type*} {l : Filter ι} {μ : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    (∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1) 1) →
        Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (π⁻¹ * ∫ x, f x ∂measureT))) ↔
      ∀ k : ℕ, k ≠ 0 → Tendsto (fun i ↦ ∫ x, (T ℝ k).eval x ∂μ i) l (𝓝 0) := by
  refine ⟨fun h k hk ↦ ?_, fun h f hf ↦ ?_⟩
  · have := h _ (T ℝ k).continuous.continuousOn
    rwa [integral_eval_T_real_measureT_of_ne_zero (Int.natCast_ne_zero.mpr hk), mul_zero]
      at this
  have hint (Q : ℝ[X]) (i : ι) : Integrable (fun x ↦ Q.eval x) (μ i) :=
    integrable_eval_of_compl_Icc_eq_zero (hμ i) Q
  have hpoly (P : ℝ[X]) := tendsto_integral_eval_of_tendsto_integral_eval_T hμ h P
  -- The method of moments upgrades this to weak convergence of probability measures.
  let ν : ProbabilityMeasure ℝ := ⟨_, isProbabilityMeasure_inv_smul_measureT⟩
  let μs : ι → ProbabilityMeasure ℝ := fun i ↦ ⟨μ i, inferInstance⟩
  have hweak : Tendsto μs l (𝓝 ν) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow
      (isCompact_Icc (a := -1) (b := 1)) ?_
      (fun n ↦ .of_forall fun i ↦ by simpa [μs] using hint (X ^ (2 * n)) i)
      fun n ↦ ?_
    · have hT : measureT (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := ae_iff.mp TauCeti.ae_mem_Icc_measureT
      simp only [ν, ProbabilityMeasure.coe_mk, smul_apply, hT, smul_zero]
    · simpa [μs, ν, integral_inv_smul_measureT, ENNReal.toReal_ofReal pi_pos.le] using
        hpoly (X ^ n)
  -- Finally, test against a bounded continuous function that agrees with `f` on `[-1, 1]`.
  let g : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact ⟨Set.domRestrict _ f, hf.domRestrict⟩).compContinuous
      ⟨Set.projIcc (-1) 1 (by norm_num), continuous_projIcc⟩
  have hg {ν : Measure ℝ} (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (-1 : ℝ) 1) :
      ∫ x, g x ∂ν = ∫ x, f x ∂ν :=
    integral_congr_ae (hν.mono fun x hx ↦ by simp [g, Set.projIcc_of_mem _ hx])
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak g
  simp only [μs, ν, ProbabilityMeasure.coe_mk, integral_inv_smul_measureT,
    hg TauCeti.ae_mem_Icc_measureT, hg (ae_iff.mpr (hμ _))] at this
  exact this

/-- **The zeros of the Chebyshev polynomials are distributed by the arcsine law.** For every
function `f` continuous on `[-1, 1]`, the average of `f` over the zeros of `T ℝ n` tends to the
integral of `f` against the arcsine law `π⁻¹ • measureT`. -/
theorem tendsto_integral_rootMeasure_T {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(T ℝ n).rootMeasure) atTop
      (𝓝 (π⁻¹ * ∫ x, f x ∂measureT)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have (n : ℕ) : IsProbabilityMeasure (T ℝ ((n + 1 : ℕ) : ℤ)).rootMeasure :=
    isProbabilityMeasure_rootMeasure (by rw [roots_T_real_eq_map_chebyshevRoot]; simp)
  refine (tendsto_integral_measureT_iff fun n ↦ rootMeasure_T_compl_Icc_eq_zero _).mpr
    (fun k hk ↦ ?_) f hf
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
  dsimp only
  rw [integral_eval_rootMeasure_T (n := n + 1) (by omega) (by rw [degree_T]; norm_cast; omega),
    integral_eval_T_real_measureT_of_ne_zero (Int.natCast_ne_zero.mpr hk), mul_zero]

end Polynomial.Chebyshev
