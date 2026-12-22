/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Scalar measures are determined by their integrals of test functions

Let `Ω` be an open set of a finite-dimensional real normed space `E` and let `𝕜` be `ℝ` or `ℂ`
(any `RCLike` field). A `𝕜`-valued measure `μ` on the subspace `Ω` is determined by the integrals
`∫ ψ dμ` of the real test functions `ψ ∈ 𝓓(Ω, ℝ)`
(`MeasureTheory.VectorMeasure.ext_of_integral_testFunction_eq`).

This is how a measure is identified from a distribution it represents, for instance the
distributional derivative of a function of bounded variation. It refines the uniqueness of scalar
measures of regular variation tested against compactly supported continuous functions,
`MeasureTheory.VectorMeasure.ext_of_integral_eq_on_compactlySupported`, in two ways. A
compactly supported continuous function on `Ω` is a uniform limit of test functions supported in
one compact subset of `Ω`
(`CompactlySupportedContinuousMap.exists_isCompact_forall_exists_testFunction_dist_le`), and the
integrals against a measure of finite variation converge along such a limit. And no regularity
hypothesis is needed: the variation of a scalar measure is finite
(`MeasureTheory.VectorMeasure.isFiniteMeasure_variation`), and a finite measure on the
`σ`-compact metrizable space `Ω` is regular.
-/

public section

open MeasureTheory ContinuousLinearMap TopologicalSpace Set
open scoped CompactlySupported Distributions

namespace MeasureTheory.VectorMeasure

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜] {Ω : Opens E}

/-- **Uniqueness of scalar measures tested against test functions.** On an open set `Ω` of a
finite-dimensional real normed space, two scalar measures with the same integral of every real
test function `ψ ∈ 𝓓(Ω, ℝ)` are equal. -/
theorem ext_of_integral_testFunction_eq {μ ν : VectorMeasure Ω 𝕜}
    (h : ∀ ψ : 𝓓(Ω, ℝ), ∫ᵛ x, (ψ x : 𝕜) ∂[mul ℝ 𝕜; μ] = ∫ᵛ x, (ψ x : 𝕜) ∂[mul ℝ 𝕜; ν]) :
    μ = ν := by
  have := Ω.isOpen.locallyCompactSpace
  refine ext_of_integral_eq_on_compactlySupported fun f => ?_
  -- Compare both integrals of `f` with those of a uniformly close test function.
  obtain ⟨K, -, -, -, hψ⟩ := f.exists_isCompact_forall_exists_testFunction_dist_le (F := ℝ)
  set C := μ.variation.real univ + ν.variation.real univ
  refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨ψ, -, hψf⟩ := hψ (ε / (C + 1)) (by positivity)
  -- Uniformly close functions have integrals within the total variation times the distance.
  have hclose (ρ : VectorMeasure Ω 𝕜) (g : C_c(Ω, ℝ)) (hg : ∀ x, dist (f x) (g x) ≤ ε / (C + 1)) :
      dist (∫ᵛ x, (f x : 𝕜) ∂[mul ℝ 𝕜; ρ]) (∫ᵛ x, (g x : 𝕜) ∂[mul ℝ 𝕜; ρ]) ≤
        ε / (C + 1) * ρ.variation.real univ := by
    rw [dist_eq_norm, ← integral_fun_sub f.integrable.ofReal g.integrable.ofReal]
    refine (norm_integral_le_of_norm_le_const (C := ε / (C + 1))
      (ae_of_all _ fun x => ?_)).trans ?_
    · rw [← RCLike.ofReal_sub, RCLike.norm_ofReal, ← Real.dist_eq]
      exact hg x
    · rw [mul_assoc]
      gcongr
      exact mul_le_of_le_one_left measureReal_nonneg (opNorm_mul_le ℝ 𝕜)
  have hfψ (x : Ω) : dist (f x) (ψ.toCompactlySupportedContinuousMap x) ≤ ε / (C + 1) := by
    rw [TestFunction.toCompactlySupportedContinuousMap_apply, dist_comm]
    exact hψf x
  have hψ' (ρ : VectorMeasure Ω 𝕜) :
      ∫ᵛ x, (ψ.toCompactlySupportedContinuousMap x : 𝕜) ∂[mul ℝ 𝕜; ρ] =
        ∫ᵛ x, (ψ x : 𝕜) ∂[mul ℝ 𝕜; ρ] := by
    simp_rw [TestFunction.toCompactlySupportedContinuousMap_apply]
  have hμ := hclose μ ψ.toCompactlySupportedContinuousMap hfψ
  have hν := hclose ν ψ.toCompactlySupportedContinuousMap hfψ
  rw [hψ'] at hμ hν
  calc _ ≤ dist (∫ᵛ x, (f x : 𝕜) ∂[mul ℝ 𝕜; μ]) (∫ᵛ x, (ψ x : 𝕜) ∂[mul ℝ 𝕜; μ]) +
        dist (∫ᵛ x, (f x : 𝕜) ∂[mul ℝ 𝕜; ν]) (∫ᵛ x, (ψ x : 𝕜) ∂[mul ℝ 𝕜; ν]) := by
        rw [h ψ, dist_comm (∫ᵛ x, (f x : 𝕜) ∂[mul ℝ 𝕜; ν])]
        exact dist_triangle _ _ _
    _ ≤ ε / (C + 1) * C := by rw [mul_add]; exact add_le_add hμ hν
    _ ≤ 0 + ε := by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [measureReal_nonneg (μ := μ.variation) (s := univ),
          measureReal_nonneg (μ := ν.variation) (s := univ)]

end MeasureTheory.VectorMeasure
