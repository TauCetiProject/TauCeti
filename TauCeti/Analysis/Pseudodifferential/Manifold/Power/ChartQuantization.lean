/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Remainder
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic

/-!
# Negative powers that are chart quantizations modulo remainders are classical

Let `M` be a compact manifold of positive dimension modelled on `ℝⁿ`, `μ` a finite measure on `M`
with a smooth positive density, and `P` an elliptic classical pseudodifferential operator of order
`m > 0` whose realization `A` in `L²(M, μ)` with domain `H^m(M)` is self-adjoint, strictly positive
and has compact resolvent. Seeley's construction describes a fractional negative power as

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`

with classical symbols `cᵢ` of order `-m σ` in charts `eᵢ`, the chart quantization on the Sobolev
scale `H⁰(M) → H^{m σ}(M)` read in `L²(M, μ)`, and `S : L²(M, μ) → H^{s m}(M)` for every `s ≥ 0`.
This file shows that such a description makes `A^{-σ}` a classical pseudodifferential operator of
order `-m σ` on smooth functions
(`exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub`
in the namespace `TauCeti.IsClassicalElliptic`).

On smooth functions the chart quantization on the Sobolev scale is the sum of the chart
quantizations `θᵢ Op(cᵢ) ψᵢ`
(`TauCeti.chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization`), which is a
classical pseudodifferential operator of order `-m σ`, so this is
`TauCeti.IsClassicalElliptic.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub`
for that operator.

## Main results

* `TauCeti.chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization`: on smooth
  functions, the chart quantization of classical symbols on the Sobolev scale is the sum of their
  chart quantizations.
* `exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub`
  in the namespace `TauCeti.IsClassicalElliptic`: a negative power that is a chart quantization of
  classical symbols of order `-m σ` modulo remainders gaining every order from `L²` is classical of
  order `-m σ` on smooth functions.

## References

* R. T. Seeley, *Complex powers of an elliptic operator*, in *Singular Integrals*, Proc. Sympos.
  Pure Math. **10**, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §§10–11.
-/

public section

noncomputable section

open MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold NNReal Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1}

/-- On smooth functions, the chart quantization `∑ᵢ θᵢ Op(cᵢ) ψᵢ` of classical symbols `cᵢ` on the
Sobolev scale is the sum of the chart quantizations of the `cᵢ`. -/
theorem chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {m : ℝ}
    {θ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} (c : ι → ClassicalSymbol n ℂ ℂ m)
    (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport) (r : ℝ)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevQuantization he φ θ ψ (fun i ↦ (c i).toSymbol) hc r (toChartSobolevSpace he φ r u) =
      toChartSobolevSpace he φ (r - m)
        ((∑ i, (e i).chartQuantization (he i) (θ i) (ψ i) (c i)) u) := by
  rw [chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ]
  simp only [patchedSymbolQuantization_apply, LinearMap.sum_apply,
    chartQuantization_eq_complexCutoffPullback]

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} {m : ℝ}

namespace IsClassicalElliptic

/-- **Negative powers that are chart quantizations modulo remainders are classical.** On a compact
manifold of positive dimension, let `P` be an elliptic classical pseudodifferential operator of
order `m > 0` whose realization `A` in `L²(M, μ)` with domain `H^m(M)` is self-adjoint, strictly
positive and has compact resolvent. Let `σ ≥ 0` and let `cᵢ` be classical symbols of order
`m' = -m σ` with compact spatial support in the charts `eᵢ`, such that for every `s ≥ 0` there is a
bounded operator `S : L²(M, μ) → H^{s m}(M)` with

`A^{-σ} = ∑ᵢ θᵢ Op(cᵢ) φᵢ - S`,

the chart quantization `H⁰(M) → H^{m σ}(M)` of the `cᵢ` read in `L²(M, μ)`. Then `A^{-σ}` is a
classical pseudodifferential operator of order `-m σ` on smooth functions: there is a classical `T`
of order `-m σ` with `A^{-σ} u = T u` for every smooth `u`. -/
theorem exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_chartSobolevQuantization_sub
    [NeZero n] (hm : 0 < m) (hPe : IsClassicalElliptic m P)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hm.le))
    (h : (chartSobolevRealization hμ he φ hφ P hm.le).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hm.le).domain,
      0 ≤ RCLike.re ⟪chartSobolevRealization hμ he φ hφ P hm.le u, (u : Lp ℂ 2 μ)⟫_ℂ)
    (hker : (chartSobolevRealization hμ he φ hφ P hm.le).ker = ⊥) {σ : ℝ≥0} {m' : ℝ}
    (hm' : m' = -(m * σ)) {θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    {c : ι → ClassicalSymbol n ℂ ℂ m'} (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport)
    (H : ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * m),
      (chartSobolevRealization hμ he φ hφ P hm.le).negPow hA h σ =
        chartSobolevToLp μ he φ hμ hφ
            (by rw [hm']; have := mul_nonneg hm.le σ.coe_nonneg; linarith) ∘L
          chartSobolevQuantization he φ θ φ (fun i ↦ (c i).toSymbol) hc 0 ∘L
            ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm :
              Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ 0) -
        chartSobolevToLp μ he φ hμ hφ (mul_nonneg s.coe_nonneg hm.le) ∘L S) :
    ∃ T : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
        C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      T ∈ classicalPseudodifferentialOperators (-(m * σ)) ∧
      ∀ u, (chartSobolevRealization hμ he φ hφ P hm.le).negPow hA h σ (ContMDiffMap.toL2 μ u) =
        ContMDiffMap.toL2 μ (T u) := by
  subst hm'
  -- The chart quantization `Q = ∑ᵢ θᵢ Op(cᵢ) φᵢ` is classical of order `-m σ`.
  set Q := ∑ i, (e i).chartQuantization (he i) (θ i) (φ i) (c i) with hQdef
  have hQ : Q ∈ classicalPseudodifferentialOperators (-(m * σ)) := Submodule.sum_mem _ fun i _ ↦
    (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) (θ i) (φ i) (c i)
  -- The remainder `A^{-σ} - Q` gains every order from `L²(M, μ)`.
  obtain ⟨T, hTmem, -, hT⟩ :=
    hPe.exists_mem_classicalPseudodifferentialOperators_negPow_of_eq_sub hm hA h hpos hker hQ
      fun s ↦ by
        obtain ⟨S, hS⟩ := H (s / m.toNNReal)
        have hs : (s : ℝ) ≤ ((s / m.toNNReal : ℝ≥0) : ℝ) * m := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hm.le, div_mul_cancel₀ _ hm.ne']
        refine ⟨chartSobolevInclusion he φ hs ∘L S, fun u ↦ ?_⟩
        have hEq := congrArg (fun F : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ F (ContMDiffMap.toL2 μ u)) hS
        simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContMDiffMap.toL2_apply, chartSobolevSpaceZeroEquivLp_symm_toLp,
          chartSobolevQuantization_toChartSobolevSpace_eq_sum_chartQuantization hφ,
          chartSobolevToLp_toChartSobolevSpace, ← hQdef] at hEq
        rw [ContinuousLinearMap.comp_apply, chartSobolevToLp_chartSobolevInclusion,
          ContMDiffMap.toL2_apply, ContMDiffMap.toL2_apply, hEq]
  exact ⟨T, hTmem, hT⟩

end IsClassicalElliptic

end TauCeti
