/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional
import TauCeti.MeasureTheory.Integral.Lebesgue.ExpNeg
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Poisson cluster processes

A Poisson cluster process superposes random clusters attached to the points of a Poisson process
of centres. Here the centres live in a measurable space `T` with intensity `Λ`, and a centre `c`
carries a cluster `ξ`, a point measure on `S`, drawn from `K c` for a kernel
`K : Kernel T (PointMeasure S)`. Formally, `N` is a Poisson cluster process if
`N = ∑_{(c, ξ) ∈ M} ξ` for a Poisson random measure `M` on pairs (centre, cluster) with intensity
`Λ ⊗ₘ K`; the superposition is the bind of `M ω` with the map `(c, ξ) ↦ ξ`.

For s-finite `Λ` and `K` and a measurable test `f ≥ 0`, the Laplace functional is
`𝔼 exp(-∫ f dN) = exp(-∫∫ (1 - exp(-∫ f dξ)) K(c, dξ) Λ(dc))`, and for a Markov kernel `K` this is
`exp(-∫ (1 - L_K(c, f)) Λ(dc))` with the cluster Laplace functional
`L_K(c, f) = ∫ exp(-∫ f dξ) K(c, dξ)`. Both follow from the Laplace functional of `M` applied to
the test `(c, ξ) ↦ ∫ f dξ`.

## Main definitions

* `TauCeti.Probability.IsPoissonClusterProcess P N Λ K`: `N` is a Poisson cluster process with
  centre intensity `Λ` and cluster kernel `K`.

## Main results

* `TauCeti.Probability.IsPoissonClusterProcess.measurable`: a Poisson cluster process is a
  measurable family of point measures.
* `TauCeti.Probability.IsPoissonClusterProcess.laplaceFunctional_eq_expNeg`: the Laplace
  functional for an s-finite cluster kernel.
* `TauCeti.Probability.laplaceFunctional_of_isPoissonClusterProcess`: the Laplace functional
  `exp(-∫ (1 - L_K(c, f)) Λ(dc))` for a Markov cluster kernel.

## References

* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes, Volume I*,
  2nd ed., Springer, 2003, Definition 6.3.I, p. 176, and Proposition 6.3.III(ii), (6.3.9),
  p. 179.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its
  Applications*, 3rd ed., Wiley, 2013, (5.13), p. 164, and (5.15)–(5.16), p. 164.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω S T : Type*} [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace T] {P : Measure Ω} {N : Ω → PointMeasure S} {Λ : Measure T}
  {K : Kernel T (PointMeasure S)}

/-- `N` is a **Poisson cluster process** with centre intensity `Λ` and cluster kernel `K`: some
Poisson random measure `M` on pairs (centre, cluster) with intensity `Λ ⊗ₘ K` superposes its
clusters to `N`, that is, `N = ∑_{(c, ξ) ∈ M} ξ`, the bind of `M ω` with `(c, ξ) ↦ ξ`. -/
def IsPoissonClusterProcess (P : Measure Ω) (N : Ω → PointMeasure S) (Λ : Measure T)
    (K : Kernel T (PointMeasure S)) : Prop :=
  ∃ M : Ω → Measure (T × PointMeasure S), IsPoissonRandomMeasure P M (Λ ⊗ₘ K) ∧
    ∀ ω, (N ω : Measure S) = (M ω).bind fun p ↦ (p.2 : Measure S)

/-- Unfolding `IsPoissonClusterProcess`. -/
theorem isPoissonClusterProcess_iff :
    IsPoissonClusterProcess P N Λ K ↔
      ∃ M : Ω → Measure (T × PointMeasure S), IsPoissonRandomMeasure P M (Λ ⊗ₘ K) ∧
        ∀ ω, (N ω : Measure S) = (M ω).bind fun p ↦ (p.2 : Measure S) := Iff.rfl

namespace IsPoissonClusterProcess

/-- A Poisson cluster process is a measurable family of point measures. -/
theorem measurable (h : IsPoissonClusterProcess P N Λ K) : Measurable N := by
  obtain ⟨M, hM, hN⟩ := h
  rw [PointMeasure.measurable_iff, funext hN]
  exact (Measure.measurable_bind' (PointMeasure.measurable_toMeasure.comp measurable_snd)).comp
    hM.measurable

/-- **Laplace functional of a Poisson cluster process.** For an s-finite centre intensity `Λ`,
an s-finite cluster kernel `K` and a measurable test `f ≥ 0`,
`𝔼 exp(-∫ f dN) = exp(-∫∫ (1 - exp(-∫ f dξ)) K(c, dξ) Λ(dc))`. -/
theorem laplaceFunctional_eq_expNeg [SFinite Λ] [IsSFiniteKernel K]
    (h : IsPoissonClusterProcess P N Λ K) {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measure.laplaceFunctional P (fun ω ↦ (N ω : Measure S)) f =
      (ENNReal.expNeg (∫⁻ c, ∫⁻ ξ, (1 - (ENNReal.expNeg (∫⁻ x, f x ∂(ξ : Measure S)) : ℝ≥0∞))
        ∂K c ∂Λ) : ℝ≥0∞) := by
  obtain ⟨M, hM, hN⟩ := h
  have hcl : Measurable fun p : T × PointMeasure S ↦ (p.2 : Measure S) :=
    PointMeasure.measurable_toMeasure.comp measurable_snd
  -- `∫ f dN` is the integral against `M` of the test `(c, ξ) ↦ ∫ f dξ`.
  have hg : Measurable fun p : T × PointMeasure S ↦ ∫⁻ x, f x ∂(p.2 : Measure S) :=
    (Measure.measurable_lintegral hf).comp hcl
  simp only [hN, Measure.laplaceFunctional_def, Measure.lintegral_bind hcl.aemeasurable
    hf.aemeasurable]
  rw [← Measure.laplaceFunctional_def, hM.laplaceFunctional_eq_expNeg hg,
    Measure.lintegral_compProd (by fun_prop)]

end IsPoissonClusterProcess

/-- **Laplace functional of a Poisson cluster process with a Markov cluster kernel.** For an
s-finite centre intensity `Λ`, a Markov kernel `K` and a measurable test `f ≥ 0`,
`𝔼 exp(-∫ f dN) = exp(-∫ (1 - L_K(c, f)) Λ(dc))`, where
`L_K(c, f) = ∫ exp(-∫ f dξ) K(c, dξ)` is the Laplace functional of the cluster at `c`. -/
theorem laplaceFunctional_of_isPoissonClusterProcess [SFinite Λ] [IsMarkovKernel K]
    (h : IsPoissonClusterProcess P N Λ K) {f : S → ℝ≥0∞} (hf : Measurable f) :
    Measure.laplaceFunctional P (fun ω ↦ (N ω : Measure S)) f =
      (ENNReal.expNeg (∫⁻ c, (1 - ∫⁻ ξ, (ENNReal.expNeg (∫⁻ x, f x ∂(ξ : Measure S)) : ℝ≥0∞)
        ∂K c) ∂Λ) : ℝ≥0∞) := by
  have he : Measurable fun ξ : PointMeasure S ↦
      (ENNReal.expNeg (∫⁻ x, f x ∂(ξ : Measure S)) : ℝ≥0∞) :=
    Measure.measurable_expNeg_lintegral PointMeasure.measurable_toMeasure hf
  rw [h.laplaceFunctional_eq_expNeg hf]
  congr 2
  refine lintegral_congr fun c ↦ ?_
  -- Since `K c` is a probability measure, `∫ (1 - e) dK(c) = 1 - ∫ e dK(c)` for `0 ≤ e ≤ 1`.
  rw [lintegral_sub he ((lintegral_coe_expNeg_le_one _).trans_lt ENNReal.one_lt_top).ne
      (ae_of_all _ fun _ ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)),
    lintegral_const, measure_univ, one_mul]

end TauCeti.Probability
