/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.Topology.Algebra.Module.Span

/-!
# Narrow convergence from test functions with dense span

Narrow convergence of finite measures `μs i → μ` means that `∫ f d(μs i)` converges to `∫ f dμ` for
every bounded continuous function `f`. This file shows that it is enough to test against a set of
`RCLike`-valued functions whose linear span is dense in the supremum metric. No bound on the total
masses has to be assumed, because a function in the span that is close to `1` controls them.

On a compact space the test functions can be taken in `C(α, 𝕜)`, where the Stone–Weierstrass theorem
provides sets with dense span. The characters of a circle are an example, and they give the
criterion by Fourier moments in `TauCeti.MeasureTheory.Measure.FiniteMeasure.Fourier`.

## Main statements

* `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto_of_dense_span`: finite measures
  `μs i` converge narrowly to `μ` if and only if `∫ g d(μs i)` converges to `∫ g dμ` for every `g`
  in a set with dense span in `α →ᵇ 𝕜`.
* `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_continuousMap_tendsto_of_dense_span`: the
  same criterion on a compact space, for a set with dense span in `C(α, 𝕜)`.
-/

public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace MeasureTheory

variable {α 𝕜 γ : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [RCLike 𝕜]

/-- **Narrow convergence from test functions with dense span.** Let `S` be a set of bounded
continuous functions whose `𝕜`-linear span is dense in `α →ᵇ 𝕜`. Finite measures `μs i` converge
narrowly to `μ` if and only if `∫ g d(μs i)` converges to `∫ g dμ` for every `g ∈ S`. The total
masses of the `μs i` need not be assumed bounded. -/
theorem FiniteMeasure.tendsto_iff_forall_integral_tendsto_of_dense_span {l : Filter γ}
    {μs : γ → FiniteMeasure α} {μ : FiniteMeasure α} {S : Set (α →ᵇ 𝕜)}
    (hS : Dense (Submodule.span 𝕜 S : Set (α →ᵇ 𝕜))) :
    Tendsto μs l (𝓝 μ) ↔
      ∀ g ∈ S, Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure α)) l
        (𝓝 (∫ x, g x ∂(μ : Measure α))) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜]
  refine ⟨fun h g _ ↦ h g, fun h f ↦ ?_⟩
  have hspan : ∀ g ∈ Submodule.span 𝕜 S, Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure α)) l
      (𝓝 (∫ x, g x ∂(μ : Measure α))) := fun g hg ↦ by
    induction hg using Submodule.span_induction with
    | mem g hg => exact h g hg
    | zero => simpa using tendsto_const_nhds
    | add f₁ f₂ _ _ hf₁ hf₂ =>
      simpa only [add_apply, integral_add (f₁.integrable _) (f₂.integrable _)] using hf₁.add hf₂
    | smul c g _ hg => simpa only [smul_apply, integral_smul] using hg.const_smul c
  -- A function `g₀` in the span within `1 / 2` of `1` bounds the total masses.
  obtain ⟨g₀, hg₀, h1g₀⟩ := hS.exists_dist_lt 1 one_half_pos
  let I (ν : FiniteMeasure α) : (α →ᵇ 𝕜) →L[ℝ] 𝕜 :=
    BoundedContinuousFunction.integralSMulCLM (integrable_const (1 : ℝ) (μ := (ν : Measure α)))
  have hI (ν : FiniteMeasure α) : ‖I ν‖ ≤ ν.mass :=
    (BoundedContinuousFunction.norm_integralSMulCLM_le _).trans_eq <| by
      simp [FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass]
  have hmass (ν : FiniteMeasure α) : (ν.mass : ℝ) ≤ 2 * ‖∫ x, g₀ x ∂(ν : Measure α)‖ := by
    have hone : ‖I ν 1‖ = ν.mass := by
      simp [I, norm_smul, FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass]
    have hg₀ : I ν g₀ = ∫ x, g₀ x ∂(ν : Measure α) := by simp [I]
    have hsub : ‖I ν 1 - I ν g₀‖ ≤ ν.mass * (1 / 2) := by
      rw [← map_sub]
      exact (I ν).le_of_opNorm_le_of_le (hI ν) ((dist_eq_norm _ _).symm.trans_le h1g₀.le)
    rw [← hg₀]
    linarith [norm_sub_norm_le (I ν 1) (I ν g₀)]
  have hbound : ∀ᶠ i in l, ‖I (μs i)‖ ≤ 2 * (‖∫ x, g₀ x ∂(μ : Measure α)‖ + 1) :=
    ((hspan g₀ hg₀).norm.eventually (eventually_lt_nhds (lt_add_one _))).mono fun i hi ↦
      (hI _).trans <| (hmass _).trans <| by gcongr
  simpa [I] using ContinuousLinearMap.tendsto_apply_of_dense hS (g := I μ) hbound
    (by simpa [I] using hspan) f

/-- **Narrow convergence on a compact space from continuous test functions with dense span.** Let
`S` be a set of continuous functions on a compact space `α` whose `𝕜`-linear span is dense in
`C(α, 𝕜)`. Finite measures `μs i` converge narrowly to `μ` if and only if `∫ g d(μs i)` converges to
`∫ g dμ` for every `g ∈ S`. -/
theorem FiniteMeasure.tendsto_iff_forall_integral_continuousMap_tendsto_of_dense_span
    [CompactSpace α] {l : Filter γ} {μs : γ → FiniteMeasure α} {μ : FiniteMeasure α}
    {S : Set C(α, 𝕜)} (hS : Dense (Submodule.span 𝕜 S : Set C(α, 𝕜))) :
    Tendsto μs l (𝓝 μ) ↔
      ∀ g ∈ S, Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure α)) l
        (𝓝 (∫ x, g x ∂(μ : Measure α))) := by
  let e := ContinuousMap.linearIsometryBoundedOfCompact α 𝕜 𝕜
  have hdense : Dense (Submodule.span 𝕜 (e '' S) : Set (α →ᵇ 𝕜)) := by
    simpa only [range_comp, Subtype.range_coe, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv] using
      e.surjective.denseRange.dense_span_range_comp (f := e.toLinearEquiv.toLinearMap)
        e.continuous (v := ((↑) : S → C(α, 𝕜))) (by simpa only [Subtype.range_coe] using hS)
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto_of_dense_span hdense, forall_mem_image]
  simp only [e, ContinuousMap.linearIsometryBoundedOfCompact_apply_apply]

end MeasureTheory
