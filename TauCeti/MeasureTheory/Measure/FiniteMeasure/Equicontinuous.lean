/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Operator.Dense.Basic
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Narrow convergence: dense test functions and uniformity over families

Narrow convergence of finite measures `μs n → μ` means that `∫ f d(μs n)` converges to `∫ f dμ` for
every bounded continuous function `f`. This file shows that fewer test functions suffice, and that
the convergence is uniform over suitable families of them.

It is enough to test against a set of `RCLike`-valued functions whose linear span is dense in the
supremum metric. No bound on the total masses has to be assumed, because a function in the span that
is close to `1` controls them. On a compact space the test functions can be taken in `C(α, 𝕜)`,
where the Stone–Weierstrass theorem provides sets with dense span. The characters of a circle are
an example, and they give the criterion by Fourier moments in
`TauCeti.MeasureTheory.Measure.FiniteMeasure.Fourier`.

For uniformity, when a family `g : ι → α →ᵇ 𝕜` of `RCLike`-valued bounded continuous functions has
totally bounded range in the supremum metric, a finite `ε`-net reduces the whole family to finitely
many test functions, so the integrals `∫ g i d(μs n)` converge to `∫ g i dμ` uniformly in `i`.

On a compact space `α`, Arzelà–Ascoli (`EquicontinuousOn.exists_finite_approx_of_isCompact`) makes
every equicontinuous, pointwise totally bounded family `g : ι → α → 𝕜` totally bounded in `α →ᵇ 𝕜`.
Narrow convergence therefore upgrades automatically to uniform convergence of integrals over such
families, for both `FiniteMeasure α` and `ProbabilityMeasure α`.

## Main statements

* `MeasureTheory.FiniteMeasure.lipschitzWith_integral`: integration against a finite measure `ν` is
  `ν.mass`-Lipschitz on `α →ᵇ E`.
* `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto_of_dense_span`: finite measures
  `μs i` converge narrowly to `μ` if and only if `∫ g d(μs i)` converges to `∫ g dμ` for every `g`
  in a set with dense span in `α →ᵇ 𝕜`.
* `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_continuousMap_tendsto_of_dense_span`: the
  same criterion on a compact space, for a set with dense span in `C(α, 𝕜)`.
* `MeasureTheory.FiniteMeasure.tendstoUniformly_integral_of_totallyBounded`: narrow convergence of
  finite measures implies uniform convergence of integrals over any family in `α →ᵇ 𝕜` with totally
  bounded range.
* `MeasureTheory.FiniteMeasure.tendstoUniformly_integral_of_equicontinuous`: on a compact space,
  narrow convergence of finite measures implies uniform convergence of integrals over any
  equicontinuous, pointwise totally bounded family `g : ι → α → 𝕜`.
* `MeasureTheory.ProbabilityMeasure.tendstoUniformly_integral_of_totallyBounded` and
  `MeasureTheory.ProbabilityMeasure.tendstoUniformly_integral_of_equicontinuous`: the
  probability-measure specializations.

## References

* R. Ranga Rao, *Relations between weak and uniform convergence of measures with applications*,
  Ann. Math. Statist. 33 (1962), 659–680, Theorem 3.1.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace MeasureTheory

variable {α 𝕜 ι γ : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [RCLike 𝕜]

/-- Integration against a finite measure is Lipschitz on `α →ᵇ E`, with Lipschitz constant the
total mass `ν.mass`. -/
theorem FiniteMeasure.lipschitzWith_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopologyEither α E] (ν : FiniteMeasure α) :
    LipschitzWith ν.mass fun f : α →ᵇ E ↦ ∫ x, f x ∂(ν : Measure α) := by
  refine LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_
  have hint (f : α →ᵇ E) : Integrable f (ν : Measure α) :=
    .of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ f.norm_coe_le_norm)
  rw [dist_eq_norm, ← integral_sub (hint f₁) (hint f₂)]
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ (f₁ - f₂).norm_coe_le_norm)).trans_eq ?_
  rw [measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, mul_comm, dist_eq_norm]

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
  have hmass (ν : FiniteMeasure α) : (ν.mass : ℝ) ≤ 2 * ‖∫ x, g₀ x ∂(ν : Measure α)‖ := by
    have hdist := (ν.lipschitzWith_integral.dist_le_mul 1 g₀).trans
      (mul_le_mul_of_nonneg_left h1g₀.le ν.mass.coe_nonneg)
    have hone : ‖∫ x, (1 : α →ᵇ 𝕜) x ∂(ν : Measure α)‖ = ν.mass := by
      simp [norm_smul, FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass]
    rw [dist_eq_norm] at hdist
    linarith [norm_sub_norm_le (∫ x, (1 : α →ᵇ 𝕜) x ∂(ν : Measure α))
      (∫ x, g₀ x ∂(ν : Measure α))]
  let I (ν : FiniteMeasure α) : (α →ᵇ 𝕜) →L[ℝ] 𝕜 :=
    BoundedContinuousFunction.integralSMulCLM (integrable_const (1 : ℝ) (μ := (ν : Measure α)))
  have hI (ν : FiniteMeasure α) : ‖I ν‖ ≤ ν.mass :=
    (BoundedContinuousFunction.norm_integralSMulCLM_le _).trans_eq <| by
      simp [FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.mass]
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
    have hmap := Submodule.map_span (e.toLinearEquiv : C(α, 𝕜) →ₗ[𝕜] α →ᵇ 𝕜) S
    exact (e.surjective.denseRange.dense_image e.continuous hS).mono (congrArg _ hmap).subset
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto_of_dense_span hdense, forall_mem_image]
  simp only [e, ContinuousMap.linearIsometryBoundedOfCompact_apply_apply]

/-- **Uniform narrow convergence over a totally bounded family.** If finite measures `μs n`
converge narrowly to `μ`, then for every family `g : ι → α →ᵇ 𝕜` with totally bounded range in
`α →ᵇ 𝕜`, the integrals `∫ g i d(μs n)` converge to `∫ g i dμ` uniformly in `i`. -/
theorem FiniteMeasure.tendstoUniformly_integral_of_totallyBounded {l : Filter γ}
    {μs : γ → FiniteMeasure α} {μ : FiniteMeasure α} (hμ : Tendsto μs l (𝓝 μ)) {g : ι → α →ᵇ 𝕜}
    (hg : TotallyBounded (range g)) :
    TendstoUniformly (fun n i ↦ ∫ x, g i x ∂(μs n : Measure α))
      (fun i ↦ ∫ x, g i x ∂(μ : Measure α)) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set M : ℝ := (μ.mass : ℝ) + 1
  have hM : 0 < M := by positivity
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1 hg (ε / (3 * M)) (by positivity)
  have hmass : Tendsto (fun n ↦ ((μs n).mass : ℝ)) l (𝓝 (μ.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp ((FiniteMeasure.continuous_mass.tendsto μ).comp hμ)
  have hnet : ∀ᶠ n in l, ∀ f ∈ t,
      dist (∫ x, f x ∂(μ : Measure α)) (∫ x, f x ∂(μs n : Measure α)) < ε / 3 :=
    htf.eventually_all.2 fun f _ ↦
      (Metric.tendsto_nhds.1 ((FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).1 hμ f)
        (ε / 3) (by positivity)).mono fun _ hn ↦ by rwa [dist_comm]
  filter_upwards [hnet, hmass.eventually (eventually_lt_nhds (lt_add_one (μ.mass : ℝ)))]
    with n hn hmn i
  obtain ⟨f, hft, hgf⟩ := mem_iUnion₂.1 (hcov (mem_range_self i))
  rw [Metric.mem_ball] at hgf
  have hlip (ν : FiniteMeasure α) (hν : (ν.mass : ℝ) < M) :
      dist (∫ x, g i x ∂(ν : Measure α)) (∫ x, f x ∂(ν : Measure α)) < ε / 3 :=
    (ν.lipschitzWith_integral.dist_le_mul (g i) f).trans_lt <|
      (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hν hgf.le ν.mass.coe_nonneg
        (by positivity)).trans_eq (by field_simp)
  calc dist (∫ x, g i x ∂(μ : Measure α)) (∫ x, g i x ∂(μs n : Measure α))
      ≤ dist (∫ x, g i x ∂(μ : Measure α)) (∫ x, f x ∂(μ : Measure α)) +
          dist (∫ x, f x ∂(μ : Measure α)) (∫ x, f x ∂(μs n : Measure α)) +
          dist (∫ x, f x ∂(μs n : Measure α)) (∫ x, g i x ∂(μs n : Measure α)) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add (hlip μ (lt_add_one _)) (hn f hft))
        (by rw [dist_comm]; exact hlip (μs n) hmn)
    _ = ε := by ring

/-- **Ranga Rao's uniform narrow convergence theorem on a compact space.** If finite measures
`μs n` on a compact space converge narrowly to `μ`, then for every equicontinuous and pointwise
totally bounded family `g : ι → α → 𝕜`, the integrals `∫ g i d(μs n)` converge to `∫ g i dμ`
uniformly in `i`. -/
theorem FiniteMeasure.tendstoUniformly_integral_of_equicontinuous [CompactSpace α] {l : Filter γ}
    {μs : γ → FiniteMeasure α} {μ : FiniteMeasure α} (hμ : Tendsto μs l (𝓝 μ)) {g : ι → α → 𝕜}
    (hequi : Equicontinuous g) (hg : ∀ x, TotallyBounded (range fun i ↦ g i x)) :
    TendstoUniformly (fun n i ↦ ∫ x, g i x ∂(μs n : Measure α))
      (fun i ↦ ∫ x, g i x ∂(μ : Measure α)) l := by
  have h := FiniteMeasure.tendstoUniformly_integral_of_totallyBounded hμ
    (ArzelaAscoli.totallyBounded_range_mkOfCompact_of_equicontinuous hequi hg)
  simpa only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using h

/-- **Uniform weak convergence over a totally bounded family.** If probability measures `μs n`
converge weakly to `μ`, then for every family `g : ι → α →ᵇ 𝕜` with totally bounded range in
`α →ᵇ 𝕜`, the integrals `∫ g i d(μs n)` converge to `∫ g i dμ` uniformly in `i`. -/
theorem ProbabilityMeasure.tendstoUniformly_integral_of_totallyBounded {l : Filter γ}
    {μs : γ → ProbabilityMeasure α} {μ : ProbabilityMeasure α} (hμ : Tendsto μs l (𝓝 μ))
    {g : ι → α →ᵇ 𝕜} (hg : TotallyBounded (range g)) :
    TendstoUniformly (fun n i ↦ ∫ x, g i x ∂(μs n : Measure α))
      (fun i ↦ ∫ x, g i x ∂(μ : Measure α)) l := by
  have h := FiniteMeasure.tendstoUniformly_integral_of_totallyBounded
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 hμ) hg
  simpa only [Function.comp_apply,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using h

/-- **Ranga Rao's uniform weak convergence theorem on a compact space.** If probability measures
`μs n` on a compact space converge weakly to `μ`, then for every equicontinuous and pointwise
totally bounded family `g : ι → α → 𝕜`, the integrals `∫ g i d(μs n)` converge to `∫ g i dμ`
uniformly in `i`. -/
theorem ProbabilityMeasure.tendstoUniformly_integral_of_equicontinuous [CompactSpace α]
    {l : Filter γ} {μs : γ → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    (hμ : Tendsto μs l (𝓝 μ)) {g : ι → α → 𝕜} (hequi : Equicontinuous g)
    (hg : ∀ x, TotallyBounded (range fun i ↦ g i x)) :
    TendstoUniformly (fun n i ↦ ∫ x, g i x ∂(μs n : Measure α))
      (fun i ↦ ∫ x, g i x ∂(μ : Measure α)) l := by
  have h := FiniteMeasure.tendstoUniformly_integral_of_equicontinuous
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 hμ) hequi hg
  simpa only [Function.comp_apply,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using h

end MeasureTheory
