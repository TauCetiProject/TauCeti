/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Uniform narrow convergence over totally bounded and equicontinuous families

Narrow convergence of finite measures `μs n → μ` tests against one bounded continuous function at a
time. When a family `g : ι → α →ᵇ 𝕜` of `RCLike`-valued bounded continuous functions has totally
bounded range in the supremum metric, a finite `ε`-net reduces the whole family to finitely many
test functions, so the integrals `∫ g i d(μs n)` converge to `∫ g i dμ` uniformly in `i`.

On a compact space `α`, Arzelà–Ascoli (`EquicontinuousOn.exists_finite_approx_of_isCompact`) makes
every equicontinuous, pointwise totally bounded family `g : ι → α → 𝕜` totally bounded in `α →ᵇ 𝕜`.
Narrow convergence therefore upgrades automatically to uniform convergence of integrals over such
families, for both `FiniteMeasure α` and `ProbabilityMeasure α`.

## Main statements

* `MeasureTheory.FiniteMeasure.lipschitzWith_integral`: integration against a finite measure `ν` is
  `ν.mass`-Lipschitz on `α →ᵇ E`.
* `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto_of_dense`: narrow convergence of
  finite measures is characterized by convergence of integrals on any dense subset of `α →ᵇ 𝕜`.
* `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_continuousMap_tendsto_of_dense`: on a
  compact space, narrow convergence of finite measures is characterized by convergence of integrals
  on any dense subset of `C(α, 𝕜)`.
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

/-- If `ν` has total mass strictly below `M` and `f₁, f₂` are within `ε / M` in sup norm, then
their integrals against `ν` differ by strictly less than `ε`. Private: shared ε-budget step for
the narrow-convergence proofs in this file. -/
private theorem FiniteMeasure.dist_integral_lt_of_mass_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopologyEither α E] (ν : FiniteMeasure α) {f₁ f₂ : α →ᵇ E}
    {M ε : ℝ} (hν : (ν.mass : ℝ) < M) (hfg : dist f₁ f₂ ≤ ε / M) (hε : 0 < ε) :
    dist (∫ x, f₁ x ∂(ν : Measure α)) (∫ x, f₂ x ∂(ν : Measure α)) < ε :=
  have hM : 0 < M := ν.mass.coe_nonneg.trans_lt hν
  (ν.lipschitzWith_integral.dist_le_mul f₁ f₂).trans_lt <|
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hν hfg ν.mass.coe_nonneg
      (div_pos hε hM)).trans_eq (mul_div_cancel₀ ε hM.ne')

/-- **Narrow convergence from a dense set of test functions.** Finite measures `μs i` converge
narrowly to `μ` if and only if the integrals of every function in a dense subset `S` of `α →ᵇ 𝕜`
converge. No separate mass-boundedness hypothesis is needed. -/
theorem FiniteMeasure.tendsto_iff_forall_integral_tendsto_of_dense {l : Filter γ}
    {μs : γ → FiniteMeasure α} {μ : FiniteMeasure α} {S : Set (α →ᵇ 𝕜)} (hS : Dense S) :
    Tendsto μs l (𝓝 μ) ↔
      ∀ g ∈ S, Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure α)) l
        (𝓝 (∫ x, g x ∂(μ : Measure α))) := by
  refine ⟨fun hμ g _ ↦ (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).1 hμ g,
    fun h ↦ (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).2 fun f ↦
      Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  -- Approximating `1` within `1 / 2` by `g₀ ∈ S` gives `1 / 2 ≤ re ∘ g₀`, bounding total masses.
  obtain ⟨g₀, hg₀, h1g₀⟩ := Metric.mem_closure_iff.1 (hS 1) (1 / 2) (by norm_num)
  have hmass_le (ν : FiniteMeasure α) :
      (ν.mass : ℝ) ≤ 2 * RCLike.re (∫ x, g₀ x ∂(ν : Measure α)) := by
    have hre : ∀ x, (1 / 2 : ℝ) ≤ RCLike.re (g₀ x) := fun x ↦ by
      have hle : |1 - RCLike.re (g₀ x)| ≤ 1 / 2 := by
        have hdist : ‖(1 : α →ᵇ 𝕜) x - g₀ x‖ ≤ 1 / 2 := by
          rw [← dist_eq_norm]
          exact (BoundedContinuousFunction.dist_coe_le_dist x).trans h1g₀.le
        simpa [map_sub] using (RCLike.abs_re_le_norm ((1 : α →ᵇ 𝕜) x - g₀ x)).trans hdist
      linarith [(abs_le.1 hle).2]
    have hint : (1 / 2 : ℝ) * (ν.mass : ℝ) ≤ RCLike.re (∫ x, g₀ x ∂(ν : Measure α)) := by
      have hmono := integral_mono (integrable_const (1 / 2 : ℝ))
        ((RCLike.reCLM (K := 𝕜)).integrable_comp (g₀.integrable (ν : Measure α))) hre
      rw [integral_const, smul_eq_mul, mul_comm, FiniteMeasure.measureReal_eq_coe_coeFn,
        ← FiniteMeasure.mass,
        ContinuousLinearMap.integral_comp_comm _ (g₀.integrable (ν : Measure α))] at hmono
      simpa using hmono
    linarith
  set M : ℝ := max (μ.mass : ℝ) (2 * (RCLike.re (∫ x, g₀ x ∂(μ : Measure α)) + 1)) + 1
  have hMμ : (μ.mass : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hMev : ∀ᶠ i in l, ((μs i).mass : ℝ) < M := by
    have hre := (RCLike.continuous_re.tendsto _).comp (h g₀ hg₀)
    refine (hre.eventually (eventually_lt_nhds (lt_add_one _))).mono fun i hi ↦ ?_
    have hle : ((μs i).mass : ℝ) < 2 * (RCLike.re (∫ x, g₀ x ∂(μ : Measure α)) + 1) := by
      have := hmass_le (μs i)
      dsimp only [Function.comp_apply] at hi
      linarith
    exact hle.trans_le ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 (hS f) ((ε / 3) / M) (by positivity)
  filter_upwards [hMev, Metric.tendsto_nhds.1 (h g hg) (ε / 3) (by positivity)] with i hmi hgi
  refine (dist_triangle4 _ (∫ x, g x ∂(μs i : Measure α))
    (∫ x, g x ∂(μ : Measure α)) _).trans_lt ?_
  have hμg := μ.dist_integral_lt_of_mass_lt hMμ hfg.le (by positivity)
  rw [dist_comm] at hμg
  linarith [(μs i).dist_integral_lt_of_mass_lt hmi hfg.le (by positivity)]

/-- **Narrow convergence on a compact space from a dense set of continuous test functions.**
On a compact space, finite measures `μs i` converge narrowly to `μ` if and only if the integrals
of every function in a dense subset `S` of `C(α, 𝕜)` converge. -/
theorem FiniteMeasure.tendsto_iff_forall_integral_continuousMap_tendsto_of_dense [CompactSpace α]
    {l : Filter γ} {μs : γ → FiniteMeasure α} {μ : FiniteMeasure α} {S : Set C(α, 𝕜)}
    (hS : Dense S) :
    Tendsto μs l (𝓝 μ) ↔
      ∀ g ∈ S, Tendsto (fun i ↦ ∫ x, g x ∂(μs i : Measure α)) l
        (𝓝 (∫ x, g x ∂(μ : Measure α))) := by
  have hdense : Dense (ContinuousMap.isometryEquivBoundedOfCompact α 𝕜 '' S) :=
    (ContinuousMap.isometryEquivBoundedOfCompact α 𝕜).surjective.denseRange.dense_image
      (ContinuousMap.isometryEquivBoundedOfCompact α 𝕜).continuous hS
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto_of_dense hdense]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ContinuousMap.isometryEquivBoundedOfCompact_apply, BoundedContinuousFunction.mkOfCompact_apply]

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
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1 hg ((ε / 3) / M) (by positivity)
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
  calc dist (∫ x, g i x ∂(μ : Measure α)) (∫ x, g i x ∂(μs n : Measure α))
      ≤ dist (∫ x, g i x ∂(μ : Measure α)) (∫ x, f x ∂(μ : Measure α)) +
          dist (∫ x, f x ∂(μ : Measure α)) (∫ x, f x ∂(μs n : Measure α)) +
          dist (∫ x, f x ∂(μs n : Measure α)) (∫ x, g i x ∂(μs n : Measure α)) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add
        (add_lt_add (μ.dist_integral_lt_of_mass_lt (lt_add_one _) hgf.le (by positivity))
          (hn f hft))
        (by rw [dist_comm]; exact (μs n).dist_integral_lt_of_mass_lt hmn hgf.le (by positivity))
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
