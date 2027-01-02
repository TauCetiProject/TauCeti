/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.CompactOpen
public import TauCeti.GroupTheory.PositiveDefinite.PositiveType
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Analysis.RCLike.Basic
import TauCeti.MeasureTheory.Integral.ClosureOnCompacts
import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Raikov's theorem

Let `G` be a locally compact group with a regular left Haar measure `μ`. On the set `P₁(G)` of
continuous functions of positive type with `φ 1 = 1`, Raikov's theorem identifies two topologies:
uniform convergence on compact sets, which is the compact-open topology of `C(G, 𝕜)`, and
convergence of all the integrals `∫ f φ dμ` against `f ∈ L¹(G, μ)`, which is the weak-* topology of
`L^∞(G, μ)` when `μ` is σ-finite. Neither second countability of `G` nor σ-finiteness of `μ` is
assumed. The statement fails on the larger set `P≤1(G)`: on the circle the characters converge to
`0` against every integrable function, while their values at `1` stay equal to `1`.

## Main results

* `Matrix.PosSemidef.norm_apply_sub_integral_apply_mul_sq_le`: for a measurable positive-definite
  function `φ` and a probability measure `ν`,
  `‖φ x - ∫ φ (x * y) dν(y)‖ ^ 2 ≤ 2 re (φ 1) (re (φ 1) - re (∫ φ dν))`.
* `TauCeti.tendstoUniformlyOn_integral_leftTranslation_mul`: if uniformly bounded continuous
  functions `φ i` converge to `ψ` against every `f ∈ L¹`, then for a fixed `f` the pairings of the
  left translates `L_x f` with `φ i` converge to those with `ψ`, uniformly for `x` in a compact set.
* `TauCeti.tendsto_iff_forall_tendsto_integral_mul`: **Raikov's theorem**.

## Implementation notes

Uniform convergence on compact sets implies convergence of the integrals for every uniformly bounded
family, by `TauCeti.tendsto_integral_mul_of_tendsto_of_norm_le`. For the converse, a normalized
function `χ` of positive type is compared with its smoothing `x ↦ ∫ χ (x * y) dν(y)`, where `ν` is
normalized Haar measure on a compact neighbourhood `V` of `1`. The integrated estimate bounds their
distance, uniformly on `G`, by `√(2 (1 - re ∫ χ dν))`, and the average `∫ χ dν` is close to `1` for
the limit and hence eventually for the members of a convergent family. The smoothings are the
pairings of `χ` with the left translates of the normalized indicator of `V`, so they converge
uniformly on compact sets by `TauCeti.tendstoUniformlyOn_integral_leftTranslation_mul`.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, New Mathematical Monographs
  11, Cambridge University Press (2008), Proposition C.4.2 and Theorem C.5.6.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexOrder ENNReal NNReal

namespace Matrix.PosSemidef

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] [MeasurableMul G] {φ : G → 𝕜}

/-- The integrated form of `Matrix.PosSemidef.norm_apply_sub_apply_sq_le`: averaging the left
translate `y ↦ φ (x * y)` of a measurable positive-definite function `φ` against a probability
measure `ν` moves the value `φ x` by at most `√(2 re (φ 1) (re (φ 1) - re (∫ φ dν)))`. -/
theorem norm_apply_sub_integral_apply_mul_sq_le
    (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef) (hm : Measurable φ)
    (ν : Measure G) [IsProbabilityMeasure ν] (x : G) :
    ‖φ x - ∫ y, φ (x * y) ∂ν‖ ^ 2 ≤
      2 * RCLike.re (φ 1) * (RCLike.re (φ 1) - RCLike.re (∫ y, φ y ∂ν)) := by
  set A := RCLike.re (φ 1)
  have hb (z : G) : ‖φ z‖ ≤ A := hφ.norm_apply_le_re_apply_one z
  have hint : Integrable φ ν := .of_bound hm.aestronglyMeasurable A (.of_forall hb)
  have hintx : Integrable (fun y ↦ φ (x * y)) ν :=
    .of_bound (hm.comp (measurable_const_mul x)).aestronglyMeasurable A (.of_forall fun y ↦ hb _)
  set t : G → ℝ := fun y ↦ ‖φ x - φ (x * y)‖
  have hti : Integrable t ν := ((integrable_const (φ x)).sub hintx).norm
  have ht2 : Integrable (fun y ↦ t y ^ 2) ν :=
    .of_bound (hti.aestronglyMeasurable.pow 2) ((2 * A) ^ 2) (.of_forall fun y ↦ by
      simp only [t, norm_pow, Real.norm_eq_abs, abs_norm]
      gcongr
      exact (norm_sub_le _ _).trans (by linarith [hb x, hb (x * y)]))
  have h₁ : φ x - ∫ y, φ (x * y) ∂ν = ∫ y, (φ x - φ (x * y)) ∂ν := by
    rw [integral_sub (integrable_const _) hintx, integral_const, probReal_univ, one_smul]
  -- Jensen's inequality for the square, then the pointwise estimate at `x` and `x * y`.
  have h₂ : (∫ y, t y ∂ν) ^ 2 ≤ ∫ y, t y ^ 2 ∂ν :=
    even_two.convexOn_pow.map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (.of_forall fun _ ↦ Set.mem_univ _) hti ht2
  have h₃ : ∫ y, t y ^ 2 ∂ν ≤ ∫ y, 2 * A * (A - RCLike.re (φ y)) ∂ν := by
    refine integral_mono ht2 (((integrable_const _).sub hint.re).const_mul _) fun y ↦ ?_
    simpa [t] using hφ.norm_apply_sub_apply_sq_le x (x * y)
  have h₄ : ∫ y, 2 * A * (A - RCLike.re (φ y)) ∂ν = 2 * A * (A - RCLike.re (∫ y, φ y ∂ν)) := by
    rw [integral_const_mul, integral_sub (integrable_const _) hint.re, integral_const,
      probReal_univ, one_smul, integral_re hint]
  calc ‖φ x - ∫ y, φ (x * y) ∂ν‖ ^ 2 ≤ (∫ y, t y ∂ν) ^ 2 := by
        rw [h₁]
        gcongr
        exact norm_integral_le_integral_norm _
    _ ≤ _ := h₂.trans (h₃.trans h₄.le)

end Matrix.PosSemidef

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [MeasurableSpace G] {μ : Measure G}

/-- Integration against a continuous function bounded by `C` is `C`-Lipschitz on `L¹`. -/
private theorem lipschitzWith_integral_mul [TopologicalSpace G] [OpensMeasurableSpace G]
    {C : ℝ≥0} (χ : C(G, 𝕜)) (hχ : ∀ z, ‖χ z‖ ≤ C) :
    LipschitzWith C fun f : Lp 𝕜 1 μ ↦ ∫ z, f z * χ z ∂μ := by
  refine LipschitzWith.of_dist_le_mul fun f f' ↦ ?_
  have hi (f : Lp 𝕜 1 μ) : Integrable (fun z ↦ f z * χ z) μ :=
    (L1.integrable_coeFn f).mul_bdd χ.continuous.aestronglyMeasurable (.of_forall hχ)
  rw [dist_eq_norm, ← integral_sub (hi f) (hi f'), L1.dist_eq_integral_dist, ← integral_const_mul]
  simp_rw [dist_eq_norm]
  refine norm_integral_le_of_norm_le
    (((L1.integrable_coeFn f).sub (L1.integrable_coeFn f')).norm.const_mul _)
    (.of_forall fun z ↦ ?_)
  rw [← sub_mul, mul_comm (C : ℝ)]
  exact (norm_mul_le _ _).trans (by gcongr; exact hχ z)

variable [Group G]

section LeftInvariant

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Pairing a function with the left translate by `x` of the normalized indicator of `V` averages
its left translate by `x` over `V`. -/
private theorem integral_leftTranslation_indicatorConstLp_mul {V : Set G} (hV : MeasurableSet V)
    (hμV : μ V ≠ ∞) (χ : G → 𝕜) (x : G) :
    ∫ z, Lp.leftTranslation μ 1 𝕜 x (indicatorConstLp 1 hV hμV ((μ.real V)⁻¹ : 𝕜)) z * χ z ∂μ =
      ∫ y, χ (x * y) ∂(ProbabilityTheory.cond μ V) := by
  calc _ = ∫ z, V.indicator (fun y ↦ ((μ.real V)⁻¹ : 𝕜) * χ (x * y)) (x⁻¹ * z) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_leftTranslation (𝕜 := 𝕜) x
            (indicatorConstLp 1 hV hμV ((μ.real V)⁻¹ : 𝕜)),
          (measurePreserving_mul_left μ x⁻¹).quasiMeasurePreserving.ae
            (indicatorConstLp_coeFn (p := 1) (hs := hV) (hμs := hμV) (c := ((μ.real V)⁻¹ : 𝕜)))]
          with z hz hz'
        rw [hz, hz']
        by_cases hzV : x⁻¹ * z ∈ V <;> simp [Set.indicator, hzV]
    _ = _ := by
        rw [integral_mul_left_eq_self
          (fun y ↦ V.indicator (fun y ↦ ((μ.real V)⁻¹ : 𝕜) * χ (x * y)) y),
          integral_indicator hV, integral_const_mul, ProbabilityTheory.cond, integral_smul_measure,
          ENNReal.toReal_inv, RCLike.real_smul_eq_coe_mul, measureReal_def, RCLike.ofReal_inv]

/-- Smoothing a normalized continuous function `χ` of positive type by pairing with the left
translates of the normalized indicator `f_V` of `V` moves it by at most
`√(2 (1 - re ∫ f_V χ))`, uniformly on `G`. -/
private theorem norm_sub_integral_leftTranslation_mul_sq_le [TopologicalSpace G]
    [OpensMeasurableSpace G] {V : Set G} (hV : MeasurableSet V) (hμV0 : μ V ≠ 0) (hμV : μ V ≠ ∞)
    {χ : G → 𝕜} (hχ : χ ∈ positiveTypeOne 𝕜 G) (x : G) :
    ‖χ x - ∫ z, Lp.leftTranslation μ 1 𝕜 x
        (indicatorConstLp 1 hV hμV ((μ.real V)⁻¹ : 𝕜)) z * χ z ∂μ‖ ^ 2 ≤
      2 * (1 - RCLike.re (∫ z, indicatorConstLp 1 hV hμV ((μ.real V)⁻¹ : 𝕜) z * χ z ∂μ)) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ V) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hμV0 hμV
  obtain ⟨hc, hp, h1⟩ := mem_positiveTypeOne.mp hχ
  have h := hp.norm_apply_sub_integral_apply_mul_sq_le hc.measurable
    (ProbabilityTheory.cond μ V) x
  have h₁ := integral_leftTranslation_indicatorConstLp_mul (μ := μ) hV hμV χ 1
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, one_mul] at h₁
  rwa [h1, RCLike.one_re, mul_one, ← integral_leftTranslation_indicatorConstLp_mul hV hμV χ x,
    ← h₁] at h

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

/-- If continuous functions `φ i`, eventually bounded by a common constant, converge to `ψ` against
every `f ∈ L¹(G, μ)`, then for a fixed `f` the pairings `x ↦ ∫ (L_x f) φ i` with the left
translates `L_x f` converge to `x ↦ ∫ (L_x f) ψ` uniformly on every compact set. -/
theorem tendstoUniformlyOn_integral_leftTranslation_mul [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {ι : Type*} {l : Filter ι} {φ : ι → C(G, 𝕜)} {ψ : C(G, 𝕜)}
    {C : ℝ≥0} (hφ : ∀ᶠ i in l, ∀ z, ‖φ i z‖ ≤ C)
    (h : ∀ f : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ z, f z * φ i z ∂μ) l (𝓝 (∫ z, f z * ψ z ∂μ)))
    (f : Lp 𝕜 1 μ) {K : Set G} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i x ↦ ∫ z, Lp.leftTranslation μ 1 𝕜 x f z * φ i z ∂μ)
      (fun x ↦ ∫ z, Lp.leftTranslation μ 1 𝕜 x f z * ψ z ∂μ) l K := by
  set T : G → Lp 𝕜 1 μ := fun x ↦ Lp.leftTranslation μ 1 𝕜 x f
  have hT : Continuous T := Lp.continuous_leftTranslation_apply ENNReal.one_ne_top f
  have heq : UniformEquicontinuousOn
      (fun j : {i | ∀ z, ‖φ i z‖ ≤ C} ↦ fun f : Lp 𝕜 1 μ ↦ ∫ z, f z * φ j z ∂μ) (T '' K) :=
    (LipschitzWith.uniformEquicontinuous _ C fun j ↦
      lipschitzWith_integral_mul _ j.property).uniformEquicontinuousOn _
  exact ((tendstoUniformlyOn_of_uniformEquicontinuousOn hφ heq (hK.image hT).totallyBounded
    fun f _ ↦ h f).comp T).mono (Set.subset_preimage_image T K)

end LeftInvariant

variable [TopologicalSpace G] [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [BorelSpace G]
  [μ.IsHaarMeasure]

/-- For a continuous `ψ` with `ψ 1 = 1`, the average of `ψ` over a small enough compact
neighbourhood `V` of `1`, which is its pairing with the normalized indicator of `V`, is `η`-close to
`1`. -/
private theorem exists_norm_integral_indicatorConstLp_mul_sub_one_le {ψ : G → 𝕜}
    (hψ : Continuous ψ) (hψ1 : ψ 1 = 1) {η : ℝ} (hη : 0 < η) :
    ∃ (V : Set G) (hV : MeasurableSet V) (hμV : μ V ≠ ∞), μ V ≠ 0 ∧
      ‖∫ z, indicatorConstLp 1 hV hμV ((μ.real V)⁻¹ : 𝕜) z * ψ z ∂μ - 1‖ ≤ η := by
  have hW : {y | ‖ψ y - 1‖ ≤ η} ∈ 𝓝 (1 : G) := by
    filter_upwards [(hψ1 ▸ hψ.tendsto 1) (Metric.closedBall_mem_nhds 1 hη)] with y hy
    simpa [dist_eq_norm] using hy
  obtain ⟨V, ⟨hV1, hVc, hVcl⟩, hVψ⟩ := (isCompact_isClosed_basis_nhds (1 : G)).mem_iff.mp hW
  have hV0 : μ V ≠ 0 := (μ.measure_pos_of_mem_nhds hV1).ne'
  refine ⟨V, hVcl.measurableSet, hVc.measure_lt_top.ne, hV0, ?_⟩
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ V) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hV0 hVc.measure_lt_top.ne
  have h₁ := integral_leftTranslation_indicatorConstLp_mul (μ := μ) hVcl.measurableSet
    hVc.measure_lt_top.ne ψ 1
  simp only [map_one, LinearIsometryEquiv.coe_one, id_eq, one_mul] at h₁
  rw [h₁]
  have hint : Integrable ψ (ProbabilityTheory.cond μ V) := by
    rw [ProbabilityTheory.cond]
    exact (hψ.continuousOn.integrableOn_compact' hVc hVcl.measurableSet).smul_measure
      (ENNReal.inv_ne_top.mpr hV0)
  calc ‖∫ y, ψ y ∂ProbabilityTheory.cond μ V - 1‖
      = ‖∫ y, (ψ y - 1) ∂ProbabilityTheory.cond μ V‖ := by
        rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ η * (ProbabilityTheory.cond μ V).real Set.univ :=
        norm_integral_le_of_norm_le_const
          ((ProbabilityTheory.ae_cond_mem hVcl.measurableSet).mono fun y hy ↦ hVψ hy)
    _ = η := by simp

variable [μ.Regular]

/-- The substantial half of Raikov's theorem: convergence in `P₁(G)` against every `L¹` function
implies uniform convergence on compact sets. -/
private theorem tendsto_of_forall_tendsto_integral_mul {ι : Type*} {l : Filter ι}
    {φ : ι → C(G, 𝕜)} {ψ : C(G, 𝕜)} (hφ : ∀ᶠ i in l, ⇑(φ i) ∈ positiveTypeOne 𝕜 G)
    (hψ : ⇑ψ ∈ positiveTypeOne 𝕜 G)
    (h : ∀ f : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ g, f g * φ i g ∂μ) l (𝓝 (∫ g, f g * ψ g ∂μ))) :
    Tendsto φ l (𝓝 ψ) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set η : ℝ := (ε / 3) ^ 2 / 4 with hη_def
  have hη : 0 < η := by positivity
  -- Smooth with the normalized indicator `F₀` of a neighbourhood `V` of `1` over which the
  -- average of `ψ` is `η`-close to `1`.
  obtain ⟨V, hVm, hVtop, hV0, hψF⟩ :=
    exists_norm_integral_indicatorConstLp_mul_sub_one_le (μ := μ) ψ.continuous
      (mem_positiveTypeOne.mp hψ).2.2 hη
  set F₀ : Lp 𝕜 1 μ := indicatorConstLp 1 hVm hVtop ((μ.real V)⁻¹ : 𝕜)
  have hunif := tendstoUniformlyOn_integral_leftTranslation_mul (C := 1)
    (hφ.mono fun i hi z ↦ by simpa using norm_apply_le_one_of_mem_positiveTypeOne hi z) h F₀ hK
  filter_upwards [hφ, Metric.tendsto_nhds.mp (h F₀) η hη,
    Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) (by positivity)] with i hi hiF hiu x hx
  -- Both `ψ` and `φ i` are within `ε / 3` of their smoothings at `x`.
  have hclose {χ : G → 𝕜} (hχ : χ ∈ positiveTypeOne 𝕜 G)
      (hχF : ‖∫ z, F₀ z * χ z ∂μ - 1‖ < 2 * η) :
      ‖χ x - ∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * χ z ∂μ‖ < ε / 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity)
      ((norm_sub_integral_leftTranslation_mul_sq_le hVm hV0 hVtop hχ x).trans_lt ?_)
    have := RCLike.one_sub_re_le_norm_sub_one (∫ z, F₀ z * χ z ∂μ)
    rw [hη_def] at hχF
    linarith
  have hψx := hclose hψ (hψF.trans_lt (by linarith))
  have hφx := hclose hi (by
    rw [dist_eq_norm] at hiF
    linarith [norm_sub_le_norm_sub_add_norm_sub (∫ z, F₀ z * φ i z ∂μ) (∫ z, F₀ z * ψ z ∂μ) 1])
  have hiu := hiu x hx
  rw [dist_eq_norm] at hiu ⊢
  linarith [norm_sub_le_norm_sub_add_norm_sub (ψ x)
      (∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * ψ z ∂μ) (φ i x),
    norm_sub_le_norm_sub_add_norm_sub (∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * ψ z ∂μ)
      (∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * φ i z ∂μ) (φ i x),
    norm_sub_rev (φ i x) (∫ z, Lp.leftTranslation μ 1 𝕜 x F₀ z * φ i z ∂μ)]

/-- **Raikov's theorem.** On a locally compact group with a regular left Haar measure `μ`,
continuous functions of positive type with `φ 1 = 1` converge uniformly on compact sets, that is in
the compact-open topology of `C(G, 𝕜)`, exactly when they converge against every `f ∈ L¹(G, μ)`.
The family need only lie in `P₁(G)` eventually. -/
theorem tendsto_iff_forall_tendsto_integral_mul {ι : Type*} {l : Filter ι} {φ : ι → C(G, 𝕜)}
    {ψ : C(G, 𝕜)} (hφ : ∀ᶠ i in l, ⇑(φ i) ∈ positiveTypeOne 𝕜 G)
    (hψ : ⇑ψ ∈ positiveTypeOne 𝕜 G) :
    Tendsto φ l (𝓝 ψ) ↔
      ∀ f : Lp 𝕜 1 μ, Tendsto (fun i ↦ ∫ g, f g * φ i g ∂μ) l (𝓝 (∫ g, f g * ψ g ∂μ)) := by
  exact ⟨fun hT f ↦ tendsto_integral_mul_of_tendsto_of_norm_le hT
    (hφ.mono fun _ hi ↦ norm_apply_le_one_of_mem_positiveTypeOne hi) (L1.integrable_coeFn f),
    tendsto_of_forall_tendsto_integral_mul hφ hψ⟩

end TauCeti
