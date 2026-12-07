/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
import Mathlib.Probability.Distributions.Geometric

/-!
# Sequence spaces inside `Lᵖ` along disjoint sets

Let `s i` be pairwise disjoint measurable sets of finite positive measure. For `1 ≤ q < ∞`,
spreading the `i`-th coordinate of a sequence evenly over `s i` embeds the sequence space
`ℓ^q(ι; E)` isometrically into `L^q(μ; E)`: the sequence `x` goes to
`∑' i, μ(s i) ^ (-1 / q) • 1_(s i) x i`. On finite sums this is the norm formula
`TauCeti.norm_sum_indicatorConstLp` for indicator classes of disjoint sets, and the series
converges because its partial sums are Cauchy exactly when the `q`-th powers of the coordinate
norms are summable.

An atomless standard Borel probability space, such as the unit interval with Lebesgue measure,
has a sequence of disjoint sets of positive measure, so its `L^q` space contains an isometric copy
of `ℓ^q(ι; E)` for every countable index type `ι`. Together with the identity of `L^q`, this
gives the classical isometric embeddings of `L^q(0, 1)` and `ℓ^q` into `L^q(0, 1)`.

## Main definitions and results

* `TauCeti.disjointIndicatorₗᵢ`: the isometry `ℓ^q(ι; E) → L^q(μ; E)` attached to the sets
  `s i`, with `TauCeti.hasSum_disjointIndicatorₗᵢ` and `TauCeti.disjointIndicatorₗᵢ_single`.
* `TauCeti.exists_linearIsometry_lp_Lp_of_nullSingleton`: on an atomless standard Borel
  probability space, `ℓ^q(ι; E)` embeds isometrically into `L^q(μ; E)` for countable `ι`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {α 𝕜 ι E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {q : ℝ≥0∞} {s : ι → Set α}

/-- On sets of finite positive measure, the normalized indicator classes
`μ(s i) ^ (-1 / q) • 1_(s i) x i` of pairwise disjoint sets have `L^q` norm
`(∑ i ∈ t, ‖x i‖ ^ q) ^ (1 / q)` on every finite sum. -/
private theorem norm_sum_indicatorConstLp_normalized (hq₀ : q ≠ 0) (hq : q ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞) (hμs₀ : ∀ i, μ (s i) ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint s)) (t : Finset ι) (x : ι → E) :
    ‖∑ i ∈ t, indicatorConstLp q (hs i) (hμs i)
        (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • x i : E)‖ =
      (∑ i ∈ t, ‖x i‖ ^ q.toReal) ^ (1 / q.toReal) := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  have hpos (i : ι) : 0 < μ.real (s i) ^ q.toReal⁻¹ :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos (hμs₀ i) (hμs i)) _
  rw [← Finset.sum_coe_sort t, ← norm_toLp_smul_eq_norm_sum_indicatorConstLp hq₀ hq
    (fun i : t ↦ hs i) (fun i : t ↦ hμs i) (fun i j hij ↦ hd (Subtype.coe_injective.ne hij))
    (c := fun i : t ↦ algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹))
    (fun i ↦ by rw [norm_algebraMap', Real.norm_of_nonneg (hpos i).le]),
    PiLp.norm_eq_sum hq', ← Finset.sum_coe_sort t]
  simp [smul_smul, (hpos _).ne']

/-- The normalized indicator classes `μ(s i) ^ (-1 / q) • 1_(s i) f i` of an `ℓ^q` sequence `f`
along pairwise disjoint sets of finite positive measure are summable in `L^q`. -/
private theorem summable_indicatorConstLp_normalized [Fact (1 ≤ q)] [CompleteSpace E]
    (hq : q ≠ ∞) (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hμs₀ : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Function.onFun Disjoint s))
    (f : lp (fun _ : ι ↦ E) q) :
    Summable fun i ↦ indicatorConstLp q (hs i) (hμs i)
      (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • f i : E) := by
  have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := summable_iff_vanishing_norm.1 ((lp.memℓp f).summable hq')
    (ε ^ q.toReal) (by positivity)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have h := ht₀ t ht
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at h
  rw [norm_sum_indicatorConstLp_normalized (𝕜 := 𝕜) hq₀ hq hs hμs hμs₀ hd]
  calc (∑ i ∈ t, ‖f i‖ ^ q.toReal) ^ (1 / q.toReal)
      < (ε ^ q.toReal) ^ (1 / q.toReal) :=
        Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) h (by positivity)
    _ = ε := by rw [one_div, Real.rpow_rpow_inv hε.le hq'.ne']

variable (𝕜) in
/-- **Sequence spaces along disjoint sets.** For `1 ≤ q < ∞` and pairwise disjoint measurable
sets `s i` of finite positive measure, `x ↦ ∑' i, μ(s i) ^ (-1 / q) • 1_(s i) x i` is a linear
isometry from `ℓ^q(ι; E)` into `L^q(μ; E)`. -/
noncomputable def disjointIndicatorₗᵢ [Fact (1 ≤ q)] [CompleteSpace E] (hq : q ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞) (hμs₀ : ∀ i, μ (s i) ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint s)) :
    lp (fun _ : ι ↦ E) q →ₗᵢ[𝕜] Lp E q μ where
  toFun f := ∑' i, indicatorConstLp q (hs i) (hμs i)
    (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • f i : E)
  map_add' f g := by
    simp only [lp.coeFn_add, Pi.add_apply, smul_add, ← indicatorConstLp_add]
    exact (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).tsum_add
      (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd g)
  map_smul' a f := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_comm _ a, indicatorConstLp_smul (a := a),
      RingHom.id_apply]
    exact (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).tsum_const_smul a
  norm_map' f := by
    have hq₀ : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hq' : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
    -- The norms of the partial sums converge both to the norm of the series and to `‖f‖`.
    have h₁ := (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).hasSum.norm
    have h₂ := (lp.hasSum_norm hq' f).rpow_const (p := 1 / q.toReal) (.inr (by positivity))
    simp only [norm_sum_indicatorConstLp_normalized (𝕜 := 𝕜) hq₀ hq hs hμs hμs₀ hd, one_div,
      Real.rpow_rpow_inv (norm_nonneg f) hq'.ne'] at h₁ h₂
    exact tendsto_nhds_unique h₁ h₂

section DisjointIndicator

variable [Fact (1 ≤ q)] [CompleteSpace E] (hq : q ≠ ∞) (hs : ∀ i, MeasurableSet (s i))
  (hμs : ∀ i, μ (s i) ≠ ∞) (hμs₀ : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Function.onFun Disjoint s))

/-- `TauCeti.disjointIndicatorₗᵢ` evaluates to the series of the normalized indicator classes. -/
theorem disjointIndicatorₗᵢ_apply (f : lp (fun _ : ι ↦ E) q) :
    disjointIndicatorₗᵢ 𝕜 hq hs hμs hμs₀ hd f =
      ∑' i, indicatorConstLp q (hs i) (hμs i)
        (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • f i : E) :=
  (rfl)

/-- The normalized indicator classes of an `ℓ^q` sequence sum unconditionally to its image under
`TauCeti.disjointIndicatorₗᵢ`. -/
theorem hasSum_disjointIndicatorₗᵢ (f : lp (fun _ : ι ↦ E) q) :
    HasSum (fun i ↦ indicatorConstLp q (hs i) (hμs i)
        (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • f i : E))
      (disjointIndicatorₗᵢ 𝕜 hq hs hμs hμs₀ hd f) :=
  (summable_indicatorConstLp_normalized (𝕜 := 𝕜) hq hs hμs hμs₀ hd f).hasSum

/-- `TauCeti.disjointIndicatorₗᵢ` sends the sequence `lp.single q i x` to the indicator class of
`s i` with the value `μ(s i) ^ (-1 / q) • x`. -/
@[simp]
theorem disjointIndicatorₗᵢ_single [DecidableEq ι] (i : ι) (x : E) :
    disjointIndicatorₗᵢ 𝕜 hq hs hμs hμs₀ hd (lp.single q i x) =
      indicatorConstLp q (hs i) (hμs i) (algebraMap ℝ 𝕜 (μ.real (s i) ^ q.toReal⁻¹)⁻¹ • x : E) := by
  rw [disjointIndicatorₗᵢ_apply, tsum_eq_single i fun j hj ↦ by simp [hj]]
  simp

end DisjointIndicator

variable (𝕜 E ι) in
/-- **Sequence spaces in `L^q` of an atomless space.** On an atomless standard Borel probability
space, for instance the unit interval with Lebesgue measure, and for `1 ≤ q < ∞`, the sequence
space `ℓ^q(ι; E)` over a countable index type embeds isometrically into `L^q(μ; E)`. -/
theorem exists_linearIsometry_lp_Lp_of_nullSingleton [StandardBorelSpace α]
    [IsProbabilityMeasure μ] [NullSingletonClass μ] [Countable ι] [Fact (1 ≤ q)]
    [CompleteSpace E] (hq : q ≠ ∞) :
    Nonempty (lp (fun _ : ι ↦ E) q →ₗᵢ[𝕜] Lp E q μ) := by
  -- Pull back the singletons of a geometric law on `ℕ`, which all have positive mass.
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let r : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩
  have hr₀ : r ≠ 0 := fun h ↦ by simpa [r] using congrArg Subtype.val h
  have hr₁ : r ≠ 1 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [r] at this
  obtain ⟨T, hT⟩ :=
    Measure.exists_measurePreserving_of_nullSingleton μ (ProbabilityTheory.geometricMeasure r)
  have hs (i : ι) : MeasurableSet (T ⁻¹' {e i}) := hT.measurable (measurableSet_singleton _)
  have hμs (i : ι) : μ (T ⁻¹' {e i}) = ENNReal.ofReal ((1 - r) ^ e i * r) := by
    rw [hT.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
      ProbabilityTheory.geometricMeasure_singleton hr₀]
  exact ⟨disjointIndicatorₗᵢ 𝕜 hq hs (fun i ↦ by simp [hμs])
    (fun i ↦ by simp [hμs, ProbabilityTheory.geometricMeasure_pos hr₀ hr₁])
    fun i j hij ↦ (Set.disjoint_singleton.2 (he.ne hij)).preimage T⟩

end TauCeti
