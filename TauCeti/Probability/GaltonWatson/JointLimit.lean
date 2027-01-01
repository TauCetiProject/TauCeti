/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Interpolated.Limit
public import TauCeti.Probability.BrownianMotion.Bridge.Standard
public import TauCeti.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Topology.ContinuousMap.Vervaat
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.GaltonWatson.GeometricOffspring
import TauCeti.Probability.GaltonWatson.HeightProcess
import TauCeti.Probability.GaltonWatson.LargeTree
import TauCeti.Probability.GaltonWatson.MaximalDiscrepancy
import TauCeti.Probability.GaltonWatson.VervaatLimit
import TauCeti.Topology.UnitInterval.Half

/-!
# Łukasiewicz paths, height functions and contour functions of large conditioned trees

Let `ν` be a critical offspring law of finite variance `σ² > 0`, and let `T n` be the
Bienaymé–Galton–Watson tree of `ν` conditioned to have `n` vertices. Let `W` be the Łukasiewicz path
of `T n`, and `H k` the height of its vertex `k` in depth-first order. This file proves that `H` is
close to `(2 / σ²) W` on every interval `[0, a n]` with `a < 1`, at the scale `√n`:

`P(|H k - (2 / σ²) W k| > ε √n for some k ≤ a n) → 0`.

It deduces that the scaling limit of the Łukasiewicz path determines those of the height function
and of the contour function. If `W / (σ √n)`, interpolated on `[0, 1]`, converges in distribution to
a random path `Z`, then, jointly,

`(W / (σ √n), H / √n, C / √n) → (Z, (2 / σ) Z, (2 / σ) Z)`,

where `H` and `C` are the height function and the contour function, run on `[0, 1]`. When `ν` has
span `1`, the Łukasiewicz path converges to the Vervaat transform of a Brownian bridge, so the joint
limit holds with this transform as `Z`. This applies to the uniform plane tree with `n` vertices,
which is the tree `T n` for geometric offspring of parameter `1 / 2`, of variance `2`.

The first statement comes from the forest of independent trees with offspring law `ν`. There the
height process is close to `2 / σ²` times the walk above its running minimum. Up to a constant, the
probability of an event that depends on the first `a n` vertices of `T n` is at most its probability
for a tree conditioned to have at least `n` vertices, which is controlled by the forest. The
behaviour of the contour function near the time `1` follows from the invariance of the law of `T n`
under mirror images.

Except for the limits with the Vervaat transform of a Brownian bridge, no assumption is made on the
span of `ν`: the statements hold along any sizes `n i → ∞`. The conditioned law is the zero measure
for the sizes that have probability `0`, so the limit theorems are stated for integrals of bounded
continuous functions, and the first of them also for random variables when all the conditioned laws
are probability measures.

## Main results

In the namespace `MeasureTheory.Measure`:

* `tendsto_sizeConditionedLaw_exists_lt_abs_heights_sub`: the heights are close to `(2 / σ²) W`,
  uniformly over the vertices `k ≤ a n`.
* `tendstoInProbability_dist_stopAt_heightFunction_sizeConditionedLaw`: the same for the
  interpolated functions on `[0, a]`.
* `tendstoInDistribution_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw` and
  `tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw`: the joint
  limit, from that of the Łukasiewicz path.
* `tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw_vervaat`: for
  an offspring law of span `1`, the joint limit with the Vervaat transform of a Brownian bridge.

In the namespace `TauCeti`:

* `IsBrownianBridge.tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_uniformOn`: this
  joint limit for uniform plane trees.

## References

* J.-F. Marckert and A. Mokkadem, *The depth first processes of Galton–Watson trees converge to the
  same Brownian excursion*, Ann. Probab. 31 (2003), 1655–1678, Theorems 1–3, pp. 1659–1660, under
  an exponential moment.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078 (2013),
  arXiv:1109.4138v3, Lemma 4 and Theorem 3, pp. 10–14, for offspring laws in a stable domain of
  attraction, which include those of finite variance. The order of the steps is the same.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  module `BGW.StableTrees.FiniteVarianceContour`, theorem
  `tendsto_exactHeightContour_finiteVariance`: an earlier formalization of the joint limit of the
  height and contour functions, for critical offspring laws of finite variance. There too the limit
  is identified with the Vervaat transform of the Brownian bridge. Here the limit of the two
  functions is joint with that of the Łukasiewicz path.
-/

public section

open Filter ProbabilityTheory TauCeti TauCeti.PlaneTree Topology unitInterval
open scoped BoundedContinuousFunction ENNReal NNReal

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- **The heights of a large conditioned tree are close to a multiple of its Łukasiewicz path.** Let
`ν` be an offspring law of mean `1` and finite variance `σ² > 0`, and let `a < 1`. For the tree
conditioned to have `n` vertices, the probability that the height of the vertex `k` differs from
`2 / σ²` times the value `W k` of the Łukasiewicz path by more than `ε √n`, for some `k ≤ a n`,
tends to `0`. For the sizes `n` of probability `0` the conditioned law is the zero measure. The
hypothesis `0 < Var` includes that the variance is finite, as the variance is `0` by convention
otherwise. -/
theorem tendsto_sizeConditionedLaw_exists_lt_abs_heights_sub (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {a : ℝ} (ha : a < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ν.sizeConditionedLaw n {t | ∃ k : ℕ, (k : ℝ) ≤ a * n ∧
      ε * √n < |(t.heights.getD k 0 : ℝ) - 2 / Var[fun k : ℕ ↦ (k : ℝ); ν] *
        t.degrees.lukasiewiczPath k|}) atTop (𝓝 0) := by
  have hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν := memLp_two_of_variance_ne_zero .of_discrete hvar.ne'
  -- The estimate for the forest at fixed times, and then uniformly in time.
  have hfixed (t : ℝ≥0) := tendstoInMeasure_forestHeight_sub hcrit hvar
    (k := fun n ↦ ⌊t * n⌋₊) (.of_bound t <| .of_forall fun n ↦ by
      simpa using (by exact_mod_cast Nat.floor_le (zero_le (a := t * n)) :
        (⌊t * n⌋₊ : ℝ) ≤ t * n))
  have hforest := tendsto_infinitePi_exists_lt_abs_forestHeight_sub hcrit hν (fun t ↦ by
    simpa [forestWalkInf_def] using hfixed t) 2 hε
  -- The conditioned tree is dominated by the forest.
  obtain ⟨C, hC⟩ := exists_sizeConditionedLaw_heights_sub_le hcrit hν ha
  have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) hforest (.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun n ↦ (hC n _ _).trans ?_
  gcongr with x k
  exact fun hk ↦ by exact_mod_cast hk.le

/-- **The height function follows the Łukasiewicz path before a fixed time.** Let `ν` be an
offspring law of mean `1` and finite variance `σ² > 0`, let `n i → ∞`, and let `a < 1`. For the tree
conditioned to have `n i` vertices, the uniform distance on `[0, a]` between the height function
divided by `√(n i)` and `2 / σ` times the interpolated Łukasiewicz path divided by `σ √(n i)` tends
to `0` in probability. For the sizes of probability `0` the conditioned law is the zero measure. -/
theorem tendstoInProbability_dist_stopAt_heightFunction_sizeConditionedLaw {ι : Type*}
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {l : Filter ι}
    {n : ι → ℕ} (hn : Tendsto n l atTop) {a : I} (ha : a < 1) :
    TendstoInProbability (fun i ↦ ν.sizeConditionedLaw (n i))
      (fun i t ↦ dist (stopAt a ((√(n i))⁻¹ • t.heightFunction))
        (stopAt a ((2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • interpolate (n i) fun k ↦
          (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √(n i))))) l 0 := by
  obtain ⟨a', haa', ha'⟩ := exists_between (Subtype.coe_lt_coe.2 ha)
  refine tendstoInProbability_dist_stopAt_smul_heightFunction_smul_interpolate hn
    (.of_forall fun i ↦ ae_size_eq_sizeConditionedLaw ν (n i))
    (W := fun _ t k ↦ t.degrees.lukasiewiczPath k) haa' fun ε hε ↦ ?_
  simpa only [Real.sq_sqrt hvar.le, Function.comp_def] using
    (tendsto_sizeConditionedLaw_exists_lt_abs_heights_sub hcrit hvar ha' hε).comp hn

/-- **Joint limit of the Łukasiewicz path, the height function and the contour function.** Let `ν`
be an offspring law of mean `1` and finite variance `σ² > 0`, and let `n i → ∞` along a filter,
where trees with `n i` vertices have positive probability. If the interpolated Łukasiewicz path of
the tree conditioned to have `n i` vertices, divided by `σ √(n i)`, converges in distribution to
`Z`, then this path, the height function divided by `√(n i)` and the contour function divided by
`√(n i)` converge jointly in distribution to `(Z, (2 / σ) Z, (2 / σ) Z)`. -/
theorem tendstoInDistribution_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {l : Filter ι}
    {n : ι → ℕ} [∀ i, IsProbabilityMeasure (ν.sizeConditionedLaw (n i))] {Z : Ω → C(I, ℝ)}
    (hn : Tendsto n l atTop)
    (h : TendstoInDistribution (fun i (t : PlaneTree Unit) ↦ interpolate (n i) fun k ↦
      (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √(n i))) l Z
      (fun i ↦ ν.sizeConditionedLaw (n i)) P) :
    TendstoInDistribution (fun i (t : PlaneTree Unit) ↦
      (interpolate (n i) fun k ↦
          (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √(n i)),
        (√(n i))⁻¹ • t.heightFunction, (√(n i))⁻¹ • t.contourFunction)) l
      (fun ω ↦ (Z ω, (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • Z ω,
        (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • Z ω)) (fun i ↦ ν.sizeConditionedLaw (n i)) P := by
  -- The hypotheses hold along a countably generated filter larger than `l`, for which it is enough
  -- to consider sequences.
  refine .mono_left ?_ (le_inf hn.le_comap h.tendsto.le_comap)
  refine (tendstoInDistribution_iff_forall_seq_tendsto
    (fun _ ↦ measurable_from_top.aemeasurable)
    (by have := h.aemeasurable_limit; fun_prop)).2 fun u hu ↦ ?_
  obtain ⟨hnu, hWu⟩ := tendsto_inf.1 hu
  rw [tendsto_comap_iff] at hnu hWu
  refine
    tendstoInDistribution_prodMk_prodMk_smul_heightFunction_smul_contourFunction_of_forall_stopAt
    (n := n ∘ u) (by simp)
    (.of_forall fun j ↦ (ae_size_eq_sizeConditionedLaw ν _).mono fun t ht ↦ ht.ge) ?_
    ⟨fun _ ↦ measurable_from_top.aemeasurable, h.aemeasurable_limit, hWu⟩ fun a ha ↦
      tendstoInProbability_dist_stopAt_heightFunction_sizeConditionedLaw hcrit hvar hnu ha
  simpa [← div_eq_mul_inv, Real.div_sqrt, Function.comp_def] using
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hnu)

/-- **Joint limit of the Łukasiewicz path, the height function and the contour function, for
integrals of bounded continuous functions.** Let `ν` be an offspring law of mean `1` and finite
variance `σ² > 0`, and let `n i → ∞` along a filter. If the interpolated Łukasiewicz path of the
tree conditioned to have `n i` vertices, divided by `σ √(n i)`, converges in distribution to `Z`,
then this path, the height function divided by `√(n i)` and the contour function divided by
`√(n i)` converge jointly in distribution to `(Z, (2 / σ) Z, (2 / σ) Z)`.

Both convergences are those of the integrals of bounded continuous functions. The conditioned laws
are zero for the sizes that have probability `0`, and `P` is any measure. The hypothesis `h`,
applied to the constant function `1`, says that the masses of the conditioned laws, which are `0` or
`1`, converge to the real number `P.real univ`. -/
theorem tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hcrit : ν.offspringMean = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) {l : Filter ι} {n : ι → ℕ} {Z : Ω → C(I, ℝ)}
    (hn : Tendsto n l atTop)
    (h : ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun i ↦ ∫ t, F (interpolate (n i) fun k ↦
        (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √(n i)))
          ∂ν.sizeConditionedLaw (n i)) l (𝓝 (∫ ω, F (Z ω) ∂P)))
    (F : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ t, F (interpolate (n i) fun k ↦
          (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √(n i)),
        (√(n i))⁻¹ • t.heightFunction, (√(n i))⁻¹ • t.contourFunction)
          ∂ν.sizeConditionedLaw (n i)) l
      (𝓝 (∫ ω, F (Z ω, (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • Z ω,
        (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • Z ω) ∂P)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- The masses of the conditioned laws are `0` or `1`, and so is their limit.
  have hmass : Tendsto (fun i ↦ (ν.sizeConditionedLaw (n i)).real Set.univ) l
      (𝓝 (P.real Set.univ)) := by simpa using h (.const _ 1)
  have hmem : P.real Set.univ ∈ ({0, 1} : Set ℝ) := by
    refine (Set.toFinite _).isClosed.mem_of_tendsto hmass (.of_forall fun i ↦ ?_)
    rcases eq_zero_or_isProbabilityMeasure (ν.sizeConditionedLaw (n i)) with h0 | h1
    · simp [h0]
    · simp
  rcases hmem with h0 | h1
  · -- If the limit is `0`, the conditioned laws are eventually `0`, and both sides are `0`.
    refine (h (F.compContinuous ⟨fun x ↦ (x, (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • x,
      (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • x), by fun_prop⟩)).congr' ?_
    filter_upwards [(h0 ▸ hmass).eventually_lt_const one_pos] with i hi
    have : ν.sizeConditionedLaw (n i) = 0 :=
      (eq_zero_or_isProbabilityMeasure _).resolve_right fun _ ↦ by simp at hi
    simp [this]
  · -- Otherwise they are eventually probability measures: restrict to the indices where they are.
    have : IsProbabilityMeasure P := isProbabilityMeasure_iff_real.2 h1
    have hprob := eventually_isProbabilityMeasure_of_tendsto_measureReal_univ (h1 ▸ hmass)
    let S : Set ι := {i | IsProbabilityMeasure (ν.sizeConditionedLaw (n i))}
    have hS : Set.range ((↑) : S → ι) ∈ l := by rwa [Subtype.range_coe]
    have (j : S) : IsProbabilityMeasure (ν.sizeConditionedLaw (n j)) := j.property
    have : (Filter.comap ((↑) : S → ι) l).NeBot := hl.comap_of_range_mem hS
    have hW := tendstoInDistribution_of_forall_integral_tendsto
      (fun _ ↦ measurable_from_top.aemeasurable)
      fun G ↦ (h G).comp (tendsto_comap (f := ((↑) : S → ι)))
    have hjoint :=
      tendstoInDistribution_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw
        hcrit hvar (n := fun j : S ↦ n j) (hn.comp tendsto_comap) hW
    rw [← tendsto_comap'_iff hS]
    exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hjoint.forall_aemeasurable
      hjoint.aemeasurable_limit).1 hjoint F

/-- **The Łukasiewicz path, the height function and the contour function of large critical trees
converge jointly.** Let `ν` be an offspring law of mean `1`, finite variance `σ² > 0` and span `1`,
and let `V b` be the Vervaat transform of a Brownian bridge `b`. As `n → ∞`, the interpolated
Łukasiewicz path divided by `σ √n`, the height function divided by `√n` and the contour function
divided by `√n` of the tree conditioned to have `n` vertices converge jointly in distribution to
`(V b, (2 / σ) V b, (2 / σ) V b)`. A variance `Var[·; ν]` that is infinite is `0` by convention, so
`hvar` contains the finiteness. The conditioned law is the zero measure when the tree has `n`
vertices with probability `0`. By the statement for `F = 1`, this happens for finitely many `n`
only. -/
theorem tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw_vervaat
    (hcrit : ν.offspringMean = 1) (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν])
    (hspan : ν.offspringSpan = 1) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b : Ω → C(I, ℝ)} (hb : IsBrownianBridge b P)
    (F : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
          (t.degrees.lukasiewiczPath k : ℝ) / (√Var[fun k : ℕ ↦ (k : ℝ); ν] * √n),
        (√n)⁻¹ • t.heightFunction, (√n)⁻¹ • t.contourFunction) ∂ν.sizeConditionedLaw n) atTop
      (𝓝 (∫ ω, F ((b ω).vervaat, (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • (b ω).vervaat,
        (2 / √Var[fun k : ℕ ↦ (k : ℝ); ν]) • (b ω).vervaat) ∂P)) :=
  tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw hcrit hvar
    tendsto_id (tendsto_integral_interpolate_lukasiewiczPath_sizeConditionedLaw_of_isBrownianBridge
      hcrit hvar hspan hb) F

end MeasureTheory.Measure

open MeasureTheory Measure

namespace TauCeti

/-- **The Łukasiewicz path, the height function and the contour function of large uniform plane
trees converge jointly.** Let `V b` be the Vervaat transform of a Brownian bridge `b`. As `n → ∞`,
the interpolated Łukasiewicz path divided by `√(2 n)`, the height function divided by `√n` and the
contour function divided by `√n` of the uniform plane tree with `n` vertices converge jointly in
distribution to `(V b, √2 V b, √2 V b)`. For `n = 0` there is no such tree and the uniform law is
the zero measure. -/
theorem IsBrownianBridge.tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_uniformOn
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {b : Ω → C(I, ℝ)} (hb : IsBrownianBridge b P)
    (F : C(I, ℝ) × C(I, ℝ) × C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ t, F (interpolate n fun k ↦
          (t.degrees.lukasiewiczPath k : ℝ) / √(2 * n),
        (√n)⁻¹ • t.heightFunction, (√n)⁻¹ • t.contourFunction)
          ∂uniformOn {t : PlaneTree Unit | t.size = n}) atTop
      (𝓝 (∫ ω, F ((b ω).vervaat, √2 • (b ω).vervaat, √2 • (b ω).vervaat) ∂P)) := by
  -- The uniform plane tree is a conditioned tree with geometric offspring of parameter `1 / 2`.
  have hvar : Var[fun k : ℕ ↦ (k : ℝ); geometricMeasure half] = 2 := by
    rw [Probability.variance_natCast_geometricMeasure]
    norm_num
  simpa [hvar, Probability.sizeConditionedLaw_geometric_eq_uniformOn] using
    tendsto_integral_lukasiewiczPath_heightFunction_contourFunction_sizeConditionedLaw_vervaat
      (ν := geometricMeasure half) (by norm_num) (by simp [hvar])
      (offspringSpan_geometricMeasure half_ne_zero half_ne_one) hb F

end TauCeti
