/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.GaltonWatson.GenerationSize
import TauCeti.Probability.GaltonWatson.Inherited
import TauCeti.Probability.GaltonWatson.Seneta
import TauCeti.Probability.GaltonWatson.SizeBias
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Martingale.DensityProcess

/-!
# The Kesten–Stigum theorem

Let `Z` be a Galton–Watson process with offspring law `ν` of mean `m`, started from one individual,
and let `q` be its extinction probability. If `0 < m < ∞`, the normalized population `Z n / m ^ n`
has mean `1` for every `n`, and it converges almost surely to a finite limit `W`. In the
supercritical case `1 < m < ∞` the population survives with positive probability, and the question
is whether `m ^ n` is the right order of growth on survival, that is, whether `W` is not almost
surely zero. The theorem of Kesten and Stigum answers it by a moment condition slightly stronger
than finite mean: the following are equivalent,

* `E[L log L] < ∞` for `L` of law `ν`;
* `E[W] = 1`;
* `P(W = 0) = q`;

and `W = 0` almost surely when `E[L log L] = ∞`.

The proof is that of Lyons, Pemantle and Peres. On path space, let `P` be the law of the process
and `Q` the law of one plus the Galton–Watson process whose immigration law `ν̂ - 1` is the
size-biased offspring law shifted down by one. On the first `n + 1` coordinates, `Q` has density
`x n / m ^ n` with respect to `P`
(`MeasureTheory.Measure.markovChainLaw_immigrationKernel_map_add_one_apply`), so `E[W]` is the mass
of the absolutely continuous part of `Q`, and it is `1` or `0` according as `x n / m ^ n` is bounded
or unbounded `Q`-almost surely. By Seneta's theorem this depends on whether `ν̂ - 1` has a finite
logarithmic moment, which is the `L log L` condition for `ν`. Finally, the event `Z n / m ^ n → 0`
is an inherited property of the family tree, so that its probability is `q` or `1`.

No measurability of the generations `Z n` is assumed beyond that contained in
`MeasureTheory.Measure.IsGaltonWatson`. The main theorem provides one measurable limit `W` for which
the equivalences hold; that `E[W] = 1` when `1 < m < ∞` and `E[L log L] < ∞` is proved for every
almost sure limit `W`.

## Main results

* `MeasureTheory.Measure.IsGaltonWatson.ae_exists_tendsto_div_pow`: `Z n / m ^ n` converges almost
  surely to a finite limit, for every offspring law.
* `IsGaltonWatson.measureReal_setOf_tendsto_div_pow_zero_eq_extinctionProb_or_eq_one`, in the
  same namespace: for every real `c`, the event `Z n / c ^ n → 0` has probability `q` or `1`.
* `MeasureTheory.Measure.IsGaltonWatson.ae_tendsto_div_pow_zero_of_extinctionProb_eq_one`: if
  `q = 1`, then `Z n / c ^ n → 0` almost surely for every real `c`.
* `MeasureTheory.Measure.IsGaltonWatson.ae_tendsto_div_pow_zero_of_not_integrable_mul_log`: if
  `E[L log L] = ∞`, then `Z n / m ^ n → 0` almost surely.
* `MeasureTheory.Measure.IsGaltonWatson.integral_eq_one_of_integrable_mul_log`: if `1 < m < ∞` and
  `E[L log L] < ∞`, then every almost sure limit of `Z n / m ^ n` has mean `1`.
* `MeasureTheory.Measure.IsGaltonWatson.kestenStigum`: the Kesten–Stigum theorem.

## References

* H. Kesten and B. P. Stigum, A limit theorem for multidimensional Galton–Watson processes,
  *Annals of Mathematical Statistics* 37 (1966), 1211–1223.
* R. Lyons, R. Pemantle and Y. Peres, Conceptual proofs of `L log L` criteria for mean behavior
  of branching processes, *Annals of Probability* 23 (1995), 1125–1138, Theorem A.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  §5.1 and §12.2.
-/

public section

noncomputable section

open Filter ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

/-! ### The size-biased law on path space -/

section PathLaw

/-- The normalized population `x n / m ^ n` as a function of the path, with values in `[0, ∞]`. -/
private def normalizedPath (ν : Measure ℕ) (n : ℕ) (x : ℕ → ℕ) : ℝ≥0∞ :=
  x n / ν.offspringMean ^ n

private theorem measurable_normalizedPath (ν : Measure ℕ) (n : ℕ) :
    Measurable[Filtration.piLE n] (normalizedPath ν n) :=
  (measurable_of_countable fun k : ℕ ↦ (k : ℝ≥0∞) / ν.offspringMean ^ n).comp
    (Filtration.adapted_piLE n)

private theorem toReal_normalizedPath (ν : Measure ℕ) (n : ℕ) (x : ℕ → ℕ) :
    (normalizedPath ν n x).toReal = (x n : ℝ) / ν.offspringMean.toReal ^ n := by
  simp [normalizedPath, ENNReal.toReal_div]

private theorem measurable_limsup_normalizedPath (ν : Measure ℕ) :
    Measurable fun x ↦ limsup (fun n ↦ normalizedPath ν n x) atTop :=
  .limsup fun n ↦ (measurable_normalizedPath ν n).mono (Filtration.piLE.le n) le_rfl

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- For `0 < m < ∞`, the size-biased path law: a probability measure `Q` on path space which has
density `x n / m ^ n` with respect to the Galton–Watson law on the first `n + 1` coordinates. Under
`Q`, the normalized population is bounded when `m > 1` and `E[L log L] < ∞`, and unbounded when
`E[L log L] = ∞`. -/
private theorem exists_sizeBiased_pathLaw (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≠ ∞) :
    ∃ Q : Measure (ℕ → ℕ), IsProbabilityMeasure Q ∧
      (∀ n s, MeasurableSet[Filtration.piLE n] s →
        Q s = ∫⁻ x in s, normalizedPath ν n x ∂markovChainLaw (dirac 1) ν.gwKernel) ∧
      (1 < ν.offspringMean → Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν →
        ∀ᵐ x ∂Q, limsup (fun n ↦ normalizedPath ν n x) atTop < ∞) ∧
      (¬ Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν →
        ∀ᵐ x ∂Q, limsup (fun n ↦ normalizedPath ν n x) atTop = ∞) := by
  set ρ := (ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1) with hρ
  have : IsProbabilityMeasure ρ := isProbabilityMeasure_map_weighted_sub_one_iff.2 ⟨hm0, hm⟩
  have hshift : Measurable fun (x : ℕ → ℕ) i ↦ x i + 1 := by fun_prop
  have hlim := measurable_limsup_normalizedPath ν
  have hY : ν.IsGaltonWatsonImmigration ρ (fun n x ↦ x n)
      (markovChainLaw (dirac 0) (ν.immigrationKernel ρ)) := isGaltonWatsonImmigration_coord
  have hm' : 0 < ν.offspringMean.toReal := ENNReal.toReal_pos hm0 hm
  refine ⟨(markovChainLaw (dirac 0) (ν.immigrationKernel ρ)).map fun x i ↦ x i + 1,
    (isProbabilityMeasure_map_iff hshift.aemeasurable).2 inferInstance,
    fun n s hs ↦ markovChainLaw_immigrationKernel_map_add_one_apply hρ n hs,
    fun hm1 hL ↦ ?_, fun hL ↦ ?_⟩
  · refine (ae_map_iff hshift.aemeasurable (measurableSet_lt hlim measurable_const)).2 ?_
    have hm1' : 1 < ν.offspringMean.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hm).2 hm1
    filter_upwards [(hY.seneta hm1 hm).1 ((integrable_log_map_weighted_sub_one_iff hm).2 hL)]
      with x ⟨w, hw⟩
    have hadd := hw.add (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hm1'))
    have hreal : Tendsto (fun n ↦ (normalizedPath ν n fun i ↦ x i + 1).toReal) atTop (𝓝 w) := by
      rw [add_zero] at hadd
      refine hadd.congr fun n ↦ ?_
      rw [toReal_normalizedPath, Function.comp_apply, Nat.cast_add, Nat.cast_one, add_div, one_div]
    have hofReal := ENNReal.tendsto_ofReal hreal
    simp only [fun n ↦ ENNReal.ofReal_toReal (a := normalizedPath ν n fun i ↦ x i + 1)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero n hm0))] at hofReal
    rw [hofReal.limsup_eq]
    exact ENNReal.ofReal_lt_top
  · refine (ae_map_iff hshift.aemeasurable (measurableSet_eq_fun hlim measurable_const)).2 ?_
    filter_upwards [hY.ae_frequently_lt_div_pow_of_not_integrable_log
      (mt (integrable_log_map_weighted_sub_one_iff hm).1 hL)] with x hx
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ le_limsup_of_frequently_le' ?_
    refine (hx _ hm' r).mono fun n hn ↦ ?_
    have hle : (r : ℝ) ≤ (normalizedPath ν n fun i ↦ x i + 1).toReal := by
      rw [toReal_normalizedPath]
      refine hn.le.trans ?_
      gcongr
      exact Nat.le_succ _
    simpa using ENNReal.ofReal_le_of_le_toReal hle

/-- For `0 < m < ∞`, the normalized population converges in `[0, ∞]` to its upper limit, which is
finite, for almost every Galton–Watson path. The upper limit has mean `1` when `m > 1` and
`E[L log L] < ∞`, and it is almost surely zero when `E[L log L] = ∞`. -/
private theorem ae_tendsto_limsup_normalizedPath (hm0 : ν.offspringMean ≠ 0)
    (hm : ν.offspringMean ≠ ∞) :
    (∀ᵐ x ∂markovChainLaw (dirac 1) ν.gwKernel,
        Tendsto (fun n ↦ (x n : ℝ) / ν.offspringMean.toReal ^ n) atTop
          (𝓝 (limsup (fun n ↦ normalizedPath ν n x) atTop).toReal)) ∧
      (1 < ν.offspringMean → Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν →
        ∫ x, (limsup (fun n ↦ normalizedPath ν n x) atTop).toReal
          ∂markovChainLaw (dirac 1) ν.gwKernel = 1) ∧
      (¬ Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν →
        ∀ᵐ x ∂markovChainLaw (dirac 1) ν.gwKernel,
          limsup (fun n ↦ normalizedPath ν n x) atTop = 0) := by
  obtain ⟨Q, hQ, hX, hfin, htop⟩ := exists_sizeBiased_pathLaw hm0 hm
  have hXm := measurable_normalizedPath ν
  have hlim := measurable_limsup_normalizedPath ν
  have hlt := TauCeti.MeasureTheory.ae_limsup_lt_top_of_forall_setLIntegral_eq hXm hX
  refine ⟨?_, fun hm1 hL ↦ ?_, fun hL ↦ ?_⟩
  · filter_upwards [hlt, (AbsolutelyContinuous.rfl.add_right' Q).ae_le
      (TauCeti.MeasureTheory.ae_tendsto_limsup_of_forall_setLIntegral_eq hXm hX)] with x hx hconv
    simpa only [Function.comp_def, toReal_normalizedPath] using
      (ENNReal.tendsto_toReal hx.ne).comp hconv
  · have hac := (TauCeti.MeasureTheory.absolutelyContinuous_iff_ae_limsup_lt_top
      Filtration.iSup_piLE hXm hX).2 (hfin hm1 hL)
    rw [integral_toReal hlim.aemeasurable hlt,
      (TauCeti.MeasureTheory.absolutelyContinuous_iff_lintegral_limsup_eq
        Filtration.iSup_piLE hXm hX).1 hac, measure_univ, ENNReal.toReal_one]
  · have hsing := (TauCeti.MeasureTheory.mutuallySingular_iff_ae_limsup_eq_top
      Filtration.iSup_piLE hXm hX).2 (htop hL)
    exact (lintegral_eq_zero_iff hlim).1
      ((TauCeti.MeasureTheory.mutuallySingular_iff_lintegral_limsup_eq_zero
        Filtration.iSup_piLE hXm hX).1 hsing)

end PathLaw

/-! ### Galton–Watson processes -/

namespace IsGaltonWatson

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω} {ν : Measure ℕ}

/-- When the offspring mean is `0` or `∞`, its powers are the junk value `0` in `ℝ`, and so are the
quotients by them. -/
private theorem tendsto_div_pow_zero_of_toReal_eq_zero (hm : ν.offspringMean.toReal = 0)
    (x : ℕ → ℕ) : Tendsto (fun n ↦ (x n : ℝ) / ν.offspringMean.toReal ^ n) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [hm, zero_pow hn, div_zero]

variable [IsProbabilityMeasure ν]

/-- The population of a Galton–Watson process with offspring mean `m`, divided by `m ^ n`, converges
almost surely to a finite limit. When `m` is `0` or `∞`, the quotients are `0` for `n ≠ 0` by the
convention for division by zero. -/
theorem ae_exists_tendsto_div_pow (h : IsGaltonWatson ν Z μ) :
    ∀ᵐ ω ∂μ, ∃ w : ℝ,
      Tendsto (fun n ↦ (Z n ω : ℝ) / ν.offspringMean.toReal ^ n) atTop (𝓝 w) := by
  rcases eq_or_ne ν.offspringMean.toReal 0 with hm | hm
  · exact .of_forall fun ω ↦ ⟨0, tendsto_div_pow_zero_of_toReal_eq_zero hm (Z · ω)⟩
  obtain ⟨hm0, hmtop⟩ := ENNReal.toReal_ne_zero.1 hm
  exact ((isGaltonWatson_iff.1 h).ae (ae_tendsto_limsup_normalizedPath hm0 hmtop).1).mono
    fun ω hω ↦ ⟨_, hω⟩

/-- **A zero–one law on survival.** For every real `c`, the event that the population of a
Galton–Watson process is negligible with respect to `c ^ n` has probability either the extinction
probability or `1`: given survival, it has probability `0` or `1`. -/
theorem measureReal_setOf_tendsto_div_pow_zero_eq_extinctionProb_or_eq_one
    (h : IsGaltonWatson ν Z μ) (c : ℝ) :
    μ.real {ω | Tendsto (fun n ↦ (Z n ω : ℝ) / c ^ n) atTop (𝓝 0)} = ν.extinctionProb ∨
      μ.real {ω | Tendsto (fun n ↦ (Z n ω : ℝ) / c ^ n) atTop (𝓝 0)} = 1 := by
  have hmeas : MeasurableSet {x : ℕ → ℕ | Tendsto (fun n ↦ (x n : ℝ) / c ^ n) atTop (𝓝 0)} :=
    measurableSet_tendsto _ fun n ↦ by fun_prop
  have htree := (isGaltonWatson_iff.1 (isGaltonWatson_generationSize ν)).measureReal_eq hmeas
  rw [(isGaltonWatson_iff.1 h).measureReal_eq hmeas, ← htree, measureReal_def]
  refine (bgwLaw_eq_extinctionProb_or_eq_one ν
    (Set.isInherited_setOf_tendsto_generationSize_div_pow_zero c)).imp (fun hq ↦ ?_) fun h1 ↦ ?_
  · rw [hq, ENNReal.toReal_ofReal extinctionProb_nonneg]
  · rw [h1, ENNReal.toReal_one]

/-- If a Galton–Watson process dies out almost surely, then its population is almost surely
negligible with respect to `c ^ n`, for every real `c`. By
`MeasureTheory.Measure.extinctionProb_eq_one_iff`, this is the case when the offspring mean is at
most `1` and the offspring law is not the point mass at `1`. -/
theorem ae_tendsto_div_pow_zero_of_extinctionProb_eq_one (h : IsGaltonWatson ν Z μ)
    (hq : ν.extinctionProb = 1) (c : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) / c ^ n) atTop (𝓝 0) := by
  have hmeas : MeasurableSet {x : ℕ → ℕ | Tendsto (fun n ↦ (x n : ℝ) / c ^ n) atTop (𝓝 0)} :=
    measurableSet_tendsto _ fun n ↦ by fun_prop
  have h1 := (isGaltonWatson_coord (ν := ν)
    ).measureReal_setOf_tendsto_div_pow_zero_eq_extinctionProb_or_eq_one c
  rw [hq, or_self, measureReal_def, ENNReal.toReal_eq_one_iff] at h1
  exact (isGaltonWatson_iff.1 h).ae ((mem_ae_iff_prob_eq_one hmeas).2 h1)

/-- If the offspring law has infinite `L log L` moment, then the population of the Galton–Watson
process is almost surely negligible with respect to `m ^ n`, where `m` is the offspring mean. When
`m = ∞`, the quotients are `0` for `n ≠ 0` by the convention for division by zero. -/
theorem ae_tendsto_div_pow_zero_of_not_integrable_mul_log (h : IsGaltonWatson ν Z μ)
    (hL : ¬ Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) / ν.offspringMean.toReal ^ n) atTop (𝓝 0) := by
  rcases eq_or_ne ν.offspringMean.toReal 0 with hm | hm
  · exact .of_forall fun ω ↦ tendsto_div_pow_zero_of_toReal_eq_zero hm (Z · ω)
  obtain ⟨hm0, hmtop⟩ := ENNReal.toReal_ne_zero.1 hm
  obtain ⟨hconv, -, hzero⟩ := ae_tendsto_limsup_normalizedPath (ν := ν) hm0 hmtop
  filter_upwards [(isGaltonWatson_iff.1 h).ae hconv, (isGaltonWatson_iff.1 h).ae (hzero hL)]
    with ω hω h0
  rwa [h0, ENNReal.toReal_zero] at hω

/-- If the offspring law has mean `1 < m < ∞` and finite `L log L` moment, then any almost sure
limit `W` of the normalized population `Z n / m ^ n` has mean `1`: no mass is lost in the limit. -/
theorem integral_eq_one_of_integrable_mul_log (h : IsGaltonWatson ν Z μ)
    (hm1 : 1 < ν.offspringMean) (hm : ν.offspringMean ≠ ∞)
    (hL : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν) {W : Ω → ℝ}
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) / ν.offspringMean.toReal ^ n) atTop
      (𝓝 (W ω))) :
    ∫ ω, W ω ∂μ = 1 := by
  obtain ⟨hconv, hone, -⟩ := ae_tendsto_limsup_normalizedPath (one_pos.trans hm1).ne' hm
  have hlim := measurable_limsup_normalizedPath ν
  rw [← hone hm1 hL, ← (isGaltonWatson_iff.1 h).integral_comp
    hlim.ennreal_toReal.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hW, (isGaltonWatson_iff.1 h).ae hconv] with ω hω hω'
  exact tendsto_nhds_unique hω hω'

/-- **The Kesten–Stigum theorem.** Let `Z` be a Galton–Watson process whose offspring law `ν` has
mean `1 < m < ∞`. Then `Z n / m ^ n` converges almost surely to a measurable limit `W`, the
condition `E[L log L] < ∞` for `L` of law `ν` is equivalent to `E[W] = 1`, and also to
`P(W = 0) = q`, where `q` is the extinction probability, and if it fails, then `W = 0` almost
surely. -/
theorem kestenStigum (h : IsGaltonWatson ν Z μ) (hm1 : 1 < ν.offspringMean)
    (hm : ν.offspringMean ≠ ∞) :
    ∃ W : Ω → ℝ, Measurable W ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) / ν.offspringMean.toReal ^ n) atTop (𝓝 (W ω))) ∧
      (Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν ↔ ∫ ω, W ω ∂μ = 1) ∧
      (Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν ↔
        μ.real {ω | W ω = 0} = ν.extinctionProb) ∧
      (¬ Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν → ∀ᵐ ω ∂μ, W ω = 0) := by
  have := h.isProbabilityMeasure
  have hZ (n : ℕ) : AEMeasurable (fun ω ↦ (Z n ω : ℝ) / ν.offspringMean.toReal ^ n) μ :=
    (measurable_of_countable fun k : ℕ ↦
      (k : ℝ) / ν.offspringMean.toReal ^ n).comp_aemeasurable (h.hasLaw n).aemeasurable
  obtain ⟨W, hWm, hW⟩ := measurable_limit_of_tendsto_metrizable_ae hZ h.ae_exists_tendsto_div_pow
  have hzero (hL : ¬ Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν) : ∀ᵐ ω ∂μ, W ω = 0 := by
    filter_upwards [hW, h.ae_tendsto_div_pow_zero_of_not_integrable_mul_log hL] with ω hω hω0
    exact tendsto_nhds_unique hω hω0
  have hq : ν.extinctionProb < 1 := extinctionProb_lt_one_iff.2 (.inl hm1)
  -- `{W = 0}` is almost surely the event that `Z n / m ^ n → 0`, of probability `q` or `1`
  have hset : μ.real {ω | W ω = 0} =
      μ.real {ω | Tendsto (fun n ↦ (Z n ω : ℝ) / ν.offspringMean.toReal ^ n) atTop (𝓝 0)} := by
    refine measureReal_congr ?_
    filter_upwards [hW] with ω hω
    exact ⟨fun h0 : W ω = 0 ↦ h0 ▸ hω, tendsto_nhds_unique hω⟩
  have hone : (∀ᵐ ω ∂μ, W ω = 0) ↔ μ.real {ω | W ω = 0} = 1 := by
    rw [ae_iff_prob_eq_one (measurableSet_setOfPred.1 (measurableSet_eq_fun hWm measurable_const)),
      measureReal_def, ENNReal.toReal_eq_one_iff]
  have hiff : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν ↔ ∫ ω, W ω ∂μ = 1 := by
    refine ⟨fun hL ↦ h.integral_eq_one_of_integrable_mul_log hm1 hm hL hW, fun h1 ↦ ?_⟩
    by_contra hL
    rw [integral_eq_zero_of_ae (hzero hL)] at h1
    exact zero_ne_one h1
  refine ⟨W, hWm, hW, hiff, ⟨fun hL ↦ ?_, fun hWq ↦ ?_⟩, hzero⟩
  · rw [hset]
    refine (h.measureReal_setOf_tendsto_div_pow_zero_eq_extinctionProb_or_eq_one _).resolve_right
      fun h1 ↦ ?_
    -- otherwise `W = 0` almost surely, against `E[W] = 1`
    exact zero_ne_one
      ((integral_eq_zero_of_ae (hone.2 (hset.trans h1))).symm.trans (hiff.1 hL))
  · by_contra hL
    exact hq.ne (hWq.symm.trans (hone.1 (hzero hL)))

end IsGaltonWatson

end MeasureTheory.Measure
