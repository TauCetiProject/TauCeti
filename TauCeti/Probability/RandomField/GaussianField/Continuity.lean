/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.GaussianField.Dudley
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.RandomField.GaussianField.Basic
import TauCeti.Probability.RandomField.LogModulus

/-!
# Continuity of Gaussian fields from finite entropy and from a logarithmic modulus

Let `f : T → Ω → ℝ` be a Gaussian field with canonical pseudometric
`d(s, t) = (E (f s − f t)²)^{1/2}` and entropy integral `J(δ) = ∫_0^δ H(ε)^{1/2} dε`. If
`J(diam T / 2)` is finite, then `f` has a modification whose paths are bounded and uniformly
continuous for `d`. The field need not be centred and `T` carries no topology: continuity is
measured by `d` alone.

On a bounded subset `T` of a finite-dimensional real normed space, the logarithmic modulus
`E (f s − f t)² ≤ C |log ‖s − t‖|^{−1−α}` with `α > 0` makes the entropy integral finite and makes
`d` small on small Euclidean distances, so the same modification has paths that are bounded and
uniformly continuous on `T` for the norm.

## Main results

* `ProbabilityTheory.IsGaussianProcess.ae_uniformContinuousOn_of_entropyIntegral`: on a countable
  `S ⊆ T`, almost every path of `f` is uniformly continuous for `d`.
* `ProbabilityTheory.IsGaussianProcess.exists_continuous_modification_of_entropyIntegral`:
  **continuity from finite entropy**, the modification with bounded, `d`-uniformly continuous
  paths.
* `ProbabilityTheory.IsGaussianProcess.exists_continuous_modification_of_logModulus`:
  **the logarithmic modulus criterion**, a modification whose paths are bounded and uniformly
  continuous on `T` for the norm.

## Implementation notes

The mean `m t = E f t` is split off only inside the probabilistic estimate. Dudley's modulus
bound over countable sets of pairs
(`ProbabilityTheory.IsGaussianProcess.lintegral_iSup_enorm_sub_le_entropyIntegral`) controls the
centred field `f − m` with the canonical pseudometric of `f` itself, and `|m s − m t| ≤ d(s, t)`
handles the mean, so no second pseudometric is introduced.

A finite entropy integral makes every covering number finite, so `T` is totally bounded for `d`
and has a countable dense set `S`, on which the paths are controlled. On a measurable event of
full probability, the paths of a measurable version of `f` are uniformly continuous on `S`, and
the modification is their extension by continuity (`Dense.extend`); it is `0` off that event. For
each `t` the extension is the limit along chosen centres in `S` within `1/(n+1)` of `t`, which
makes each coordinate measurable, and it agrees with `f t` almost surely because the centres
converge to `t` in `L²(P)` (`TauCeti.IsSecondOrderField.ae_eq_of_tendsto_canonicalDist`). The
paths are bounded because `T` is totally bounded.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 1.3.5,
  (1.3.9), p. 15, and Theorem 1.4.1, (1.4.4), pp. 20–21.
* C. Gaetan and X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, §1.4, p. 16.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section EntropyIntegral

variable {T : Type*} {f : T → Ω → ℝ}

/-- On a countable set `S` of indices, almost every path of a Gaussian field with finite
entropy integral is uniformly continuous for the canonical pseudometric `d`. -/
theorem ae_uniformContinuousOn_of_entropyIntegral (hf : IsGaussianProcess f P)
    (hH : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) {S : Set T} (hS : S.Countable) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∃ δ > 0, ∀ s ∈ S, ∀ t ∈ S,
      canonicalDist f P s t < δ → |f s ω - f t ω| < η := by
  have := hf.isProbabilityMeasure
  set X : T → Ω → ℝ := fun t ω ↦ f t ω - P[f t]
  set r : ℕ → ℝ := fun n ↦ 1 / (n + 1)
  set R : ℕ → Set (T × T) := fun n ↦ {p | p.1 ∈ S ∧ p.2 ∈ S ∧ canonicalDist f P p.1 p.2 ≤ r n}
  have hR (n : ℕ) : (R n).Countable :=
    (hS.prod hS).mono fun p (hp : p ∈ R n) ↦ (⟨hp.1, hp.2.1⟩ : p ∈ S ×ˢ S)
  -- The modulus of the centred field over `S` at scale `r n`.
  set M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ⨆ p ∈ R n, ‖X p.2 ω - X p.1 ω‖ₑ
  have hM (n : ℕ) : AEMeasurable (M n) P := AEMeasurable.biSup _ (hR n) fun p _ ↦
    (((hf.aemeasurable _).sub_const _).sub ((hf.aemeasurable _).sub_const _)).eNorm
  have hMle (n : ℕ) : ∫⁻ ω, M n ω ∂P ≤ 30 * entropyIntegral f P (ENNReal.ofReal (r n)) :=
    hf.lintegral_iSup_enorm_sub_le_entropyIntegral (hR n) fun p hp ↦ hp.2.2
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hJ : Tendsto (fun n ↦ 30 * entropyIntegral f P (ENNReal.ofReal (r n))) atTop (𝓝 0) := by
    have := (tendsto_entropyIntegral_nhds_zero hH).comp
      (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hr)
    simpa using ENNReal.Tendsto.const_mul this (Or.inr ENNReal.ofNat_ne_top)
  -- The limit of the moduli has zero mean, so it vanishes almost surely.
  have hL : ∫⁻ ω, ⨅ n, M n ω ∂P = 0 :=
    le_antisymm (ge_of_tendsto' hJ fun n ↦ (lintegral_mono fun ω ↦ iInf_le _ n).trans (hMle n))
      zero_le
  filter_upwards [(lintegral_eq_zero_iff' (AEMeasurable.iInf hM)).mp hL] with ω hω η hη
  obtain ⟨n₁, hn₁⟩ := iInf_lt_iff.mp (hω.trans_lt (ENNReal.ofReal_pos.mpr (half_pos hη)))
  obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (half_pos hη)
  set n := max n₁ n₂
  have hrn : r n ≤ r n₂ := one_div_le_one_div_of_le (by positivity) (by simp [n])
  refine ⟨r n, by positivity, fun s hs t ht hst ↦ ?_⟩
  -- Increments of `f` are those of the centred field plus a change of mean of size `≤ d`.
  have hpair : (t, s) ∈ R n₁ := ⟨ht, hs, by
    rw [canonicalDist_comm]
    exact hst.le.trans (one_div_le_one_div_of_le (by positivity) (by simp [n]))⟩
  have hX : |X s ω - X t ω| < η / 2 := by
    have := (le_biSup (fun p ↦ ‖X p.2 ω - X p.1 ω‖ₑ) hpair).trans_lt hn₁
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff (half_pos hη)] at this
  have hm : |P[f s] - P[f t]| < η / 2 :=
    ((hf.isSecondOrderField.abs_integral_sub_integral_le_canonicalDist s t).trans_lt hst).trans_le
      (hrn.trans hn₂.le)
  calc |f s ω - f t ω| = |(X s ω - X t ω) + (P[f s] - P[f t])| := by
        congr 1
        simp only [X]
        ring
    _ ≤ |X s ω - X t ω| + |P[f s] - P[f t]| := abs_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add hX hm
    _ = η := add_halves η

/-- **Continuity from finite entropy.** A Gaussian field whose entropy integral up to half the
diameter is finite has a modification with measurable coordinates whose paths are bounded and
uniformly continuous for the canonical pseudometric `d`. The field need not be centred. -/
theorem exists_continuous_modification_of_entropyIntegral (hf : IsGaussianProcess f P)
    (hH : entropyIntegral f P (canonicalDiam f P / 2) < ⊤) :
    ∃ f' : T → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t, f' t =ᵐ[P] f t) ∧
      ∀ ω, (∃ M, ∀ t, |f' t ω| ≤ M) ∧
        ∀ η > 0, ∃ δ > 0, ∀ s t, canonicalDist f P s t < δ → |f' s ω - f' t ω| < η := by
  have hso := hf.isSecondOrderField
  let := hso.canonicalPseudoMetricSpace
  -- `T` is totally bounded for `d`, with a countable dense `S` and centres `π n t ∈ S` near `t`.
  have htb : TotallyBounded (univ : Set T) := Metric.totallyBounded_iff.mpr fun ε hε ↦
    have ⟨C, hC⟩ := canonicalCoveringNumber_lt_top_iff.mp
      (canonicalCoveringNumber_lt_top_of_entropyIntegral_lt_top hH (half_pos hε))
    ⟨C, C.finite_toSet, fun t _ ↦ have ⟨c, hc, htc⟩ := hC t
      mem_biUnion hc (htc.trans_lt (half_lt_self hε))⟩
  obtain ⟨S, hS, hSd⟩ := htb.isSeparable
  replace hSd : Dense S := fun t ↦ hSd (mem_univ t)
  choose π hπ hπS using fun (n : ℕ) t ↦ Metric.dense_iff.mp hSd t (1 / (n + 1)) (by positivity)
  have hπt (t : T) : Tendsto (fun n ↦ canonicalDist f P (π n t) t) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ canonicalDist_nonneg ..) (fun n ↦ le_of_lt (hπ n t))
      tendsto_one_div_add_atTop_nhds_zero_nat
  -- A measurable version `f₀` of `f`, uniformly continuous on `S` on a measurable full event `G`.
  set f₀ : T → Ω → ℝ := fun t ↦ (hf.aemeasurable t).mk (f t)
  have hagree : ∀ᵐ ω ∂P, ∀ s ∈ S, f s ω = f₀ s ω :=
    (ae_ball_iff hS).mpr fun s _ ↦ (hf.aemeasurable s).ae_eq_mk
  have hgood : ∀ᵐ ω ∂P, UniformContinuous fun s : S ↦ f₀ s ω := by
    filter_upwards [hagree, hf.ae_uniformContinuousOn_of_entropyIntegral hH hS] with ω h₁ h₂
    refine Metric.uniformContinuous_iff.mpr fun η hη ↦ ?_
    obtain ⟨δ, hδ, hδη⟩ := h₂ η hη
    exact ⟨δ, hδ, fun s t hst ↦
      h₁ s s.property ▸ h₁ t t.property ▸ hδη s s.property t t.property hst⟩
  obtain ⟨G, hGae, hGm, hG⟩ := hgood.exists_measurable_mem
  -- The modification: on `G` the extension from `S`, the limit along the centres `π n t`; else `0`.
  set f' : T → Ω → ℝ := fun t ↦ G.indicator fun ω ↦ hSd.extend (fun s : S ↦ f₀ s ω) t
  have hlim (ω : Ω) (hω : ω ∈ G) (t : T) : Tendsto (fun n ↦ f₀ (π n t) ω) atTop (𝓝 (f' t ω)) := by
    simp only [f', indicator_of_mem hω]
    exact (hSd.extend_spec (hG ω hω) t).comp
      (tendsto_comap_iff.mpr (tendsto_iff_dist_tendsto_zero.mpr (hπt t)) :
        Tendsto (fun n ↦ (⟨π n t, hπS n t⟩ : S)) atTop _)
  refine ⟨f', fun t ↦ ?_, fun t ↦ ?_, fun ω ↦ ?_⟩
  · -- Measurability: `f' t` is the pointwise limit of `1_G f₀ (π n t)`.
    refine measurable_of_tendsto_metrizable (f := fun n ↦ G.indicator (f₀ (π n t)))
      (fun n ↦ (hf.aemeasurable _).measurable_mk.indicator hGm) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simpa [indicator_of_mem hω] using hlim ω hω t
    · simp [f', indicator_of_notMem hω]
  · refine hso.ae_eq_of_tendsto_canonicalDist (hπt t) ?_
    filter_upwards [hagree, hGae] with ω h₁ hω
    simpa only [h₁ _ (hπS _ t)] using hlim ω hω t
  have huc : UniformContinuous fun t ↦ f' t ω := by
    by_cases hω : ω ∈ G
    · simpa only [f', indicator_of_mem hω] using hSd.uniformContinuous_extend (hG ω hω)
    · simpa only [f', indicator_of_notMem hω] using uniformContinuous_const
  -- Boundedness: the uniformly continuous image of the totally bounded `T` is bounded.
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (htb.image huc).isBounded
  exact ⟨⟨M, fun t ↦ hM _ (mem_image_of_mem _ (mem_univ t))⟩, fun η hη ↦
    (Metric.uniformContinuous_iff.mp huc η hη).imp fun δ ⟨hδ, h⟩ ↦ ⟨hδ, fun s t ↦ @h s t⟩⟩

end EntropyIntegral

section LogModulus

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → Ω → ℝ} {T : Set E} {C α η : ℝ}

/-- **The logarithmic modulus criterion.** Let `f` be a real field on a finite-dimensional real
normed space `E`, Gaussian on a bounded set `T`, whose increments satisfy
`E (f s − f t)² ≤ C |log ‖s − t‖|^{−1−α}` for `s, t ∈ T` with `‖s − t‖ < η`, where `α > 0` and
`η > 0`. Then `f` has a modification on `T` with measurable coordinates whose paths are bounded
on `T` and uniformly continuous on `T` for the norm, in particular continuous on `T`. The field
need not be centred. -/
theorem exists_continuous_modification_of_logModulus (hf : IsGaussianProcess (fun t : T ↦ f t) P)
    (hT : Bornology.IsBounded T) (hα : 0 < α) (hη : 0 < η)
    (hmod : ∀ s ∈ T, ∀ t ∈ T, dist s t < η →
      ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤ C * |Real.log (dist s t)| ^ (-1 - α)) :
    ∃ f' : E → Ω → ℝ, (∀ t, Measurable (f' t)) ∧ (∀ t ∈ T, f' t =ᵐ[P] f t) ∧
      ∀ ω, (∃ M, ∀ t ∈ T, |f' t ω| ≤ M) ∧ UniformContinuousOn (fun t ↦ f' t ω) T := by
  classical
  -- The modification of the field indexed by `T`, from continuity under finite entropy.
  obtain ⟨g, hgm, hgae, hg⟩ := hf.exists_continuous_modification_of_entropyIntegral
    (hf.isSecondOrderField.entropyIntegral_canonicalDiam_div_two_lt_top_of_logModulus hT hα hη
      hmod)
  -- Extended by `0` off `T`.
  refine ⟨fun t ω ↦ if ht : t ∈ T then g ⟨t, ht⟩ ω else 0, fun t ↦ ?_, fun t ht ↦ ?_,
    fun ω ↦ ⟨?_, ?_⟩⟩
  · by_cases ht : t ∈ T
    · simpa only [dite_eq_left ht] using hgm ⟨t, ht⟩
    · simpa only [dite_eq_right ht] using measurable_const
  · simpa only [dite_eq_left ht] using hgae ⟨t, ht⟩
  · obtain ⟨M, hM⟩ := (hg ω).1
    exact ⟨M, fun t ht ↦ by simpa only [dite_eq_left ht] using hM ⟨t, ht⟩⟩
  -- Points of `T` close in norm are close for the canonical pseudometric, where the paths of
  -- `g` are uniformly continuous.
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hgδ⟩ := (hg ω).2 ε hε
  refine ⟨min (min η 1 / 2) (Real.exp (-(max C 1 / (δ / 2) ^ 2) ^ (1 + α)⁻¹)),
    lt_min (by positivity) (Real.exp_pos _), fun s hs t ht hst ↦ ?_⟩
  have hd : canonicalDist (fun t : T ↦ f t) P ⟨s, hs⟩ ⟨t, ht⟩ < δ := by
    rw [canonicalDist_comp]
    exact (canonicalDist_le_of_logModulus (by linarith) hη hmod (half_pos hδ) hs ht
      hst.le).trans_lt (half_lt_self hδ)
  simpa only [dite_eq_left hs, dite_eq_left ht, Real.dist_eq] using hgδ _ _ hd

end LogModulus

end ProbabilityTheory.IsGaussianProcess
