/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Quantile
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convex.Measure
import TauCeti.Probability.Cdf.InfDist
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Ehrhard.Functional
import TauCeti.Probability.Distributions.Gaussian.NullSets
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Gaussian.ShiftInequality

/-!
# Ehrhard's inequality for convex sets

Let `γ` be the standard Gaussian law on a finite-dimensional real inner product space, and let `Φ`
be the distribution function of the standard Gaussian law on the line. For convex sets `A` and `B`
and `0 ≤ θ ≤ 1`, Ehrhard's inequality states that

`Φ⁻¹(γ(θ A + (1 - θ) B)) ≥ θ Φ⁻¹(γ(A)) + (1 - θ) Φ⁻¹(γ(B))`.

It is the analogue for the Gaussian measure of the Brunn–Minkowski inequality for the volume, and
it is sharp: there is equality when `A` and `B` are parallel half-spaces with the same outer
normal. `TauCeti.Probability.ehrhard_inequality_convex` states it without quantiles: if
`Φ(a) ≤ γ(A)` and `Φ(b) ≤ γ(B)`, then `Φ(θ a + (1 - θ) b) ≤ γ(θ A + (1 - θ) B)`. This form also
covers sets of full measure.

The proof applies the functional inequality `TauCeti.Probability.ehrhard_inequality_lipschitz` to
the functions `x ↦ n - n² dist(x, s)`, `x ↦ n - n² dist(x, t)` and
`x ↦ n - n² dist(x, θ s + (1 - θ) t)`, for compact sets `s ⊆ A` and `t ⊆ B` that nearly exhaust the
measure. The averages of `Φ` along these functions converge to the measures of the three compact
sets. Convexity of `A` and `B` only enters through their null measurability, which provides `s`
and `t`.

## Main results

* `TauCeti.Probability.ehrhard_inequality_convex`: Ehrhard's inequality in terms of `Φ`.
* `TauCeti.Probability.ehrhard_inequality_convex_quantile`: the same inequality in
  terms of the quantile function `Φ⁻¹`.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), 281–301,
  Théorème 3.2.
* C. Borell, *The Ehrhard inequality*, C. R. Math. Acad. Sci. Paris 337 (2003), 663–666, for the
  method of proof.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Pointwise Topology

namespace TauCeti.Probability

/-- The function `x ↦ n - n² dist(x, s)` is Lipschitz. -/
private theorem lipschitzWith_sub_mul_infDist {X : Type*} [PseudoMetricSpace X] (n : ℕ)
    (s : Set X) : LipschitzWith (n ^ 2) fun x ↦ (n : ℝ) - n ^ 2 * Metric.infDist x s := by
  refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
  have h := (Metric.lipschitz_infDist_pt s).le_add_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm] at h
  push_cast
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℝ))]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The distance to a Minkowski combination of two nonempty compact sets is at most the
combination of the distances. -/
private theorem infDist_smul_add_smul_le {s t : Set E} (hs : IsCompact s) (ht : IsCompact t)
    (hs' : s.Nonempty) (ht' : t.Nonempty) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : E) :
    Metric.infDist (a • x + b • y) (a • s + b • t) ≤
      a * Metric.infDist x s + b * Metric.infDist y t := by
  obtain ⟨u, hu, hxu⟩ := hs.exists_infDist_eq_dist hs' x
  obtain ⟨v, hv, hyv⟩ := ht.exists_infDist_eq_dist ht' y
  rw [hxu, hyv]
  have hmem : a • u + b • v ∈ a • s + b • t :=
    Set.add_mem_add (smul_mem_smul_set hu) (smul_mem_smul_set hv)
  refine (Metric.infDist_le_dist_of_mem hmem).trans ((dist_add_add_le _ _ _ _).trans_eq ?_)
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The step from functions to sets: the inequality for compact sets, from the functional
inequality for the functions `x ↦ n - n² dist(x, s)`. -/
private theorem cdf_le_measureReal_of_isCompact {s t : Set E} (hs : IsCompact s)
    (ht : IsCompact t) {θ a b : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : cdf (gaussianReal 0 1) a < (stdGaussian E).real s)
    (hb : cdf (gaussianReal 0 1) b < (stdGaussian E).real t) :
    cdf (gaussianReal 0 1) (θ * a + (1 - θ) * b) ≤
      (stdGaussian E).real (θ • s + (1 - θ) • t) := by
  have hne {u : Set E} {c : ℝ} (hc : cdf (gaussianReal 0 1) c < (stdGaussian E).real u) :
      u.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, measureReal_empty] at hc
    exact hc.not_ge (cdf_nonneg _ _)
  let I (u : Set E) (n : ℕ) : ℝ :=
    ∫ x, cdf (gaussianReal 0 1) (n - n ^ 2 * Metric.infDist x u) ∂stdGaussian E
  have hI (u : Set E) (n : ℕ) : I u n ∈ Ioo 0 1 :=
    integral_cdf_gaussianReal_mem_Ioo (by fun_prop) 0 one_ne_zero
  have hlim {u : Set E} (hu : IsCompact u) (hu' : u.Nonempty) :
      Tendsto (I u) atTop (𝓝 ((stdGaussian E).real u)) := by
    simpa only [hu.isClosed.closure_eq] using
      tendsto_integral_cdf_sub_mul_infDist (gaussianReal 0 1) (stdGaussian E) hu'
  refine ge_of_tendsto (hlim ((hs.smul θ).add (ht.smul (1 - θ)))
    ((hne ha).smul_set.add (hne hb).smul_set)) ?_
  filter_upwards [(hlim hs (hne ha)).eventually_const_lt ha,
    (hlim ht (hne hb)).eventually_const_lt hb] with n hna hnb
  have h := ehrhard_inequality_lipschitz (lipschitzWith_sub_mul_infDist n s)
    (lipschitzWith_sub_mul_infDist n t) (lipschitzWith_sub_mul_infDist n (θ • s + (1 - θ) • t))
    hθ₀ hθ₁ fun x y ↦ by
      have := infDist_smul_add_smul_le hs ht (hne ha) (hne hb) hθ₀ (sub_nonneg.2 hθ₁) x y
      linarith [mul_le_mul_of_nonneg_left this (sq_nonneg (n : ℝ))]
  rw [← cdf_quantile_gaussianReal 0 one_ne_zero (hI _ n)]
  refine monotone_cdf _ (le_trans ?_ h)
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((Measure.lt_quantile_iff _ (hI s n).1 (hI s n).2).2 hna).le hθ₀)
    (mul_le_mul_of_nonneg_left ((Measure.lt_quantile_iff _ (hI t n).1 (hI t n).2).2 hnb).le
      (sub_nonneg.2 hθ₁))

/-- A convex set of Gaussian measure at least `Φ(a)` contains compact sets of measure exceeding
`Φ(a')`, for every `a' < a`. -/
private theorem exists_isCompact_cdf_lt {A : Set E} (hA : Convex ℝ A) {a a' : ℝ} (ha' : a' < a)
    (ha : ENNReal.ofReal (cdf (gaussianReal 0 1) a) ≤ stdGaussian E A) :
    ∃ s ⊆ A, IsCompact s ∧ cdf (gaussianReal 0 1) a' < (stdGaussian E).real s := by
  have hlt : ENNReal.ofReal (cdf (gaussianReal 0 1) a') < stdGaussian E A :=
    ((ENNReal.ofReal_lt_ofReal_iff (cdf_gaussianReal_pos 0 one_ne_zero a)).2
      (strictMono_cdf_gaussianReal 0 one_ne_zero ha')).trans_le ha
  obtain ⟨B, hBA, hB, hBae⟩ := ((hA.nullMeasurableSet volume).mono_ac
    stdGaussian_absolutelyContinuous_volume).exists_measurable_subset_ae_eq
  rw [← measure_congr hBae] at hlt
  obtain ⟨s, hsB, hs, hlts⟩ := hB.exists_lt_isCompact hlt
  exact ⟨s, hsB.trans hBA, hs, (ENNReal.ofReal_lt_iff_lt_toReal (cdf_nonneg _ _)
    (measure_ne_top _ _)).1 hlts⟩

/-- **Ehrhard's inequality for convex sets.** Let `γ` be the standard Gaussian law on a
finite-dimensional real inner product space and `Φ` the distribution function of the standard
Gaussian law on the line. If `A` and `B` are convex, `0 ≤ θ ≤ 1`, `Φ(a) ≤ γ(A)` and `Φ(b) ≤ γ(B)`,
then `Φ(θ a + (1 - θ) b) ≤ γ(θ A + (1 - θ) B)`. The sets need not be closed or open, and the
hypotheses force them to be nonempty. -/
theorem ehrhard_inequality_convex {A B : Set E} (hA : Convex ℝ A) (hB : Convex ℝ B) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {a b : ℝ}
    (ha : ENNReal.ofReal (cdf (gaussianReal 0 1) a) ≤ stdGaussian E A)
    (hb : ENNReal.ofReal (cdf (gaussianReal 0 1) b) ≤ stdGaussian E B) :
    ENNReal.ofReal (cdf (gaussianReal 0 1) (θ * a + (1 - θ) * b)) ≤
      stdGaussian E (θ • A + (1 - θ) • B) := by
  -- Lower both levels by `δ > 0`, pass to compact subsets, and let `δ → 0`.
  have hcont : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal
      (cdf (gaussianReal 0 1) (θ * (a - δ) + (1 - θ) * (b - δ)))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (cdf (gaussianReal 0 1) (θ * a + (1 - θ) * b)))) := by
    have hc : Continuous (cdf (gaussianReal 0 1)) :=
      continuous_iff_continuousAt.2 fun x ↦
        (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    have : Continuous fun δ : ℝ ↦ ENNReal.ofReal
        (cdf (gaussianReal 0 1) (θ * (a - δ) + (1 - θ) * (b - δ))) :=
      ENNReal.continuous_ofReal.comp (hc.comp (by fun_prop))
    exact (this.tendsto' 0 _ (by simp only [sub_zero])).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun δ hδ ↦ ?_)
  obtain ⟨s, hsA, hs, has⟩ := exists_isCompact_cdf_lt hA (sub_lt_self a hδ) ha
  obtain ⟨t, htB, ht, hbt⟩ := exists_isCompact_cdf_lt hB (sub_lt_self b hδ) hb
  calc ENNReal.ofReal (cdf (gaussianReal 0 1) (θ * (a - δ) + (1 - θ) * (b - δ)))
      ≤ ENNReal.ofReal ((stdGaussian E).real (θ • s + (1 - θ) • t)) :=
        ENNReal.ofReal_le_ofReal (cdf_le_measureReal_of_isCompact hs ht hθ₀ hθ₁ has hbt)
    _ = stdGaussian E (θ • s + (1 - θ) • t) := ofReal_measureReal
    _ ≤ stdGaussian E (θ • A + (1 - θ) • B) :=
        measure_mono (add_subset_add (smul_set_mono hsA) (smul_set_mono htB))

/-- **Ehrhard's inequality on the probit scale.** For convex sets `A` and `B` of Gaussian measure
strictly between `0` and `1`, and `0 ≤ θ ≤ 1` such that `θ A + (1 - θ) B` does not have full
measure, `θ Φ⁻¹(γ(A)) + (1 - θ) Φ⁻¹(γ(B)) ≤ Φ⁻¹(γ(θ A + (1 - θ) B))`. The last condition excludes
the level `1`, where `Φ⁻¹` takes a conventional finite value. -/
theorem ehrhard_inequality_convex_quantile {A B : Set E} (hA : Convex ℝ A)
    (hB : Convex ℝ B) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hA' : (stdGaussian E).real A ∈ Ioo 0 1) (hB' : (stdGaussian E).real B ∈ Ioo 0 1)
    (hAB : (stdGaussian E).real (θ • A + (1 - θ) • B) < 1) :
    θ * (gaussianReal 0 1).quantile ((stdGaussian E).real A) +
        (1 - θ) * (gaussianReal 0 1).quantile ((stdGaussian E).real B) ≤
      (gaussianReal 0 1).quantile ((stdGaussian E).real (θ • A + (1 - θ) • B)) := by
  have hq {C : Set E} (hC : (stdGaussian E).real C ∈ Ioo 0 1) :
      ENNReal.ofReal (cdf (gaussianReal 0 1)
        ((gaussianReal 0 1).quantile ((stdGaussian E).real C))) ≤ stdGaussian E C := by
    rw [cdf_quantile_gaussianReal 0 one_ne_zero hC, ofReal_measureReal]
  have h := ehrhard_inequality_convex hA hB hθ₀ hθ₁ (hq hA') (hq hB')
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)] at h
  set c := θ * (gaussianReal 0 1).quantile ((stdGaussian E).real A) +
    (1 - θ) * (gaussianReal 0 1).quantile ((stdGaussian E).real B)
  rw [← quantile_cdf_gaussianReal 0 one_ne_zero c]
  have hc := cdf_gaussianReal_pos 0 one_ne_zero c
  exact Measure.monotoneOn_quantile _ ⟨hc, cdf_gaussianReal_lt_one 0 one_ne_zero c⟩
    ⟨hc.trans_le h, hAB⟩ h

end TauCeti.Probability
