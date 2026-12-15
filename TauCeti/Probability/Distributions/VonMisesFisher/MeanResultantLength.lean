/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.VonMisesFisher.Moments
import TauCeti.Probability.Distributions.VonMisesFisher.Support
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Probability.Moments.Tilted
import Mathlib.Topology.Order.IntermediateValue

/-!
# The mean resultant length of the von Mises–Fisher law

On the unit sphere of a `d`-dimensional real inner product space, `d ≥ 2`, the von Mises–Fisher
law with mean direction `m` and concentration `κ ≥ 0` has mean `A_d(κ) • m`, where
`A_d(κ) = I_{d/2}(κ) / I_{d/2-1}(κ)` is a ratio of modified Bessel functions of the first kind.
This file defines `A_d` as `TauCeti.Probability.vmfMeanResultantLength d` and proves that it is a
strictly increasing continuous function on `[0, ∞)` that maps `[0, ∞)` onto `[0, 1)`, with
`A_d(0) = 0` and `A_d(κ) → 1` as `κ → ∞`. These facts make the concentration of a von
Mises–Fisher law a function of its mean resultant length, which is what the likelihood equation
`A_d(κ̂) = ‖x₁ + ⋯ + xₙ‖ / n` of the concentration requires.

The proof does not use Bessel function asymptotics. Let `σ` be the uniform law on the sphere and
`c(t) = log ∫ exp (t ⟪m, x⟫) dσ(x)` the cumulant generating function of the observable `⟪m, ·⟫`.
Tilting `σ` by `t ⟪m, ·⟫` gives the von Mises–Fisher law with natural parameter `t • m`, so `c'`
is the mean of `⟪m, ·⟫` under that law and `c''` is its variance. Hence `c' = A_d` on `[0, ∞)`,
and `c'` is strictly increasing because a continuous observable that is not constant has positive
variance under a law of full support. The value `c'(t) ≤ 1` comes from `⟪m, x⟫ ≤ 1`, and the
limit `c'(t) → 1` from the mean value theorem `c(t) ≤ t c'(t)` together with the Chernoff lower
bound `c(t) ≥ log σ {⟪m, ·⟫ ≥ 1 - δ} + t (1 - δ)`, valid for each `δ > 0`.

## Main definitions and results

* `TauCeti.Probability.vmfMeanResultantLength`: the ratio `A_d = I_{d/2} / I_{d/2-1}`.
* `TauCeti.Probability.integral_coe_vonMisesFisherMeasure_of_nonneg`: for every `κ ≥ 0` the von
  Mises–Fisher law with mean direction `m` has mean `A_d(κ) • m`.
* `TauCeti.Probability.deriv_cgf_inner_uniformSphereMeasure`: `A_d` is the derivative of the
  cumulant generating function of `⟪m, ·⟫` under the uniform sphere law on `[0, ∞)`.
* `TauCeti.Probability.strictMonoOn_vmfMeanResultantLength`: `A_d` is strictly increasing on
  `[0, ∞)`.
* `TauCeti.Probability.tendsto_vmfMeanResultantLength_atTop`: `A_d(κ) → 1` as `κ → ∞`.
* `TauCeti.Probability.image_vmfMeanResultantLength_Ici`: `A_d` maps `[0, ∞)` onto `[0, 1)`.

## References

* K. V. Mardia, P. E. Jupp, *Directional Statistics*, Wiley (2000), where `A_p` is the mean
  resultant length of the von Mises–Fisher distribution.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set Filter
open scoped RealInnerProductSpace Topology

namespace TauCeti.Probability

/-- The mean resultant length `A_d(κ) = I_{d/2}(κ) / I_{d/2-1}(κ)` of the von Mises–Fisher law of
concentration `κ` on the sphere of a `d`-dimensional space. -/
def vmfMeanResultantLength (d : ℕ) (κ : ℝ) : ℝ :=
  besselI ((d : ℝ) / 2) κ / besselI ((d : ℝ) / 2 - 1) κ

/-- The mean resultant length is the ratio of the modified Bessel functions of orders `d / 2` and
`d / 2 - 1`. -/
theorem vmfMeanResultantLength_def (d : ℕ) (κ : ℝ) :
    vmfMeanResultantLength d κ = besselI ((d : ℝ) / 2) κ / besselI ((d : ℝ) / 2 - 1) κ := (rfl)

/-- At zero concentration the mean resultant length vanishes, as for the uniform law. -/
@[simp]
theorem vmfMeanResultantLength_zero (d : ℕ) : vmfMeanResultantLength d 0 = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [vmfMeanResultantLength_def, besselI_zero]
  · simp [vmfMeanResultantLength_def, besselI_zero, hd]

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension `d ≥ 2`, the von Mises–Fisher law with mean direction `m` and concentration
`κ ≥ 0` has mean `A_d(κ) • m`. -/
theorem integral_coe_vonMisesFisherMeasure_of_nonneg (hd : 2 ≤ Module.finrank ℝ E)
    (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ x : sphere (0 : E) 1, (x : E) ∂vonMisesFisherMeasure m κ =
      vmfMeanResultantLength (Module.finrank ℝ E) κ • (m : E) := by
  rcases hκ.eq_or_lt with rfl | hκ
  · rw [integral_coe_vonMisesFisherMeasure_zero, vmfMeanResultantLength_zero, zero_smul]
  · exact integral_coe_vonMisesFisherMeasure hd m hκ

/-- Every linear observable is exponentially integrable for the uniform sphere law. -/
private theorem integrableExpSet_inner_uniformSphereMeasure (θ : E) :
    integrableExpSet (fun x : sphere (0 : E) 1 ↦ ⟪θ, (x : E)⟫) (uniformSphereMeasure E) =
      univ := by
  simpa using integrableExpSet_inner_vonMisesFisherNaturalMeasure (0 : E) θ

/-- Tilting the uniform sphere law by `t ⟪θ, ·⟫` gives the natural-parameter law at `t • θ`. -/
private theorem uniformSphereMeasure_tilted_mul_inner (θ : E) (t : ℝ) :
    (uniformSphereMeasure E).tilted (fun x : sphere (0 : E) 1 ↦ t * ⟪θ, (x : E)⟫) =
      vonMisesFisherNaturalMeasure (t • θ) := by
  simp [vonMisesFisherNaturalMeasure_def, real_inner_smul_left]

/-- The derivative of the cumulant generating function of `⟪θ, ·⟫` at `t` is the mean of
`⟪θ, ·⟫` under the natural-parameter law at `t • θ`. -/
private theorem deriv_cgf_inner_uniformSphereMeasure_eq_integral (θ : E) (t : ℝ) :
    deriv (cgf (fun x : sphere (0 : E) 1 ↦ ⟪θ, (x : E)⟫) (uniformSphereMeasure E)) t =
      ∫ x : sphere (0 : E) 1, ⟪θ, (x : E)⟫ ∂vonMisesFisherNaturalMeasure (t • θ) := by
  rw [← integral_tilted_mul_self (by simp [integrableExpSet_inner_uniformSphereMeasure]),
    uniformSphereMeasure_tilted_mul_inner]

/-- In dimension `d ≥ 2` and for `κ ≥ 0`, the mean resultant length `A_d(κ)` is the derivative at
`κ` of the cumulant generating function of `⟪m, ·⟫` under the uniform sphere law. -/
theorem deriv_cgf_inner_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    deriv (cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E)) κ =
      vmfMeanResultantLength (Module.finrank ℝ E) κ := by
  rw [deriv_cgf_inner_uniformSphereMeasure_eq_integral,
    integral_inner ((memLp_coe_vonMisesFisherNaturalMeasure _ 1).integrable le_rfl),
    ← vonMisesFisherMeasure_of_nonneg m hκ, integral_coe_vonMisesFisherMeasure_of_nonneg hd m hκ,
    real_inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp m.property]
  simp

/-- The second derivative of the cumulant generating function of `⟪m, ·⟫` under the uniform
sphere law is positive everywhere: it is the variance of the nonconstant observable `⟪m, ·⟫`
under a von Mises–Fisher law, which has full support. -/
theorem iteratedDeriv_two_cgf_inner_uniformSphereMeasure_pos (m : sphere (0 : E) 1) (t : ℝ) :
    0 < iteratedDeriv 2
      (cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E)) t := by
  have : Nontrivial E := ⟨⟨m, 0, ne_zero_of_mem_sphere one_ne_zero m⟩⟩
  rw [← variance_tilted_mul (by simp [integrableExpSet_inner_uniformSphereMeasure]),
    uniformSphereMeasure_tilted_mul_inner]
  refine (variance_nonneg _ _).lt_of_ne' fun h0 ↦ ?_
  set μ := vonMisesFisherNaturalMeasure (t • (m : E))
  set c := ∫ x : sphere (0 : E) 1, ⟪(m : E), (x : E)⟫ ∂μ
  have hnull : μ {x | ⟪(m : E), (x : E)⟫ ≠ c} = 0 :=
    ae_iff.1 (ae_eq_integral_of_variance_eq_zero
      (memLp_inner_vonMisesFisherNaturalMeasure _ _ 2) h0)
  have hm : ⟪(m : E), (m : E)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp m.property, one_pow]
  -- The observable takes the values `1` at `m` and `-1` at `-m`, so it differs from `c` at one
  -- of them, and the set where it does is open.
  obtain ⟨x, hx⟩ : ∃ x : sphere (0 : E) 1, ⟪(m : E), (x : E)⟫ ≠ c := by
    by_cases h : (1 : ℝ) = c
    · exact ⟨-m, by rw [coe_neg_sphere, inner_neg_right, hm, ← h]; norm_num⟩
    · exact ⟨m, by rwa [hm]⟩
  have hopen : IsOpen {x : sphere (0 : E) 1 | ⟪(m : E), (x : E)⟫ ≠ c} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  exact ((Measure.mem_support_iff_forall x).1 (by simp [μ]) _ (hopen.mem_nhds hx)).ne' hnull

/-- The derivative of the cumulant generating function of `⟪m, ·⟫` under the uniform sphere law
is strictly increasing on `ℝ`. -/
theorem strictMono_deriv_cgf_inner_uniformSphereMeasure (m : sphere (0 : E) 1) :
    StrictMono
      (deriv (cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E))) :=
  strictMono_of_deriv_pos fun t ↦ by
    simpa [iteratedDeriv_succ] using iteratedDeriv_two_cgf_inner_uniformSphereMeasure_pos m t

/-- The cumulant generating function of a linear observable under the uniform sphere law is
analytic on all of `ℝ`. -/
private theorem analyticOnNhd_cgf_inner_uniformSphereMeasure (θ : E) :
    AnalyticOnNhd ℝ (cgf (fun x : sphere (0 : E) 1 ↦ ⟪θ, (x : E)⟫) (uniformSphereMeasure E))
      univ := by
  simpa [integrableExpSet_inner_uniformSphereMeasure] using
    analyticOnNhd_cgf (X := fun x : sphere (0 : E) 1 ↦ ⟪θ, (x : E)⟫) (μ := uniformSphereMeasure E)

/-- The derivative of the cumulant generating function of `⟪m, ·⟫` is at most `1`. -/
private theorem deriv_cgf_inner_uniformSphereMeasure_le_one (m : sphere (0 : E) 1) (t : ℝ) :
    deriv (cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E)) t ≤
      1 := by
  have : Nontrivial E := ⟨⟨m, 0, ne_zero_of_mem_sphere one_ne_zero m⟩⟩
  rw [deriv_cgf_inner_uniformSphereMeasure_eq_integral]
  calc _ ≤ ∫ _x : sphere (0 : E) 1, (1 : ℝ) ∂vonMisesFisherNaturalMeasure (t • (m : E)) :=
        integral_mono ((memLp_inner_vonMisesFisherNaturalMeasure _ _ 1).integrable le_rfl)
          (integrable_const 1) fun x ↦ (real_inner_le_norm _ _).trans (by simp)
    _ = 1 := by simp

/-- Since the cumulant generating function `c` of `⟪m, ·⟫` vanishes at `0` and has an increasing
derivative, the mean value theorem gives `c t ≤ t c'(t)` for `t > 0`. -/
private theorem cgf_inner_uniformSphereMeasure_le_mul_deriv (m : sphere (0 : E) 1) {t : ℝ}
    (ht : 0 < t) :
    cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E) t ≤
      t * deriv (cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E))
        t := by
  have : Nontrivial E := ⟨⟨m, 0, ne_zero_of_mem_sphere one_ne_zero m⟩⟩
  have hdiff := (analyticOnNhd_cgf_inner_uniformSphereMeasure (m : E)).differentiableOn
  rw [differentiableOn_univ] at hdiff
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_deriv_eq_slope _ ht hdiff.continuous.continuousOn hdiff.differentiableOn
  have hmono := (strictMono_deriv_cgf_inner_uniformSphereMeasure m).monotone hξ.2.le
  rw [hslope, cgf_zero, sub_zero, sub_zero, div_le_iff₀ ht] at hmono
  linarith

/-- **Chernoff lower bound.** For `δ > 0` the cap `{⟪m, ·⟫ ≥ 1 - δ}` has positive uniform mass
`p`, and the cumulant generating function of `⟪m, ·⟫` is at least `log p + t (1 - δ)` at every
`t ≥ 0`. -/
private theorem exists_log_add_mul_le_cgf_inner_uniformSphereMeasure (m : sphere (0 : E) 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ p : ℝ, 0 < p ∧ ∀ t, 0 ≤ t →
      log p + t * (1 - δ) ≤
        cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E) t := by
  have : Nontrivial E := ⟨⟨m, 0, ne_zero_of_mem_sphere one_ne_zero m⟩⟩
  set X := fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫
  set σ := uniformSphereMeasure E
  -- The cap contains the open neighbourhood `{⟪m, ·⟫ > 1 - δ}` of `m`, of positive mass since
  -- `σ` has full support.
  have hm : X m = 1 := by
    simp only [X, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp m.property, one_pow]
  have hopen : IsOpen {x : sphere (0 : E) 1 | 1 - δ < X x} :=
    isOpen_lt continuous_const (by fun_prop)
  have hpos : 0 < σ {x | 1 - δ < X x} :=
    (Measure.mem_support_iff_forall m).1 (by simp [σ]) _
      (hopen.mem_nhds (by simp only [Set.mem_ofPred_eq, hm]; linarith))
  have hp : 0 < σ.real {x | 1 - δ ≤ X x} :=
    ENNReal.toReal_pos (hpos.trans_le (measure_mono fun x (hx : 1 - δ < X x) ↦ hx.le)).ne'
      (measure_ne_top _ _)
  refine ⟨_, hp, fun t ht ↦ ?_⟩
  have hch : σ.real {x | 1 - δ ≤ X x} * exp (t * (1 - δ)) ≤ mgf X σ t :=
    calc _ ≤ exp (-t * (1 - δ)) * mgf X σ t * exp (t * (1 - δ)) :=
          mul_le_mul_of_nonneg_right (measure_ge_le_exp_mul_mgf (1 - δ) ht
            (integrable_of_mem_integrableExpSet (by
              simp [X, σ, integrableExpSet_inner_uniformSphereMeasure]))) (exp_pos _).le
      _ = mgf X σ t := by
          rw [mul_right_comm, ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]
  calc _ = log (σ.real {x | 1 - δ ≤ X x} * exp (t * (1 - δ))) := by
          rw [log_mul hp.ne' (exp_pos _).ne', log_exp]
    _ ≤ cgf X σ t := log_le_log (by positivity) hch

/-- The derivative of the cumulant generating function of `⟪m, ·⟫` under the uniform sphere law
tends to `1` at infinity. -/
theorem tendsto_deriv_cgf_inner_uniformSphereMeasure_atTop (m : sphere (0 : E) 1) :
    Tendsto
      (deriv (cgf (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) (uniformSphereMeasure E)))
      atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun t ↦
    (deriv_cgf_inner_uniformSphereMeasure_le_one m t).trans_lt hb⟩
  -- With `δ = (1 - a) / 2`: `t c'(t) ≥ c t ≥ log p + t (1 - δ) > t (1 - 2 δ) = t a` for large `t`.
  have hδ : 0 < (1 - a) / 2 := by linarith
  obtain ⟨p, -, hp⟩ := exists_log_add_mul_le_cgf_inner_uniformSphereMeasure m hδ
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-log p / ((1 - a) / 2))] with t ht htp
  rw [div_lt_iff₀ hδ] at htp
  refine lt_of_mul_lt_mul_left ?_ ht.le
  linarith [hp t ht.le, cgf_inner_uniformSphereMeasure_le_mul_deriv m ht]

end Sphere

/-- The properties of `A_d` are read off a derivative of a cumulant generating function, through
a model sphere of dimension `d`. -/
private theorem exists_eqOn_vmfMeanResultantLength {d : ℕ} (hd : 2 ≤ d) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Continuous f ∧ Tendsto f atTop (𝓝 1) ∧
      EqOn (vmfMeanResultantLength d) f (Ici 0) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let m : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
  refine ⟨_, strictMono_deriv_cgf_inner_uniformSphereMeasure m,
    continuousOn_univ.1 (analyticOnNhd_cgf_inner_uniformSphereMeasure _).deriv.continuousOn,
    tendsto_deriv_cgf_inner_uniformSphereMeasure_atTop m, fun κ hκ ↦ ?_⟩
  rw [deriv_cgf_inner_uniformSphereMeasure (hE.symm ▸ hd) m hκ, hE]

variable {d : ℕ}

/-- In dimension `d ≥ 2`, the mean resultant length is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_vmfMeanResultantLength (hd : 2 ≤ d) :
    StrictMonoOn (vmfMeanResultantLength d) (Ici 0) := by
  obtain ⟨f, hf, -, -, heq⟩ := exists_eqOn_vmfMeanResultantLength hd
  exact (hf.strictMonoOn _).congr heq.symm

/-- In dimension `d ≥ 2`, the mean resultant length is continuous on `[0, ∞)`. -/
theorem continuousOn_vmfMeanResultantLength (hd : 2 ≤ d) :
    ContinuousOn (vmfMeanResultantLength d) (Ici 0) := by
  obtain ⟨f, -, hf, -, heq⟩ := exists_eqOn_vmfMeanResultantLength hd
  exact hf.continuousOn.congr heq

/-- In dimension `d ≥ 2`, the mean resultant length tends to `1` as the concentration tends to
infinity. -/
theorem tendsto_vmfMeanResultantLength_atTop (hd : 2 ≤ d) :
    Tendsto (vmfMeanResultantLength d) atTop (𝓝 1) := by
  obtain ⟨f, -, -, hf, heq⟩ := exists_eqOn_vmfMeanResultantLength hd
  exact hf.congr' ((eventually_ge_atTop 0).mono fun κ hκ ↦ (heq hκ).symm)

/-- In dimension `d ≥ 2`, the mean resultant length is less than `1` at every concentration
`κ ≥ 0`. -/
theorem vmfMeanResultantLength_lt_one (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 ≤ κ) :
    vmfMeanResultantLength d κ < 1 := by
  obtain ⟨f, hf, -, hlim, heq⟩ := exists_eqOn_vmfMeanResultantLength hd
  rw [heq hκ]
  exact (hf (lt_add_one κ)).trans_le (hf.monotone.ge_of_tendsto hlim _)

/-- In dimension `d ≥ 2`, the mean resultant length maps `[0, ∞)` onto `[0, 1)`. -/
theorem image_vmfMeanResultantLength_Ici (hd : 2 ≤ d) :
    vmfMeanResultantLength d '' Ici 0 = Ico 0 1 := by
  refine Subset.antisymm ?_ fun y ⟨hy0, hy1⟩ ↦ ?_
  · rintro _ ⟨κ, hκ, rfl⟩
    refine ⟨?_, vmfMeanResultantLength_lt_one hd hκ⟩
    simpa using (strictMonoOn_vmfMeanResultantLength hd).monotoneOn self_mem_Ici hκ hκ
  obtain ⟨K, hK, hK0⟩ := (((tendsto_vmfMeanResultantLength_atTop hd).eventually
    (lt_mem_nhds hy1)).and (eventually_ge_atTop 0)).exists
  obtain ⟨κ, hκ, rfl⟩ := intermediate_value_Icc hK0
    ((continuousOn_vmfMeanResultantLength hd).mono Icc_subset_Ici_self)
    ⟨by rwa [vmfMeanResultantLength_zero], hK.le⟩
  exact ⟨κ, hκ.1, rfl⟩

end TauCeti.Probability
