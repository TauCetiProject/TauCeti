/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Tilted
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Moments.Covariance.Sum
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.RandomField.IntegrableExp
import TauCeti.Topology.Algebra.Module.ExtendByZero

/-!
# Exponential tilting of Gaussian processes

Let `X` be a Gaussian process under `P` and let `ψ` be a real random variable that is jointly
Gaussian with the finite-dimensional marginals of `X`. Under the probability measure with density
`exp ψ / E[exp ψ]`, the process `X` is again Gaussian; for real values its mean is
`t ↦ E (X t) + cov(X t, ψ)` and its covariance is unchanged. In particular this holds for
`ψ = X t₀`, where the mean is shifted by the covariance function `cov(X ·, X t₀)`. Nothing is
assumed on the index set, the covariance may be degenerate, and the paths need not be measurable.

`ProbabilityTheory.HasGaussianLaw.hasLaw_tilted` is the case of one real variable, and
`TauCeti.IsGaussianFieldLaw.tilted` is the statement for Gaussian laws on a product space `D → ℝ`.
The statements for Gaussian vectors and real Gaussian variables, `HasGaussianLaw.tilted`,
`HasGaussianLaw.integral_tilted` and `HasGaussianLaw.covariance_tilted`, are in
`TauCeti/Probability/Distributions/Gaussian/Tilted.lean`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.tilted_of_prodMk`: a Gaussian process remains Gaussian under
  the tilt by a jointly Gaussian real variable.
* `ProbabilityTheory.IsGaussianProcess.tilted`,
  `ProbabilityTheory.IsGaussianProcess.integral_tilted`,
  `ProbabilityTheory.IsGaussianProcess.covariance_tilted`: the tilt by a value `X t₀` of the
  process.
* `ProbabilityTheory.IsGaussianProcess.summable_integral_abs_mul_tilted`: for a measure on the index
  set, tilted by the process itself, expected means of variables bounded in `L²` are finite.
* `ProbabilityTheory.isGaussianProcess_withDensity_exp`: the same statements for the explicit
  density.

## References

* J. Møller, A. R. Syversveen, R. P. Waagepetersen, *Log Gaussian Cox processes*, Scandinavian
  Journal of Statistics 25 (1998), 451–482, proof of Theorem 3, p. 459.
* S. Janson, *Gaussian Hilbert Spaces*, Cambridge Tracts in Mathematics 129, Cambridge University
  Press, 1997, Chapter XIV.
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace IsGaussianProcess

variable {T : Type*}

/-- **Exponential tilting preserves Gaussian processes.** If the finite-dimensional marginals of `X`
are jointly Gaussian with `ψ` under `P`, then `X` is a Gaussian process under the probability
measure with density `exp ψ / E[exp ψ]`. -/
theorem tilted_of_prodMk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : T → Ω → E} {ψ : Ω → ℝ}
    (h : ∀ I : Finset T, HasGaussianLaw (fun ω ↦ (I.restrict (X · ω), ψ ω)) P) :
    IsGaussianProcess X (P.tilted ψ) :=
  ⟨fun I ↦ (h I).tilted⟩

variable {X : T → Ω → ℝ}

/-- A real Gaussian process `X` remains Gaussian under the probability measure with density
`exp (X t₀) / E[exp (X t₀)]`. -/
theorem tilted (hX : IsGaussianProcess X P) (t₀ : T) : IsGaussianProcess X (P.tilted (X t₀)) := by
  classical
  refine tilted_of_prodMk fun I ↦ ?_
  simpa only [ContinuousLinearMap.prod_apply, Finset.restrict₂L_apply] using!
    (hX.hasGaussianLaw (insert t₀ I)).map_fun
      ((Finset.restrict₂L (M := fun _ : T ↦ ℝ) ℝ (Finset.subset_insert t₀ I)).prod
        (.proj ⟨t₀, Finset.mem_insert_self t₀ I⟩))

/-- **Exponential tilting shifts the mean of a Gaussian process by its covariance**: under the
probability measure with density `exp (X t₀) / E[exp (X t₀)]`, the mean of `X t` is
`E (X t) + cov(X t, X t₀)`. -/
theorem integral_tilted (hX : IsGaussianProcess X P) (t₀ t : T) :
    (P.tilted (X t₀))[X t] = P[X t] + cov[X t, X t₀; P] :=
  hX.hasGaussianLaw_prodMk.integral_tilted

/-- A real Gaussian process has the same covariance under `P` and under the probability measure with
density `exp (X t₀) / E[exp (X t₀)]`. -/
theorem covariance_tilted (hX : IsGaussianProcess X P) (t₀ s t : T) :
    cov[X s, X t; P.tilted (X t₀)] = cov[X s, X t; P] := by
  classical
  refine HasGaussianLaw.covariance_tilted ?_
  let J : Finset T := {s, t, t₀}
  let e (i : J) : (J → ℝ) →L[ℝ] ℝ := .proj i
  exact (hX.hasGaussianLaw J).map_fun
    (((e ⟨s, by simp [J]⟩).prod (e ⟨t, by simp [J]⟩)).prod (e ⟨t₀, by simp [J]⟩))

/-- Let `y` be a Gaussian process on a countable set `S` with variances at most `v`, and let the
`X s` be random variables with `E (X s)² ≤ c`. Then the expected mean of `|X s|` under the random
measure `μ.tilted y` on `S` is finite: its series over `s` converges. The variables `X s` and `y s`
need not be jointly Gaussian. Nothing is assumed on `μ`: if `∫ exp (E y s) dμ(s) = ∞`, then
`μ.tilted y` is almost surely zero. -/
theorem summable_integral_abs_mul_tilted {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {μ : Measure S} {y : S → Ω → ℝ} (hy : IsGaussianProcess y P)
    {X : S → Ω → ℝ} (hX : ∀ s, MemLp (X s) 2 P) {c v : ℝ} (hc : ∀ s, ∫ ω, X s ω ^ 2 ∂P ≤ c)
    (hv : ∀ s, Var[y s; P] ≤ v) :
    Summable fun s ↦ ∫ ω, |X s ω| * (μ.tilted (y · ω)).real {s} ∂P := by
  have := hy.isProbabilityMeasure
  have hyg (s : S) : HasGaussianLaw (y s) P := hy.hasGaussianLaw_eval s
  by_cases hμ : Integrable (fun s ↦ exp P[y s]) μ; swap
  · -- the tilted measures are almost surely zero
    have hdev (s : S) : ∫ ω, |y s ω - P[y s]| ∂P ≤ √v :=
      (TauCeti.integral_abs_sub_integral_le_sqrt_variance (hyg s).memLp_two).trans
        (sqrt_le_sqrt (hv s))
    have h0 := measure_eq_zero_iff_ae_notMem.1 (not_not.1
      (mt (integrable_exp_of_integral_abs_sub_le (fun s ↦ (hyg s).integrable) hdev) hμ))
    have h (s : S) : ∫ ω, |X s ω| * (μ.tilted (y · ω)).real {s} ∂P = 0 :=
      integral_eq_zero_of_ae (h0.mono fun ω hω ↦ by simp [tilted_of_not_integrable hω])
    simp [h, summable_zero]
  by_cases h0 : ∀ a, μ {a} = 0
  · have h (s : S) (ω : Ω) : (μ.tilted (y · ω)).real {s} = 0 := by
      rw [measureReal_def, tilted_absolutelyContinuous μ _ (h0 s), ENNReal.toReal_zero]
    simp [h, summable_zero]
  push Not at h0
  obtain ⟨a, ha⟩ := h0
  have hsum : Summable fun s ↦ μ.real {s} * exp (P[y s]) := by
    simpa [Real.norm_of_nonneg (exp_pos _).le] using summable_measureReal_mul_norm_of_integrable hμ
  refine (hsum.mul_right (√c * exp (-P[y a] + 4 * v) / μ.real {a})).of_nonneg_of_le
    (fun s ↦ integral_nonneg fun ω ↦ by positivity) fun s ↦ ?_
  have hD : HasGaussianLaw (fun ω ↦ y s ω - y a ω) P := hy.hasGaussianLaw_fun_sub
  have hDv : Var[fun ω ↦ y s ω - y a ω; P] ≤ 4 * v :=
    (TauCeti.variance_sub_le_two_mul_add (hyg s).memLp_two (hyg a).memLp_two).trans
      (by linarith [hv s, hv a])
  calc ∫ ω, |X s ω| * (μ.tilted (y · ω)).real {s} ∂P
      ≤ ∫ ω, μ.real {s} / μ.real {a} * (|X s ω| * exp (y s ω - y a ω)) ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun ω ↦ by positivity)
          (((hX s).abs.integrable_mul (hD.memLp_exp (p := 2) ENNReal.ofNat_ne_top)).const_mul _)
          (.of_forall fun ω ↦ ?_)
        simp only
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (Measure.measureReal_tilted_singleton_le ha _ s)
          (abs_nonneg _)
    _ ≤ μ.real {s} / μ.real {a} * (√c * exp (P[y s] - P[y a] + 4 * v)) := by
        rw [integral_const_mul]
        gcongr
        refine (hD.integral_abs_mul_exp_le (hX s)).trans ?_
        rw [integral_sub (hyg s).integrable (hyg a).integrable]
        gcongr
        exact hc s
    _ = _ := by rw [sub_eq_add_neg, add_assoc, exp_add]; ring

end IsGaussianProcess

/-- **Exponential tilting of a Gaussian process**: under the measure with density
`exp (X t₀) / exp (E (X t₀) + Var (X t₀) / 2)`, which is a probability measure, the process `X` is
Gaussian with mean `t ↦ E (X t) + cov(X t, X t₀)` and unchanged covariance. -/
theorem isGaussianProcess_withDensity_exp {T : Type*} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (t₀ : T) :
    let Q := P.withDensity fun ω ↦
      ENNReal.ofReal (exp (X t₀ ω) / exp (P[X t₀] + Var[X t₀; P] / 2))
    IsProbabilityMeasure Q ∧ IsGaussianProcess X Q ∧
      (∀ t, Q[X t] = P[X t] + cov[X t, X t₀; P]) ∧
      ∀ s t, cov[X s, X t; Q] = cov[X s, X t; P] := by
  rw [← (hX.hasGaussianLaw_eval t₀).tilted_eq_withDensity]
  exact ⟨(hX.tilted t₀).isProbabilityMeasure, hX.tilted t₀, hX.integral_tilted t₀,
    hX.covariance_tilted t₀⟩

end ProbabilityTheory
