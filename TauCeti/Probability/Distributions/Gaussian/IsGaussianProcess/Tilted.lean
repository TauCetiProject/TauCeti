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
import TauCeti.Probability.Distributions.Gaussian.Tilted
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
