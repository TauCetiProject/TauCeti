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

## Main results

* `ProbabilityTheory.HasGaussianLaw.tilted`: a Gaussian vector remains Gaussian under the tilt by
  a jointly Gaussian real variable.
* `ProbabilityTheory.HasGaussianLaw.integral_tilted`,
  `ProbabilityTheory.HasGaussianLaw.variance_tilted`,
  `ProbabilityTheory.HasGaussianLaw.covariance_tilted`: the mean, the variance and the covariance of
  real Gaussian variables under such a tilt.
* `ProbabilityTheory.HasGaussianLaw.tilted_eq_withDensity`: the density of the tilt.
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

namespace HasGaussianLaw

/-- **Exponential tilting preserves Gaussian vectors.** If `(X, ψ)` is jointly Gaussian under `P`,
then `X` is Gaussian under the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem tilted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : Ω → E} {ψ : Ω → ℝ} (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    HasGaussianLaw X (P.tilted ψ) := by
  have hX : AEMeasurable X (P.tilted ψ) :=
    h.fst.aemeasurable.mono_ac (tilted_absolutelyContinuous P ψ)
  refine ⟨hX, ⟨fun L ↦ ?_⟩⟩
  -- Every continuous linear form of `X` is jointly Gaussian with `ψ`.
  have hL : HasGaussianLaw (L ∘ X) (P.tilted ψ) :=
    (h.map_fun ((L.comp (.fst ℝ E ℝ)).prod (.snd ℝ E ℝ))).hasLaw_tilted.hasGaussianLaw
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX, hL.map_eq_gaussianReal,
    integral_map hX (by fun_prop), variance_map (by fun_prop) hX]
  rfl

variable {X Y ψ : Ω → ℝ}

/-- If `(X, ψ)` is jointly Gaussian under `P`, then `X` has mean `E X + cov(X, ψ)` under the
probability measure with density `exp ψ / E[exp ψ]`. -/
theorem integral_tilted (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    (P.tilted ψ)[X] = P[X] + cov[X, ψ; P] := by
  rw [h.hasLaw_tilted.integral_eq, integral_id_gaussianReal]

/-- If `(X, ψ)` is jointly Gaussian under `P`, then `X` has the same variance under `P` and under
the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem variance_tilted (h : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P) :
    Var[X; P.tilted ψ] = Var[X; P] := by
  rw [h.hasLaw_tilted.variance_eq, variance_id_gaussianReal, coe_toNNReal _ (variance_nonneg X P)]

/-- If `((X, Y), ψ)` is jointly Gaussian under `P`, then `X` and `Y` have the same covariance under
`P` and under the probability measure with density `exp ψ / E[exp ψ]`. -/
theorem covariance_tilted (h : HasGaussianLaw (fun ω ↦ ((X ω, Y ω), ψ ω)) P) :
    cov[X, Y; P.tilted ψ] = cov[X, Y; P] := by
  have := h.isProbabilityMeasure
  have := h.tilted.isProbabilityMeasure
  have hL (L : ℝ × ℝ →L[ℝ] ℝ) : HasGaussianLaw (fun ω ↦ (L (X ω, Y ω), ψ ω)) P :=
    h.map_fun ((L.comp (.fst ℝ (ℝ × ℝ) ℝ)).prod (.snd ℝ (ℝ × ℝ) ℝ))
  have hX : HasGaussianLaw (fun ω ↦ (X ω, ψ ω)) P := hL (.fst ℝ ℝ ℝ)
  have hY : HasGaussianLaw (fun ω ↦ (Y ω, ψ ω)) P := hL (.snd ℝ ℝ ℝ)
  have hXY : HasGaussianLaw (fun ω ↦ ((X + Y) ω, ψ ω)) P := hL (.fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ)
  -- The covariance is a combination of the variances of `X`, `Y` and `X + Y`.
  have h₁ := variance_add hX.tilted.memLp_two hY.tilted.memLp_two
  have h₂ := variance_add hX.fst.memLp_two hY.fst.memLp_two
  rw [hXY.variance_tilted, hX.variance_tilted, hY.variance_tilted] at h₁
  linarith

/-- For a real Gaussian variable `ψ`, the tilt of `P` by `ψ` has density
`exp ψ / exp (E ψ + Var ψ / 2)` with respect to `P`. -/
theorem tilted_eq_withDensity (h : HasGaussianLaw ψ P) :
    P.tilted ψ = P.withDensity fun ω ↦
      ENNReal.ofReal (exp (ψ ω) / exp (P[ψ] + Var[ψ; P] / 2)) := by
  rw [Measure.tilted, h.integral_exp]

end HasGaussianLaw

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
  let J := insert t₀ I
  exact (hX.hasGaussianLaw J).map_fun
    ((ContinuousLinearMap.pi fun i : I ↦
      .proj (R := ℝ) (φ := fun _ : J ↦ ℝ) ⟨i, Finset.mem_insert_of_mem i.property⟩).prod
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
