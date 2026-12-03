/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.RandomField.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian fields with given mean and covariance

A real random field indexed by a set `T` is a family `Z : T → Ω → ℝ` of random variables on one
probability space. It is a second-order field when every `Z t` is square integrable; its
covariance kernel `(s, t) ↦ cov[Z s, Z t; P]` is then positive semidefinite, in Mathlib's sense
for the infinite matrix `Matrix.of C` (finitely supported coefficient vectors). Conversely every
mean function and every positive semidefinite kernel are the mean and covariance of a Gaussian
field, realized as the coordinate process on `T → ℝ`. The law on `T → ℝ` of a Gaussian field
with an almost everywhere measurable path map is determined by its mean and covariance.

## Main results

* `ProbabilityTheory.IsGaussianProcess.isProjectiveLimit_map_multivariateGaussian`: the law on
  `T → ℝ` of a real Gaussian process with an almost everywhere measurable path map is the
  projective limit of the multivariate Gaussian laws with its means and covariances.
* `TauCeti.exists_isGaussianProcess_coord`: for every `m : T → ℝ` and positive semidefinite
  `C : T → T → ℝ` there is a probability measure on `T → ℝ` under which the coordinate process
  is Gaussian with mean `m` and covariance `C`.
* `TauCeti.map_eq_of_isGaussianProcess`: two Gaussian fields with almost everywhere measurable
  path maps and the same means and covariances have the same law on `T → ℝ`.

The second-order-field API is provided by `TauCeti.Probability.RandomField.Basic`.

The existence and uniqueness proofs are adapted from the file `MSSS/RandomFields/Basic.lean` of
`https://github.com/bjbraams/lean-MSSS`. Existence uses Mathlib's Kolmogorov extension theorem
for the projective family of multivariate Gaussian laws, as Mathlib does for Brownian motion.

## References

* M. N. M. van Lieshout, *Theory of Spatial Statistics*, CRC Press, 2019, Proposition 2.1.
* C. Gaetan, X. Guyon, *Spatial Statistics and Modeling*, Springer, 2010, Definition 1.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω]

/-- **Gaussian fields with given mean and covariance.** For every set `T`, mean `m` and positive
semidefinite kernel `C` there is a probability measure on `T → ℝ` under which the coordinate
process is Gaussian with mean `m` and covariance `C`. -/
theorem exists_isGaussianProcess_coord (m : T → ℝ) (C : T → T → ℝ)
    (hC : (Matrix.of C).PosSemidef) :
    ∃ P : Measure (T → ℝ), IsProbabilityMeasure P ∧
      IsGaussianProcess (fun t (ω : T → ℝ) ↦ ω t) P ∧
      (∀ t, ∫ ω, ω t ∂P = m t) ∧
      ∀ s t, cov[fun ω : T → ℝ ↦ ω s, fun ω ↦ ω t; P] = C s t := by
  classical
  let S (I : Finset T) : Matrix I I ℝ := (Matrix.of C).submatrix Subtype.val Subtype.val
  let mean (I : Finset T) : EuclideanSpace ℝ I := WithLp.toLp 2 (I.restrict m)
  have hS I : (S I).PosSemidef := hC.submatrix _
  let ν (I : Finset T) := multivariateGaussian (mean I) (S I)
  let family := TauCeti.Probability.gaussianProjectiveFamily m C
  have hprojective := TauCeti.Probability.isProjectiveMeasureFamily_gaussianProjectiveFamily m hC
  let P := projectiveLimit (α := fun _ : T ↦ ℝ) family hprojective
  have hP : IsProjectiveLimit P family := isProjectiveLimit_projectiveLimit hprojective
  have hEucl (I : Finset T) : MeasurePreserving
      (fun ω : T → ℝ ↦ (EuclideanSpace.equiv I ℝ).symm (I.restrict ω)) P (ν I) := by
    have h := MeasurableEquiv.measurePreserving_symm (ν I)
      (EuclideanSpace.equiv I ℝ).toHomeomorph.toMeasurableEquiv
    apply h.comp
    exact ⟨I.measurable_restrict, by
      simpa [family, TauCeti.Probability.gaussianProjectiveFamily_def, ν, mean, S] using hP I⟩
  refine ⟨P, inferInstance, ⟨fun I ↦ ⟨I.measurable_restrict.aemeasurable, ?_⟩⟩, fun t ↦ ?_,
    fun s t ↦ ?_⟩
  · rw [hP I]
    simp only [family, TauCeti.Probability.gaussianProjectiveFamily_def]
    exact isGaussian_map_equiv (EuclideanSpace.equiv I ℝ)
  · let i : ({t} : Finset T) := ⟨t, Finset.mem_singleton_self t⟩
    have heval := (measurePreserving_eval_multivariateGaussian (hS {t}) (i := i)).comp (hEucl {t})
    rw [(⟨heval.measurable.aemeasurable, heval.map_eq⟩ : HasLaw (fun ω : T → ℝ ↦ ω t) _ P)
      |>.integral_eq, integral_id_gaussianReal]
    simp [mean, i]
  · let I : Finset T := {s, t}
    let i : I := ⟨s, Finset.mem_insert_self s {t}⟩
    let j : I := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩
    have hcov : cov[fun x : EuclideanSpace ℝ I ↦ x i, fun x : EuclideanSpace ℝ I ↦ x j; ν I] =
        S I i j :=
      covariance_eval_multivariateGaussian (μ := mean I) (hS I) i j
    rw [← (hEucl I).map_eq, covariance_map_fun (by fun_prop) (by fun_prop)
      (hEucl I).measurable.aemeasurable] at hcov
    simpa [S, i, j, Function.comp_def] using hcov

/-- **The law of a Gaussian field is determined by its mean and covariance**: two real Gaussian
processes with almost everywhere measurable paths, the same means and the same covariances have
the same law on `T → ℝ`. -/
theorem map_eq_of_isGaussianProcess {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {Z : T → Ω → ℝ} {Z' : T → Ω' → ℝ}
    (hZm : AEMeasurable (fun ω t ↦ Z t ω) P) (hZm' : AEMeasurable (fun ω t ↦ Z' t ω) P')
    (hZ : IsGaussianProcess Z P) (hZ' : IsGaussianProcess Z' P')
    (hmean : ∀ t, P[Z t] = P'[Z' t]) (hcov : ∀ s t, cov[Z s, Z t; P] = cov[Z' s, Z' t; P']) :
    P.map (fun ω t ↦ Z t ω) = P'.map (fun ω t ↦ Z' t ω) := by
  classical
  have := hZ.isProbabilityMeasure
  refine (hZ.isProjectiveLimit_map_multivariateGaussian hZm).unique ?_
  simp_rw [hmean, hcov]
  exact hZ'.isProjectiveLimit_map_multivariateGaussian hZm'

end TauCeti
