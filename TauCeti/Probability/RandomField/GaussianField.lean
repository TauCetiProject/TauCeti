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
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess

/-!
# Second-order fields and Gaussian fields with given mean and covariance

A real random field indexed by a set `T` is a family `Z : T → Ω → ℝ` of random variables on one
probability space. It is a second-order field when every `Z t` is square integrable; its
covariance kernel `(s, t) ↦ cov[Z s, Z t; P]` is then positive semidefinite, in Mathlib's sense
for the infinite matrix `Matrix.of C` (finitely supported coefficient vectors). Conversely every
mean function and every positive semidefinite kernel are the mean and covariance of a Gaussian
field, realized as the coordinate process on `T → ℝ`, whose law is unique.

## Main definitions

* `TauCeti.IsSecondOrderField Z P`: every `Z t` is in `L²(P)`.

## Main results

* `TauCeti.posSemidef_covariance`: the covariance kernel of a second-order field is positive
  semidefinite.
* `ProbabilityTheory.IsGaussianProcess.isProjectiveLimit_map_multivariateGaussian`: the law on
  `T → ℝ` of a real Gaussian process is the projective limit of the multivariate Gaussian laws
  with its means and covariances.
* `TauCeti.exists_isGaussianProcess_coord`: for every `m : T → ℝ` and positive semidefinite
  `C : T → T → ℝ` there is a probability measure on `T → ℝ` under which the coordinate process
  is Gaussian with mean `m` and covariance `C`.
* `TauCeti.map_eq_of_isGaussianProcess`: two Gaussian fields with the same means and covariances
  have the same law on `T → ℝ`.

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

namespace ProbabilityTheory.IsGaussianProcess

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : T → Ω → ℝ}

/-- The law on `T → ℝ` of a real Gaussian process with almost everywhere measurable paths is the
projective limit of the multivariate Gaussian laws whose means and covariance matrices are those
of the process. -/
theorem isProjectiveLimit_map_multivariateGaussian [DecidableEq T]
    (hZm : AEMeasurable (fun ω t ↦ Z t ω) P) (hZ : IsGaussianProcess Z P) :
    IsProjectiveLimit (P.map fun ω t ↦ Z t ω) fun I : Finset T ↦
      (multivariateGaussian (WithLp.toLp 2 fun i : I ↦ P[Z i])
        (Matrix.of fun i j : I ↦ cov[Z i, Z j; P])).map (EuclideanSpace.equiv I ℝ) := by
  intro I
  beta_reduce
  have hR : AEMeasurable (fun ω ↦ WithLp.toLp 2 fun i : I ↦ Z i ω) P :=
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp_aemeasurable (hZ.hasGaussianLaw I).aemeasurable
  rw [← hZ.map_toLp_eq_multivariateGaussian (fun i : I ↦ (i : T)),
    AEMeasurable.map_map_of_aemeasurable (EuclideanSpace.equiv I ℝ).continuous.aemeasurable hR,
    AEMeasurable.map_map_of_aemeasurable I.measurable_restrict.aemeasurable hZm]
  rfl

end ProbabilityTheory.IsGaussianProcess

namespace TauCeti

variable {Ω T : Type*} [MeasurableSpace Ω]

/-- A **second-order field**: every `Z t` is square integrable. -/
@[expose] def IsSecondOrderField (Z : T → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t, MemLp (Z t) 2 P

theorem isSecondOrderField_iff {Z : T → Ω → ℝ} {P : Measure Ω} :
    IsSecondOrderField Z P ↔ ∀ t, MemLp (Z t) 2 P := Iff.rfl

/-- **Covariance kernels are positive semidefinite**: the covariance kernel of a second-order
field is symmetric and positive semidefinite. -/
theorem posSemidef_covariance {P : Measure Ω} [IsFiniteMeasure P] {Z : T → Ω → ℝ}
    (hZ : IsSecondOrderField Z P) :
    (Matrix.of fun s t ↦ cov[Z s, Z t; P]).PosSemidef :=
  Matrix.posSemidef_iff_submatrix_finset.2 fun s ↦
    ProbabilityTheory.posSemidef_covariance fun i : s ↦ hZ i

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
  let family (I : Finset T) := (ν I).map (EuclideanSpace.equiv I ℝ)
  have (I : Finset T) : IsProbabilityMeasure (family I) := by
    dsimp only [family, ν]
    infer_instance
  have hprojective : IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) family := by
    intro I J hJI
    have hrestrict : MeasurePreserving (EuclideanSpace.restrict₂ hJI) (ν I) (ν J) :=
      measurePreserving_restrict₂_multivariateGaussian (hS I) hJI
    -- `Finset.restrict₂` after the coordinate equivalence is the coordinate equivalence after
    -- `EuclideanSpace.restrict₂`, by definition.
    have hcomp : Finset.restrict₂ (π := fun _ : T ↦ ℝ) hJI ∘ EuclideanSpace.equiv I ℝ =
        EuclideanSpace.equiv J ℝ ∘ EuclideanSpace.restrict₂ hJI := rfl
    simp only [family]
    have hI : Measurable (EuclideanSpace.equiv I ℝ) := WithLp.measurable_ofLp 2 _
    have hJ : Measurable (EuclideanSpace.equiv J ℝ) := WithLp.measurable_ofLp 2 _
    have hmeas : Measurable (Finset.restrict₂ (π := fun _ : T ↦ ℝ) hJI) :=
      Finset.measurable_restrict₂ hJI
    rw [Measure.map_map hmeas hI, hcomp,
      ← Measure.map_map hJ hrestrict.measurable,
      hrestrict.map_eq]
  let P := projectiveLimit (α := fun _ : T ↦ ℝ) family hprojective
  have hP : IsProjectiveLimit P family := isProjectiveLimit_projectiveLimit hprojective
  have hEucl (I : Finset T) : MeasurePreserving
      (fun ω : T → ℝ ↦ (EuclideanSpace.equiv I ℝ).symm (I.restrict ω)) P (ν I) :=
    (MeasurableEquiv.measurePreserving_symm (ν I) (MeasurableEquiv.toLp 2 (I → ℝ)).symm).comp
      ⟨I.measurable_restrict, hP I⟩
  refine ⟨P, inferInstance, ⟨fun I ↦ ⟨I.measurable_restrict.aemeasurable, ?_⟩⟩, fun t ↦ ?_,
    fun s t ↦ ?_⟩
  · rw [hP I]
    exact isGaussian_map_equiv (EuclideanSpace.equiv I ℝ)
  · let i : ({t} : Finset T) := ⟨t, Finset.mem_singleton_self t⟩
    have heval := (measurePreserving_eval_multivariateGaussian (hS {t}) (i := i)).comp (hEucl {t})
    rw [(⟨heval.measurable.aemeasurable, heval.map_eq⟩ : HasLaw (fun ω : T → ℝ ↦ ω t) _ P)
      |>.integral_eq, integral_id_gaussianReal]
    rfl
  · let I : Finset T := {s, t}
    let i : I := ⟨s, Finset.mem_insert_self s {t}⟩
    let j : I := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩
    have hcov : cov[fun x : EuclideanSpace ℝ I ↦ x i, fun x : EuclideanSpace ℝ I ↦ x j; ν I] =
        S I i j :=
      covariance_eval_multivariateGaussian (μ := mean I) (hS I) i j
    rw [← (hEucl I).map_eq, covariance_map_fun (by fun_prop) (by fun_prop)
      (hEucl I).measurable.aemeasurable] at hcov
    exact hcov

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
