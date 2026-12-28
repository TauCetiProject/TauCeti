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
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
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

* `TauCeti.exists_isGaussianProcess_coord`: for every `m : T → ℝ` and positive semidefinite
  `C : T → T → ℝ` there is a probability measure on `T → ℝ` under which the coordinate process
  is Gaussian with mean `m` and covariance `C`.
* `TauCeti.map_eq_of_isGaussianProcess`: two Gaussian fields with almost everywhere measurable
  path maps and the same means and covariances have the same law on `T → ℝ`.
* `TauCeti.map_eq_of_isGaussianProcess_of_inner`: the same for Gaussian processes with values in a
  finite-dimensional real inner-product space `E`, with the means of `⟪u, Z t⟫` and the covariances
  of `⟪u, Z s⟫` and `⟪v, Z t⟫` for all `u v : E` and all `s`, `t`.
* `ProbabilityTheory.IsGaussianProcess.isSecondOrderField`: a Gaussian field is a second-order
  field.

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
  let family := TauCeti.Probability.gaussianProjectiveFamily m C
  have hprojective := TauCeti.Probability.isProjectiveMeasureFamily_gaussianProjectiveFamily m hC
  let P := projectiveLimit (α := fun _ : T ↦ ℝ) family hprojective
  have hP : IsProjectiveLimit P family := isProjectiveLimit_projectiveLimit hprojective
  have hrestrict (I : Finset T) : MeasurePreserving I.restrict P (family I) :=
    ⟨I.measurable_restrict, hP I⟩
  refine ⟨P, inferInstance, ⟨fun I ↦ ⟨I.measurable_restrict.aemeasurable, ?_⟩⟩, fun t ↦ ?_,
    fun s t ↦ ?_⟩
  · rw [hP I]
    infer_instance
  · let i : ({t} : Finset T) := ⟨t, Finset.mem_singleton_self t⟩
    have hmean := (hrestrict {t}).hasLaw.integral_comp
      (measurable_pi_apply i).aestronglyMeasurable
    simpa [family, i, Finset.restrict_def] using hmean
  · let I : Finset T := {s, t}
    let i : I := ⟨s, Finset.mem_insert_self s {t}⟩
    let j : I := ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t)⟩
    have hcov := (hrestrict I).hasLaw.covariance_fun_comp
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
    rw [Probability.covariance_eval_gaussianProjectiveFamily m hC] at hcov
    simpa [i, j, Finset.restrict_def] using hcov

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

open scoped RealInnerProductSpace in
/-- **The law of a vector-valued Gaussian process is determined by its means and covariances**: let
`Z` and `Z'` be Gaussian processes with values in a finite-dimensional real inner-product space `E`
and with almost everywhere measurable paths. If, for all `u v : E` and all `s`, `t`, the mean of
`⟪u, Z t⟫` and the covariance of `⟪u, Z s⟫` and `⟪v, Z t⟫` are the same as for `Z'`, then `Z` and
`Z'` have the same law on `T → E`. -/
theorem map_eq_of_isGaussianProcess_of_inner {Ω' E : Type*} [MeasurableSpace Ω']
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {P : Measure Ω} {P' : Measure Ω'} {Z : T → Ω → E} {Z' : T → Ω' → E}
    (hZm : AEMeasurable (fun ω t ↦ Z t ω) P) (hZm' : AEMeasurable (fun ω t ↦ Z' t ω) P')
    (hZ : IsGaussianProcess Z P) (hZ' : IsGaussianProcess Z' P')
    (hmean : ∀ t u, ∫ ω, ⟪u, Z t ω⟫ ∂P = ∫ ω, ⟪u, Z' t ω⟫ ∂P')
    (hcov : ∀ s t u v, cov[fun ω ↦ ⟪u, Z s ω⟫, fun ω ↦ ⟪v, Z t ω⟫; P] =
      cov[fun ω ↦ ⟪u, Z' s ω⟫, fun ω ↦ ⟪v, Z' t ω⟫; P']) :
    P.map (fun ω t ↦ Z t ω) = P'.map (fun ω t ↦ Z' t ω) := by
  -- Pass to the coordinates in an orthonormal basis, which form a real Gaussian process.
  let b := stdOrthonormalBasis ℝ E
  let c : (T → E) → (Fin (Module.finrank ℝ E) × T → ℝ) := fun x p ↦ ⟪b p.1, x p.2⟫
  let g : (Fin (Module.finrank ℝ E) × T → ℝ) → T → E := fun z t ↦ ∑ j, z (j, t) • b j
  have hc : Measurable c := by fun_prop
  have hg : Measurable g := by fun_prop
  have hgc : g ∘ c = id := by ext x t; simp [g, c, b.sum_repr']
  have hcoord := map_eq_of_isGaussianProcess (hc.comp_aemeasurable hZm) (hc.comp_aemeasurable hZm')
    ((hZ.comp_right fun p : _ × T ↦ p.2).comp_left fun p ↦ innerSL ℝ (b p.1))
    ((hZ'.comp_right fun p : _ × T ↦ p.2).comp_left fun p ↦ innerSL ℝ (b p.1))
    (fun p ↦ hmean p.2 (b p.1)) (fun p q ↦ hcov p.2 q.2 (b p.1) (b q.1))
  -- The path is recovered from its coordinates by the measurable map `g`.
  have := congrArg (Measure.map g) hcoord
  rwa [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hc.comp_aemeasurable hZm),
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hc.comp_aemeasurable hZm'),
    ← Function.comp_assoc, ← Function.comp_assoc, hgc, Function.id_comp, Function.id_comp] at this

/-- A real Gaussian process is a second-order field: every coordinate is square integrable. -/
theorem _root_.ProbabilityTheory.IsGaussianProcess.isSecondOrderField {P : Measure Ω}
    {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P) : IsSecondOrderField Z P :=
  isSecondOrderField_iff.2 fun t ↦ (hZ.hasGaussianLaw_eval t).memLp_two

end TauCeti
