/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.LocalEntropy
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.AdditiveEndomorphism
import TauCeti.Dynamics.TopologicalEntropy.ToralEndomorphism.Spectral
import TauCeti.InformationTheory.ConditionalLabelEntropy.ExtendedLog
import TauCeti.Order.CompleteLattice.Basic

/-!
# Measure entropy of toral endomorphisms

Let `A` be an integer matrix with `det A ≠ 0`, and let `s = ∑ log ‖λ‖` over the complex roots `λ` of
the characteristic polynomial of `A` with `1 < ‖λ‖`, counted with multiplicity. The toral
endomorphism of `A` has entropy `s` for the Haar measure `volume` of the torus
(`TauCeti.measureEntropy_toralEndomorphism`). This is also its topological entropy
(`TauCeti.coverEntropy_toralEndomorphism`), so `volume` is a measure of maximal entropy
(`TauCeti.isMeasureOfMaximalEntropy_volume_toralEndomorphism`).

The last statement holds for every continuous additive endomorphism of a compact seminormed
commutative group that preserves a Haar probability measure
(`AddMonoidHom.isMeasureOfMaximalEntropy`), and with the formula for the topological entropy it
gives the measure entropy. For every integer matrix, both local entropies of `volume` are equal to
`s` at every point of the torus
(`TauCeti.lowerLocalEntropy_toralEndomorphism`, `TauCeti.upperLocalEntropy_toralEndomorphism`).

## Main results

* `TauCeti.lowerLocalEntropy_toralEndomorphism`, `TauCeti.upperLocalEntropy_toralEndomorphism`.
* `TauCeti.measureEntropy_toralEndomorphism`.
* `TauCeti.isMeasureOfMaximalEntropy_volume_toralEndomorphism`.

## References

* R. Bowen, *Entropy for group endomorphisms and homogeneous spaces*, Trans. Amer. Math. Soc. 153
  (1971), 401–414.
* P. Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer,
  1982, §8.4.
-/

public section

namespace TauCeti

open Dynamics ExpGrowth Filter MeasureTheory Polynomial Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lower local entropy of toral endomorphisms.** At every point of the torus, the lower local
entropy of `volume` for the toral endomorphism of an integer matrix `A` is `∑ log ‖λ‖`, over the
complex characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem lowerLocalEntropy_toralEndomorphism (A : Matrix ι ι ℤ) (x : UnitAddTorus ι) :
    lowerLocalEntropy volume (toralEndomorphism A) x = ENNReal.ofReal
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_expGrowth_volume_bowenBall_toralEndomorphism A
  rw [lowerLocalEntropy_def]
  refine Antitone.biSup_gt_eq_of_eqOn_Ioc (fun _ _ hr ↦
    liminf_le_liminf (.of_forall fun n ↦ atomInformation_bowenBall_div_anti hr n)) hr₀
    fun r hr ↦ ?_
  beta_reduce
  rw [liminf_atomInformation_div_eq, (h x r hr.1 hr.2).2, ← EReal.coe_neg, neg_neg,
    EReal.real_coe_toENNReal]

/-- **Upper local entropy of toral endomorphisms.** At every point of the torus, the upper local
entropy of `volume` for the toral endomorphism of an integer matrix `A` is `∑ log ‖λ‖`, over the
complex characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem upperLocalEntropy_toralEndomorphism (A : Matrix ι ι ℤ) (x : UnitAddTorus ι) :
    upperLocalEntropy volume (toralEndomorphism A) x = ENNReal.ofReal
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  have h : (upperLocalEntropy volume (toralEndomorphism A) x : EReal) =
      coverEntropy (toralEndomorphism A) univ :=
    (toralEndomorphism A).toAddMonoidHom.upperLocalEntropy_eq_coverEntropy
      (toralEndomorphism A).continuous x
  rw [← EReal.toENNReal_coe (x := upperLocalEntropy _ _ _), h, coverEntropy_toralEndomorphism,
    EReal.real_coe_toENNReal]

/-- **Haar measure has maximal entropy.** For an integer matrix `A` with `det A ≠ 0`, `volume` is a
measure of maximal entropy for the toral endomorphism of `A`. -/
theorem isMeasureOfMaximalEntropy_volume_toralEndomorphism {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    IsMeasureOfMaximalEntropy (toralEndomorphism A) ⟨volume, inferInstance⟩ :=
  (toralEndomorphism A).toAddMonoidHom.isMeasureOfMaximalEntropy (toralEndomorphism A).continuous
    (measurePreserving_toralEndomorphism hA)

/-- **Measure entropy of toral endomorphisms.** For an integer matrix `A` with `det A ≠ 0`, the
entropy of the toral endomorphism of `A` for `volume` is `∑ log ‖λ‖`, over the complex
characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem measureEntropy_toralEndomorphism {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    measureEntropy volume (toralEndomorphism A) = ENNReal.ofReal
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  have h := (isMeasureOfMaximalEntropy_volume_toralEndomorphism hA).measureEntropy_eq
  rw [ProbabilityMeasure.coe_mk, coverEntropy_toralEndomorphism] at h
  rw [← EReal.toENNReal_coe (x := measureEntropy _ _), h, EReal.real_coe_toENNReal]

end TauCeti
