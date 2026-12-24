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
import TauCeti.Dynamics.Ergodic.MeasureEntropy.BrinKatok
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance
import TauCeti.Dynamics.TopologicalEntropy.ToralEndomorphism.Spectral
import TauCeti.InformationTheory.ConditionalLabelEntropy.ExtendedLog

/-!
# Measure entropy of toral endomorphisms

Let `A` be an integer matrix with `det A ≠ 0`, and let `s = ∑ log ‖λ‖` over the complex roots `λ` of
the characteristic polynomial of `A` with `1 < ‖λ‖`, counted with multiplicity. The toral
endomorphism of `A` has entropy `s` for the Haar measure `volume` of the torus
(`TauCeti.measureEntropy_toralEndomorphism`), and topological entropy `s`
(`TauCeti.coverEntropy_toralEndomorphism`). So `volume` is a measure of maximal entropy
(`TauCeti.isMeasureOfMaximalEntropy_volume_toralEndomorphism`).

All Bowen balls of the same radius and horizon are translates of the one at `0`. For small radii
its volume is that of the Bowen ball at `0` of the real matrix action, which decays at the
exponential rate `s`. So both local entropies of `volume` are equal to `s` at every point of the
torus, for every integer matrix (`TauCeti.lowerLocalEntropy_toralEndomorphism`,
`TauCeti.upperLocalEntropy_toralEndomorphism`). The Brin–Katok formula then gives the measure
entropy. The topological entropy is at most `s` by the same volume estimate, and at least the
measure entropy by Goodwyn's inequality.

## Main results

* `TauCeti.lowerLocalEntropy_toralEndomorphism`, `TauCeti.upperLocalEntropy_toralEndomorphism`.
* `TauCeti.measureEntropy_toralEndomorphism`, `TauCeti.coverEntropy_toralEndomorphism`.
* `TauCeti.isMeasureOfMaximalEntropy_volume_toralEndomorphism`.

## References

* M. Brin and A. Katok, *On local entropy*, Lecture Notes in Math. 1007 (1983), pp. 30–38.
-/

public section

namespace TauCeti

open Dynamics ExpGrowth Filter MeasureTheory Polynomial Set
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For all small radii, the volumes of the Bowen balls of a toral endomorphism about any point have
exponential lower and upper growth rate `-∑ log ‖λ‖`. -/
private theorem exists_forall_expGrowth_volume_bowenBall_toralEndomorphism (A : Matrix ι ι ℤ)
    (x : UnitAddTorus ι) :
    ∃ r₀ > 0, ∀ r > 0, r ≤ r₀ →
      expGrowthInf (fun n ↦ volume {y | ∀ k < n, dist ((toralEndomorphism A)^[k] x)
        ((toralEndomorphism A)^[k] y) < r}) =
          ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
            EReal) ∧
      expGrowthSup (fun n ↦ volume {y | ∀ k < n, dist ((toralEndomorphism A)^[k] x)
        ((toralEndomorphism A)^[k] y) < r}) =
          ((-(((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum : ℝ) :
            EReal) := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_volume_bowenBall_toralEndomorphism_eq_mulVec A
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  have heq : (fun n ↦ volume {y | ∀ k < n, dist ((toralEndomorphism A)^[k] x)
      ((toralEndomorphism A)^[k] y) < r}) =ᶠ[atTop] fun n ↦ volume ((dynEntourage
        (fun x : ι → ℝ ↦ (A.map (Int.castRingHom ℝ)).mulVec x)
        {p | dist p.1 p.2 < r} n).ball 0) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← h r hrr₀ n hn, ← ball_dynEntourage_eq_setOf_forall_dist_lt]
    exact Measure.measure_dynEntourage_dist_lt_ball volume
      (toralEndomorphism A).toAddMonoidHom r n x
  rw [expGrowthInf_congr heq, expGrowthSup_congr heq]
  exact ⟨expGrowthInf_volume_bowenBall_mulVec A hr, expGrowthSup_volume_bowenBall_mulVec A hr⟩

/-- The rate function `r ↦ R r` of the information of Bowen balls increases as `r` decreases, so its
supremum over `r > 0` is its value at small radii. -/
private theorem iSup_pos_eq_of_antitone {R : ℝ → ℝ≥0∞} (hR : Antitone R) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {c : ℝ≥0∞} (h : ∀ r > 0, r ≤ r₀ → R r = c) : ⨆ (r : ℝ) (_ : 0 < r), R r = c := by
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) (le_iSup₂_of_le r₀ hr₀ (h r₀ hr₀ le_rfl).ge)
  exact (hR (min_le_left r r₀)).trans_eq (h _ (lt_min hr hr₀) (min_le_right _ _))

/-- **Lower local entropy of toral endomorphisms.** At every point of the torus, the lower local
entropy of `volume` for the toral endomorphism of an integer matrix `A` is `∑ log ‖λ‖`, over the
complex characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem lowerLocalEntropy_toralEndomorphism (A : Matrix ι ι ℤ) (x : UnitAddTorus ι) :
    lowerLocalEntropy volume (toralEndomorphism A) x = ENNReal.ofReal
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_expGrowth_volume_bowenBall_toralEndomorphism A x
  rw [lowerLocalEntropy_def]
  refine iSup_pos_eq_of_antitone (fun _ _ hr ↦
    liminf_le_liminf (.of_forall fun n ↦ atomInformation_bowenBall_div_anti hr n)) hr₀
    fun r hr hrr₀ ↦ ?_
  rw [liminf_atomInformation_div_eq, (h r hr hrr₀).2, ← EReal.coe_neg, neg_neg,
    EReal.real_coe_toENNReal]

/-- **Upper local entropy of toral endomorphisms.** At every point of the torus, the upper local
entropy of `volume` for the toral endomorphism of an integer matrix `A` is `∑ log ‖λ‖`, over the
complex characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem upperLocalEntropy_toralEndomorphism (A : Matrix ι ι ℤ) (x : UnitAddTorus ι) :
    upperLocalEntropy volume (toralEndomorphism A) x = ENNReal.ofReal
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  obtain ⟨r₀, hr₀, h⟩ := exists_forall_expGrowth_volume_bowenBall_toralEndomorphism A x
  rw [upperLocalEntropy_def]
  refine iSup_pos_eq_of_antitone (fun _ _ hr ↦
    limsup_le_limsup (.of_forall fun n ↦ atomInformation_bowenBall_div_anti hr n)) hr₀
    fun r hr hrr₀ ↦ ?_
  rw [limsup_atomInformation_div_eq, (h r hr hrr₀).1, ← EReal.coe_neg, neg_neg,
    EReal.real_coe_toENNReal]

/-- **Measure entropy of toral endomorphisms.** For an integer matrix `A` with `det A ≠ 0`, the
entropy of the toral endomorphism of `A` for `volume` is `∑ log ‖λ‖`, over the complex
characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem measureEntropy_toralEndomorphism {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    measureEntropy volume (toralEndomorphism A) = ENNReal.ofReal
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  rw [← (measurePreserving_toralEndomorphism hA).lintegral_lowerLocalEntropy]
  simp only [lowerLocalEntropy_toralEndomorphism, lintegral_const, measure_univ, mul_one]

/-- The sum of `log ‖λ‖` over the characteristic roots of modulus greater than one is
nonnegative. -/
private theorem sum_log_norm_aroots_nonneg (A : Matrix ι ι ℤ) :
    0 ≤ (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum :=
  Multiset.sum_nonneg fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact Real.log_nonneg (Multiset.mem_filter.1 hz).2.le

/-- **Topological entropy of toral endomorphisms.** For an integer matrix `A` with `det A ≠ 0`, the
topological entropy of the toral endomorphism of `A` is `∑ log ‖λ‖`, over the complex
characteristic roots `λ` of `A` with `1 < ‖λ‖`, counted with multiplicity. -/
theorem coverEntropy_toralEndomorphism {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    coverEntropy (toralEndomorphism A) univ =
      (((A.charpoly.aroots ℂ).filter fun z ↦ 1 < ‖z‖).map fun z ↦ Real.log ‖z‖).sum := by
  refine le_antisymm (coverEntropy_toralEndomorphism_le_sum_log_norm_aroots A) ?_
  have h := measureEntropy_le_coverEntropy (measurePreserving_toralEndomorphism hA)
    (toralEndomorphism A).continuous
  rwa [measureEntropy_toralEndomorphism hA, EReal.coe_ennreal_ofReal,
    max_eq_left (sum_log_norm_aroots_nonneg A)] at h

/-- **Haar measure has maximal entropy.** For an integer matrix `A` with `det A ≠ 0`, `volume` is a
measure of maximal entropy for the toral endomorphism of `A`. -/
theorem isMeasureOfMaximalEntropy_volume_toralEndomorphism {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    IsMeasureOfMaximalEntropy (toralEndomorphism A) ⟨volume, inferInstance⟩ := by
  refine .of_mem_invariantProbabilities
    (mem_invariantProbabilities.2 (measurePreserving_toralEndomorphism hA)) ?_
  rw [ProbabilityMeasure.coe_mk, measureEntropy_toralEndomorphism hA, EReal.coe_ennreal_ofReal,
    max_eq_left (sum_log_norm_aroots_nonneg A), coverEntropy_toralEndomorphism hA]

end TauCeti
