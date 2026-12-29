/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Filtered
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.PointProcess.Poisson.Covariance
import TauCeti.Probability.PointProcess.Poisson.Intensity

/-!
# Weighted moments of the centred counts of a Poisson random measure

Let `N` be a Poisson random measure on `ℝ≥0 × E` of intensity `Λ = ds ⊗ ν` relative to a filtration
`ℱ`. For a set `D` of finite intensity after a time `u`, the centred count `N(D) - Λ(D)` is
independent of `ℱ u`, so weighting by a random variable `c` known at the time `u` gives

* `∫ c (N(D) - Λ(D)) dP = 0`,
* `∫ c (N(D) - Λ(D)) (N(D') - Λ(D')) dP = (∫ c dP) Λ(D ∩ D')`.

In the second identity both sets lie after `u`, or, if `c` is bounded, only `D'` need do so: the
part of `D` up to the time `u` is then known at the time `u`, and the first identity shows that it
does not contribute.

## Main results

* `IsFilteredPoissonRandomMeasure.integral_mul_measureReal_sub`: the first identity.
* `IsFilteredPoissonRandomMeasure.integral_mul_measureReal_sub_mul_measureReal_sub_of_subset`: the
  second identity, for two sets after the time `u`.
* `IsFilteredPoissonRandomMeasure.integral_mul_measureReal_sub_mul_measureReal_sub`: the second
  identity, for a bounded weight and one of the sets after the time `u`.

## References

* J. Poisat, *Lecture notes on jump processes*, §5.1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × E)} {ν : Measure E}

namespace IsFilteredPoissonRandomMeasure

variable {u : ℝ≥0} {c : Ω → ℝ} {D D' : Set (ℝ≥0 × E)}

/-- **First moment.** Let `D` be a set of finite intensity `Λ(D)` after the time `u`, and let `c` be
a random variable known at the time `u`. Then `∫ c (N(D) - Λ(D)) dP = 0`. No integrability of `c` is
assumed: if `c` is not integrable, this is a statement about the Bochner integral only. -/
theorem integral_mul_measureReal_sub (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hc : Measurable[ℱ u] c) (hD : MeasurableSet D) (hDfin : nnvolume.prod ν D ≠ ∞)
    (hDu : D ⊆ Ioi u ×ˢ univ) :
    ∫ ω, c ω * ((N ω).real D - (nnvolume.prod ν).real D) ∂P = 0 := by
  have := hN.isProbabilityMeasure
  have hφ : Measurable fun μ : Measure (ℝ≥0 × E) ↦ μ.real D - (nnvolume.prod ν).real D :=
    (Measure.measurable_coe hD).ennreal_toReal.sub_const _
  have hind := hN.indepFun_comp_restrict_Ioi hc hφ
  simp only [measureReal_restrict_apply hD, inter_eq_left.2 hDu] at hind
  rw [hind.integral_fun_mul_eq_mul_integral (hc.mono (ℱ.le u) le_rfl).aestronglyMeasurable
    (hφ.comp hN.measurable).aestronglyMeasurable,
    integral_sub (hN.isPoissonRandomMeasure.memLp_two_measureReal hD hDfin
      |>.integrable one_le_two) (integrable_const _),
    hN.isPoissonRandomMeasure.integral_measureReal hD hDfin]
  simp

/-- **Second moment**, for two sets `D`, `D'` of finite intensity after the time `u`: if `c` is a
random variable known at the time `u`, then
`∫ c (N(D) - Λ(D)) (N(D') - Λ(D')) dP = (∫ c dP) Λ(D ∩ D')`. No integrability of `c` is assumed: if
`c` is not integrable, this is a statement about Bochner integrals only. -/
theorem integral_mul_measureReal_sub_mul_measureReal_sub_of_subset
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hc : Measurable[ℱ u] c) (hD : MeasurableSet D) (hDfin : nnvolume.prod ν D ≠ ∞)
    (hDu : D ⊆ Ioi u ×ˢ univ) (hD' : MeasurableSet D') (hDfin' : nnvolume.prod ν D' ≠ ∞)
    (hDu' : D' ⊆ Ioi u ×ˢ univ) :
    ∫ ω, c ω * (((N ω).real D - (nnvolume.prod ν).real D) *
      ((N ω).real D' - (nnvolume.prod ν).real D')) ∂P =
      (∫ ω, c ω ∂P) * (nnvolume.prod ν).real (D ∩ D') := by
  have := hN.isProbabilityMeasure
  have hφ : Measurable fun μ : Measure (ℝ≥0 × E) ↦ (μ.real D - (nnvolume.prod ν).real D) *
      (μ.real D' - (nnvolume.prod ν).real D') :=
    ((Measure.measurable_coe hD).ennreal_toReal.sub_const _).mul
      ((Measure.measurable_coe hD').ennreal_toReal.sub_const _)
  have hind := hN.indepFun_comp_restrict_Ioi hc hφ
  simp only [measureReal_restrict_apply hD, measureReal_restrict_apply hD', inter_eq_left.2 hDu,
    inter_eq_left.2 hDu'] at hind
  have hcov := hN.isPoissonRandomMeasure.covariance_measureReal hD hDfin hD' hDfin'
  rw [covariance, hN.isPoissonRandomMeasure.integral_measureReal hD hDfin,
    hN.isPoissonRandomMeasure.integral_measureReal hD' hDfin'] at hcov
  rw [hind.integral_fun_mul_eq_mul_integral (hc.mono (ℱ.le u) le_rfl).aestronglyMeasurable
    (hφ.comp hN.measurable).aestronglyMeasurable, hcov]

/-- **Second moment**, for two sets `D`, `D'` of finite intensity of which only `D'` need lie after
the time `u`: if `c` is a bounded random variable known at the time `u`, then
`∫ c (N(D) - Λ(D)) (N(D') - Λ(D')) dP = (∫ c dP) Λ(D ∩ D')`. -/
theorem integral_mul_measureReal_sub_mul_measureReal_sub
    (hN : IsFilteredPoissonRandomMeasure ℱ P N ν)
    (hc : Measurable[ℱ u] c) {C : ℝ} (hC : ∀ ω, |c ω| ≤ C) (hD : MeasurableSet D)
    (hDfin : nnvolume.prod ν D ≠ ∞) (hD' : MeasurableSet D') (hDfin' : nnvolume.prod ν D' ≠ ∞)
    (hDu' : D' ⊆ Ioi u ×ˢ univ) :
    ∫ ω, c ω * (((N ω).real D - (nnvolume.prod ν).real D) *
      ((N ω).real D' - (nnvolume.prod ν).real D')) ∂P =
      (∫ ω, c ω ∂P) * (nnvolume.prod ν).real (D ∩ D') := by
  have := hN.isProbabilityMeasure
  set S : Set (ℝ≥0 × E) := Ioi u ×ˢ univ
  have hS : MeasurableSet S := measurableSet_Ioi.prod .univ
  -- split `D` into the part up to `u`, which is known at `u`, and the part after `u`
  have h₁ := measure_ne_top_of_subset (sdiff_subset (s := D) (t := S)) hDfin
  have h₂ := measure_ne_top_of_subset (inter_subset_left (s := D) (t := S)) hDfin
  have hL {B : Set (ℝ≥0 × E)} (hB : MeasurableSet B) (hBfin : nnvolume.prod ν B ≠ ∞) :
      MemLp (fun ω ↦ (N ω).real B - (nnvolume.prod ν).real B) 2 P :=
    (hN.isPoissonRandomMeasure.memLp_two_measureReal hB hBfin).sub (memLp_const _)
  have hcm := (hc.mono (ℱ.le u) le_rfl).aestronglyMeasurable (μ := P)
  have hint {B : Set (ℝ≥0 × E)} (hB : MeasurableSet B) (hBfin : nnvolume.prod ν B ≠ ∞) :
      Integrable (fun ω ↦ c ω * (((N ω).real B - (nnvolume.prod ν).real B) *
        ((N ω).real D' - (nnvolume.prod ν).real D'))) P :=
    ((hL hB hBfin).integrable_mul (hL hD' hDfin')).bdd_mul hcm (.of_forall hC)
  have hsplit : ∀ᵐ ω ∂P, c ω * (((N ω).real D - (nnvolume.prod ν).real D) *
      ((N ω).real D' - (nnvolume.prod ν).real D')) =
      c ω * (((N ω).real (D \ S) - (nnvolume.prod ν).real (D \ S)) *
        ((N ω).real D' - (nnvolume.prod ν).real D')) +
      c ω * (((N ω).real (D ∩ S) - (nnvolume.prod ν).real (D ∩ S)) *
        ((N ω).real D' - (nnvolume.prod ν).real D')) := by
    filter_upwards [hN.isPoissonRandomMeasure.ae_lt_top hD hDfin.lt_top] with ω hω
    rw [← measureReal_sdiff_add_inter (μ := N ω) hS hω.ne,
      ← measureReal_sdiff_add_inter (μ := nnvolume.prod ν) hS hDfin]
    ring
  have hpast : ∫ ω, c ω * (((N ω).real (D \ S) - (nnvolume.prod ν).real (D \ S)) *
      ((N ω).real D' - (nnvolume.prod ν).real D')) ∂P = 0 := by
    have hsub : D \ S ⊆ Iic u ×ˢ univ := fun z hz ↦ by simpa [S] using hz.2
    have hcD : Measurable[ℱ u] fun ω ↦ c ω * ((N ω).real (D \ S) -
        (nnvolume.prod ν).real (D \ S)) :=
      hc.mul ((hN.measurable_apply (hD.diff hS) hsub).ennreal_toReal.sub_const _)
    simpa only [mul_assoc] using hN.integral_mul_measureReal_sub hcD hD' hDfin' hDu'
  rw [integral_congr_ae hsplit, integral_add (hint (hD.diff hS) h₁) (hint (hD.inter hS) h₂),
    hpast, zero_add,
    hN.integral_mul_measureReal_sub_mul_measureReal_sub_of_subset hc (hD.inter hS) h₂
      inter_subset_right hD' hDfin' hDu', inter_assoc, inter_eq_right.2 hDu']

end IsFilteredPoissonRandomMeasure

end TauCeti.Probability
