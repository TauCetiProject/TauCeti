/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.SectionLaw
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.TwoPoint

/-!
# Section laws and eccentricities of the uniform two-point kernel

From either label, the section of a two-point kernel takes its diagonal and off-diagonal
values with equal probability. Its extended Lᵖ eccentricity about zero is therefore constant
and equals the size of the whole kernel. At infinite exponent both statistics recover the
absolute off-diagonal value. For nonnegative entries and exponents at least one, the distance
between the two sizes equals the Gromov–Wasserstein distance between the kernels.

## References

* M. Bauer, F. Mémoli, T. Needham and M. Nishino, *The Z-Gromov-Wasserstein Distance*,
  JMLR 26 (2025), Definition 49 and Theorem 50, for the invariants and the size lower bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The outgoing section law of a weighted two-point kernel places the mass of its own
label at zero and the mass of the other label at the off-diagonal value. -/
theorem kernelSectionLaw_twoPointKernel (μ : Measure (Fin 2)) (a : ℝ) (i : Fin 2) :
    kernelSectionLaw μ (twoPointKernel a) i =
      μ {i} • Measure.dirac 0 + μ {i + 1} • Measure.dirac a := by
  rw [kernelSectionLaw_def]
  nth_rw 1 [← μ.sum_smul_dirac]
  rw [Measure.sum_fintype, Fin.sum_univ_two, Measure.map_add _ _ (measurable_of_countable _)]
  simp only [Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_dirac' (measurable_of_countable _)]
  fin_cases i <;> simp [add_comm]

/-- Each outgoing section of the uniform two-point kernel has half its mass at zero and half
at the off-diagonal value. This also covers coincident atoms. -/
@[simp] theorem kernelSectionLaw_uniformOfFinset_twoPointKernel (a : ℝ) (i : Fin 2) :
    kernelSectionLaw (Measure.uniformOfFinset (.univ : Finset (Fin 2))) (twoPointKernel a) i =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac a) := by
  simp [kernelSectionLaw_twoPointKernel, smul_add]

/-- At every label the extended Lᵖ eccentricity about zero is the off-diagonal magnitude
multiplied by the Lᵖ norm of an event of probability one half. -/
theorem kernelEccentricity_twoPointKernel (a : ℝ) (i : Fin 2) {p : ℝ≥0∞} (hp : p ≠ 0) :
    kernelEccentricity p (Measure.uniformOfFinset (.univ : Finset (Fin 2))) (twoPointKernel a) 0 i =
      (2 : ℝ≥0∞) ^ (-1 / p.toReal) * ENNReal.ofReal |a| := by
  have heq : (fun j ↦ edist (twoPointKernel a (i, j)) 0) =
      {j : Fin 2 | i ≠ j}.indicator (fun _ ↦ edist a 0) := by
    funext j
    by_cases h : i = j <;> simp [h]
  have hmass : (Measure.uniformOfFinset (.univ : Finset (Fin 2))) {j | i ≠ j} = (2 : ℝ≥0∞)⁻¹ := by
    have hset : {j : Fin 2 | i ≠ j} = {i + 1} := by
      ext j
      fin_cases i <;> fin_cases j <;> decide
    simp [hset]
  rw [kernelEccentricity_def, heq, eLpNorm_indicator_const'
    (Set.toFinite _).measurableSet.nullMeasurableSet (by rw [hmass]; norm_num) hp,
    eNorm_eq_self, hmass, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  simp [edist_dist, neg_div, mul_comm]

/-- The uniform two-point kernel has the same Lᵖ size about zero as the eccentricity of either
label. The formula includes infinite exponent. -/
theorem gromovWassersteinSize_twoPointKernel (a : ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) :
    gromovWassersteinSize p (Measure.uniformOfFinset (.univ : Finset (Fin 2)))
      (twoPointKernel a) 0 =
      (2 : ℝ≥0∞) ^ (-1 / p.toReal) * ENNReal.ofReal |a| := by
  have hz (q : Fin 2 × Fin 2) : twoPointKernel 0 q = 0 := by
    obtain ⟨i, j⟩ := q
    simp
  simpa [gromovWassersteinSize_def, hz] using eLpNorm_twoPointKernel_edist a 0 hp

/-- For nonnegative two-point entries the distance between the sizes attains the
Gromov–Wasserstein distance for every exponent at least one, including infinity. -/
theorem edist_gromovWassersteinSize_twoPointKernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    edist (gromovWassersteinSize p (Measure.uniformOfFinset (.univ : Finset (Fin 2)))
      (twoPointKernel a) 0) (gromovWassersteinSize p
      (Measure.uniformOfFinset (.univ : Finset (Fin 2))) (twoPointKernel b) 0) =
      gromovWassersteinEDist p (Measure.uniformOfFinset (.univ : Finset (Fin 2))) (twoPointKernel a)
        (Measure.uniformOfFinset (.univ : Finset (Fin 2))) (twoPointKernel b) := by
  have hp0 := (zero_lt_one.trans_le hp).ne'
  rw [gromovWassersteinSize_twoPointKernel a hp0, gromovWassersteinSize_twoPointKernel b hp0,
    gromovWassersteinEDist_twoPoint ha hb hp, ENNReal.edist_mul_left _ _ (by finiteness),
    abs_of_nonneg ha, abs_of_nonneg hb]
  congr 1
  rw [ENNReal.ofReal, ENNReal.ofReal, ENNReal.edist_coe, edist_dist, NNReal.dist_eq]
  simp [Real.toNNReal_of_nonneg, ha, hb]

end TauCeti
