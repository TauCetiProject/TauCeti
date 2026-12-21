/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Grid.Shift
public import TauCeti.MeasureTheory.Function.Lp.Curry
public import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Joint dilation and grid averages of Haar shifts

Haar-shift generations are jointly strongly measurable in the positive dilation, the grid
digits and the spatial variable. Consequently finite consecutive sums on a UMD space can be
averaged in Bochner `Lᵖ` against any probability on dilation-grid pairs. The ordinary pointwise
integral represents this Bochner integral, and the bound is the product of the two one-sided
real-sign randomized martingale bounds, independently of the scale cutoffs.

The probability need not be a product, and no absolute continuity of its dilation marginal is
required. In particular it may use any probability on the dilation interval `[1, 2)`.
These finite averages allow dominated convergence to be applied when constructing averages
of convergent infinite shifts.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A Haar-shift generation is jointly strongly measurable in positive dilation, grid and
space. The input need only be a.e. strongly measurable, since it enters through integrals. -/
theorem stronglyMeasurable_randomHaarShiftGeneration_dilation {k : ℝ → ℝ} {f : ℝ → X}
    (hk : Measurable k) (hf : AEStronglyMeasurable f volume) (j : ℤ) :
    StronglyMeasurable (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
      randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2) := by
  by_cases hX : CompleteSpace X
  · let := hX
    have hcoeff (n : ℤ) : StronglyMeasurable
        (fun z : Ioi (0 : ℝ) × (ℤ → Fin 2) ↦ ∫ y : ℝ,
          haarStep ((y - z.1 * randomDyadicOffset z.2 j) /
            ((2 : ℝ) ^ j * z.1) - n) • hf.mk f y) := by
      have hm : StronglyMeasurable
          (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
            haarStep ((z.2 - z.1.1 * randomDyadicOffset z.1.2 j) /
              ((2 : ℝ) ^ j * z.1.1) - n) • hf.mk f z.2) :=
        ((measurable_haarStep.comp (by fun_prop)).stronglyMeasurable).smul
          (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)
      exact hm.integral_prod_right'
    have h : StronglyMeasurable
        (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦ ∑' n : ℤ,
          k ((z.2 - z.1.1 * randomDyadicOffset z.1.2 j) /
            ((2 : ℝ) ^ j * z.1.1) - n) •
          (((2 : ℝ) ^ j * z.1.1)⁻¹ • ∫ y : ℝ,
            haarStep ((y - z.1.1 * randomDyadicOffset z.1.2 j) /
              ((2 : ℝ) ^ j * z.1.1) - n) • hf.mk f y)) := by
      apply StronglyMeasurable.tsum
      intro n
      exact ((hk.comp (by fun_prop)).stronglyMeasurable).smul
        ((by fun_prop : Measurable (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
          ((2 : ℝ) ^ j * z.1.1)⁻¹)).stronglyMeasurable.smul
          ((hcoeff n).comp_measurable measurable_fst))
    convert h using 1
    ext z
    rw [randomHaarShiftGeneration_eq_tsum k f z.1.1.property]
    apply tsum_congr
    intro n
    congr 2
    exact integral_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by simp only [hy])
  · simp only [randomHaarShiftGeneration_def, haarShiftGeneration_def, haarShiftTerm_def,
      integral_of_not_completeSpace hX, smul_zero, tsum_zero]
    exact stronglyMeasurable_const

variable [CompleteSpace X]

variable {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ} {f : ℝ → X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {A B : ℝ≥0}
  {ρ : Measure (Ioi (0 : ℝ) × (ℤ → Fin 2))} [IsProbabilityMeasure ρ]

/-- The uniform UMD estimate for consecutive shift sums also holds on the product of space
and any probability on positive dilation-grid pairs. -/
theorem eLpNorm_sum_randomHaarShiftGeneration_dilation_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞) (hf : MemLp f p volume) (m n : ℤ) :
    eLpNorm (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
      ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2)
        p (ρ.prod volume) ≤ (A * B : ℝ≥0) * eLpNorm f p volume := by
  have hkm : Measurable k := by
    rw [funext hk]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
      (measurable_haarStep.comp (by fun_prop))
  have hm := Finset.stronglyMeasurable_fun_sum (Finset.Ico m n) fun j _ ↦
    stronglyMeasurable_randomHaarShiftGeneration_dilation hkm hf.aestronglyMeasurable j
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hm.aestronglyMeasurable]
  have hb := eLpNorm_le_of_ae_eNorm_bound (p := p)
    (hm.aestronglyMeasurable.eLpNorm_prod_right (μ := ρ) (ν := volume))
    (.of_forall fun z : Ioi (0 : ℝ) × (ℤ → Fin 2) ↦ by
      simpa only [eNorm_eq_self] using eLpNorm_sum_randomHaarShiftGeneration_le
        hk hc hA hB Fact.out hp hf z.1.property z.2 m n)
  simpa only [measure_univ, ENNReal.one_rpow, smul_eq_mul, mul_one] using hb

/-- Finite consecutive shift sums belong to `Lᵖ` jointly in dilation, grid and space.
No independence between the dilation and the grid is required. -/
theorem memLp_sum_randomHaarShiftGeneration_dilation
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞) (hf : MemLp f p volume) (m n : ℤ) :
    MemLp (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
      ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2)
        p (ρ.prod volume) := by
  apply (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').mpr
  exact (eLpNorm_sum_randomHaarShiftGeneration_dilation_le hk hc hA hB hp hf m n).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)

/-- The classes of finite consecutive shifts form a Bochner-integrable `Lᵖ` curve for any
probability on positive dilation-grid pairs. -/
theorem integrable_curryLp_sum_randomHaarShiftGeneration_dilation
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞) (hf : MemLp f p volume) (m n : ℤ) :
    Integrable (curryLp p volume
      (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
        ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2)) ρ := by
  have hG := memLp_sum_randomHaarShiftGeneration_dilation (ρ := ρ) hk hc hA hB hp hf m n
  exact (hG.memLp_curryLp hp).integrable Fact.out

/-- Almost every spatial point admits the ordinary integral of a finite shift sum over
any probability on positive dilation-grid pairs. -/
theorem ae_integrable_sum_randomHaarShiftGeneration_dilation
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞) (hf : MemLp f p volume) (m n : ℤ) :
    ∀ᵐ x ∂volume, Integrable (fun z : Ioi (0 : ℝ) × (ℤ → Fin 2) ↦
      ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1 j z.2 x) ρ := by
  have hG := memLp_sum_randomHaarShiftGeneration_dilation (ρ := ρ) hk hc hA hB hp hf m n
  have hF := integrable_curryLp_sum_randomHaarShiftGeneration_dilation
    (ρ := ρ) hk hc hA hB hp hf m n
  apply hF.ae_integrable_of_ae_eq_Lp
    (X := fun (z : Ioi (0 : ℝ) × (ℤ → Fin 2)) (x : ℝ) ↦
      ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1 j z.2 x)
    hG.aestronglyMeasurable
  exact hG.ae_memLp_prod_right.mono fun _ hz ↦ coeFn_curryLp hz

/-- The pointwise average of a finite shift sum represents its Bochner `Lᵖ` average. -/
theorem coeFn_integral_curryLp_sum_randomHaarShiftGeneration_dilation
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞) (hf : MemLp f p volume) (m n : ℤ) :
    ⇑(∫ z, curryLp p volume
      (fun w : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
        ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f w.1.1 j w.1.2 w.2) z ∂ρ) =ᵐ[volume]
      fun x ↦ ∫ z : Ioi (0 : ℝ) × (ℤ → Fin 2),
        ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1 j z.2 x ∂ρ := by
  have hG := memLp_sum_randomHaarShiftGeneration_dilation (ρ := ρ) hk hc hA hB hp hf m n
  have hF := integrable_curryLp_sum_randomHaarShiftGeneration_dilation
    (ρ := ρ) hk hc hA hB hp hf m n
  apply hF.coeFn_integral_Lp
    (X := fun (z : Ioi (0 : ℝ) × (ℤ → Fin 2)) (x : ℝ) ↦
      ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1 j z.2 x)
    hG.aestronglyMeasurable
  exact hG.ae_memLp_prod_right.mono fun _ hz ↦ coeFn_curryLp hz

/-- Averaging finite shifts preserves their UMD bound, uniformly in both scale cutoffs.
The average can use a coupled law of dilation and grid. -/
theorem eLpNorm_integral_sum_randomHaarShiftGeneration_dilation_le
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i))
    (hc : ∀ i < 2 ^ d, |c i| ≤ 1) (hA : UMD.RandomBound X false p A)
    (hB : UMD.RandomBound X true p B) (hp : p ≠ ∞) (hf : MemLp f p volume) (m n : ℤ) :
    eLpNorm (fun x ↦ ∫ z : Ioi (0 : ℝ) × (ℤ → Fin 2),
      ∑ j ∈ Finset.Ico m n, randomHaarShiftGeneration k f z.1 j z.2 x ∂ρ) p volume ≤
        (A * B : ℝ≥0) * eLpNorm f p volume := by
  have hG := memLp_sum_randomHaarShiftGeneration_dilation (ρ := ρ) hk hc hA hB hp hf m n
  exact (eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hG.aestronglyMeasurable.prod_swap
    Fact.out hp).trans (lintegral_le_const (.of_forall fun z ↦
      eLpNorm_sum_randomHaarShiftGeneration_le hk hc hA hB Fact.out hp hf z.1.property z.2 m n))

end TauCeti
