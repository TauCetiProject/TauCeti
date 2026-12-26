/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.RandomGrid
public import TauCeti.Analysis.Fourier.Haar.GenerationAverage
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.HasLaw

/-!
# Averaging Haar shifts over random dyadic grids

At each scale, averaging a Haar-shift generation over independent binary grid digits gives
convolution with the corresponding dilate of its correlation kernel. The grid generations
remain coupled across scales: only their individual uniform offset laws are used, so finite
sums can be averaged without replacing the nested grid by independent translations.

For finite exponents at least one, a uniform bound for a finite sum of these shifts therefore
passes to the same sum of dyadic convolutions, with no change in constant. This is the
averaging step connecting martingale estimates for shifts to convolution estimates on the line.
All identities hold at every point for locally integrable Banach-valued inputs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (averaging translated dyadic shifts).
-/

public noncomputable section

open MeasureTheory Set Function
open scoped Convolution ENNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For `r > 0`, the generation at length `2 ^ j * r` on the dyadic grid with offsets
`r * randomDyadicOffset ω j`. Each Haar coefficient is divided by the cell length. -/
def randomHaarShiftGeneration (k : ℝ → ℝ) (f : ℝ → X) (r : ℝ) (j : ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : X :=
  haarShiftGeneration k (fun y ↦ f (((2 : ℝ) ^ j * r) * y))
    (randomDyadicOffset ω j / (2 : ℝ) ^ j) (x / ((2 : ℝ) ^ j * r))

/-- Evaluation in the translated and rescaled unit generation. -/
theorem randomHaarShiftGeneration_def (k : ℝ → ℝ) (f : ℝ → X) (r : ℝ) (j : ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) :
    randomHaarShiftGeneration k f r j ω x =
      haarShiftGeneration k (fun y ↦ f (((2 : ℝ) ^ j * r) * y))
        (randomDyadicOffset ω j / (2 : ℝ) ^ j) (x / ((2 : ℝ) ^ j * r)) := (rfl)

/-- The zero generator gives the zero random generation. -/
@[simp]
theorem randomHaarShiftGeneration_zero_left (f : ℝ → X) (r : ℝ) (j : ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : randomHaarShiftGeneration 0 f r j ω x = 0 := by
  simp [randomHaarShiftGeneration_def]

/-- The zero input gives the zero random generation. -/
@[simp]
theorem randomHaarShiftGeneration_zero_right (k : ℝ → ℝ) (r : ℝ) (j : ℤ)
    (ω : ℤ → Fin 2) (x : ℝ) : randomHaarShiftGeneration k (0 : ℝ → X) r j ω x = 0 := by
  have hz : (fun y : ℝ ↦ (0 : ℝ → X) (((2 : ℝ) ^ j * r) * y)) = 0 := by
    ext
    simp only [Pi.zero_apply]
  rw [randomHaarShiftGeneration_def, hz, haarShiftGeneration_zero_right]

/-- The spatial formula on cells of length `2 ^ j * r` with physical offset
`r * randomDyadicOffset ω j`. -/
theorem randomHaarShiftGeneration_eq_tsum (k : ℝ → ℝ) (f : ℝ → X) {r : ℝ}
    (hr : 0 < r) (j : ℤ) (ω : ℤ → Fin 2) (x : ℝ) :
    randomHaarShiftGeneration k f r j ω x =
      ∑' n : ℤ, k ((x - r * randomDyadicOffset ω j) / ((2 : ℝ) ^ j * r) - n) •
        (((2 : ℝ) ^ j * r)⁻¹ • ∫ y,
          haarStep ((y - r * randomDyadicOffset ω j) / ((2 : ℝ) ^ j * r) - n) • f y) := by
  have hcoord : r * randomDyadicOffset ω j / ((2 : ℝ) ^ j * r) =
      randomDyadicOffset ω j / (2 : ℝ) ^ j := by
    field_simp
  rw [randomHaarShiftGeneration_def, ← hcoord]
  exact haarShiftGeneration_dilate_eq k f (by positivity)
    (r * randomDyadicOffset ω j) x

/-- Random generation values are jointly strongly measurable in space and grid digits.
An a.e. strongly measurable input suffices. -/
theorem stronglyMeasurable_randomHaarShiftGeneration {k : ℝ → ℝ} {f : ℝ → X}
    (hk : Measurable k) (hf : AEStronglyMeasurable f volume) (r : ℝ) (j : ℤ) :
    StronglyMeasurable (fun z : ℝ × (ℤ → Fin 2) ↦
      randomHaarShiftGeneration k f r j z.2 z.1) := by
  have hfr : AEStronglyMeasurable (fun y ↦ f (((2 : ℝ) ^ j * r) * y)) volume := by
    by_cases hs : (2 : ℝ) ^ j * r = 0
    · simp only [hs, zero_mul]
      exact aestronglyMeasurable_const
    · simpa only [smul_eq_mul, Function.comp_def] using hf.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume hs)
  have hm : Measurable (fun z : ℝ × (ℤ → Fin 2) ↦
      (randomDyadicOffset z.2 j / (2 : ℝ) ^ j, z.1 / ((2 : ℝ) ^ j * r))) := by
    fun_prop
  simpa only [Function.comp_def, randomHaarShiftGeneration_def] using
    (stronglyMeasurable_haarShiftGeneration hk hfr).comp_measurable hm

/-- A Haar-shift generation is jointly strongly measurable in positive dilation, grid and
space. The input need only be a.e. strongly measurable, since it enters through integrals. -/
theorem stronglyMeasurable_randomHaarShiftGeneration_dilation {k : ℝ → ℝ} {f : ℝ → X}
    (hk : Measurable k) (hf : AEStronglyMeasurable f volume) (j : ℤ) :
    StronglyMeasurable (fun z : (Ioi (0 : ℝ) × (ℤ → Fin 2)) × ℝ ↦
      randomHaarShiftGeneration k f z.1.1 j z.1.2 z.2) := by
  -- Adapt the proof of `TauCeti.stronglyMeasurable_haarShiftGeneration` to variable dilations.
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

/-- For every spatial point, a random generation is Bochner integrable in the grid digits. -/
theorem integrable_randomHaarShiftGeneration {k : ℝ → ℝ} {f : ℝ → X} {M r : ℝ}
    (hr : 0 < r) (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : support k ⊆ Ico 0 1) (hf : LocallyIntegrable f) (j : ℤ) (x : ℝ) :
    Integrable (fun ω ↦ randomHaarShiftGeneration k f r j ω x) randomDyadicGridLaw := by
  have hs : 0 < (2 : ℝ) ^ j * r := by positivity
  have hi : IntegrableOn (fun a ↦
      haarShiftGeneration k (fun y ↦ f (((2 : ℝ) ^ j * r) * y)) a
        (x / ((2 : ℝ) ^ j * r))) (Ico 0 1) := by
    simpa only [zero_add, smul_eq_mul] using integrableOn_haarShiftGeneration hk hM hks
      (hf.comp_smul hs.ne') 0 (x / ((2 : ℝ) ^ j * r))
  simpa only [zero_add, Function.comp_def, randomHaarShiftGeneration_def] using
    (measurePreserving_normalized_randomDyadicOffset j).integrable_comp_of_integrable hi

/-- Averaging one generation over the nested random grid gives its dilated correlation
convolution, at every point of a locally integrable input. -/
theorem integral_randomHaarShiftGeneration {k : ℝ → ℝ} {f : ℝ → X} {M r : ℝ}
    (hr : 0 < r) (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : support k ⊆ Ico 0 1) (hf : LocallyIntegrable f) (j : ℤ) (x : ℝ) :
    (∫ ω, randomHaarShiftGeneration k f r j ω x ∂randomDyadicGridLaw) =
      ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k (t / ((2 : ℝ) ^ j * r))) ⋆ f) x := by
  let s : ℝ := (2 : ℝ) ^ j * r
  have hs : 0 < s := by positivity
  let g : ℝ → X := fun a ↦ haarShiftGeneration k (fun y ↦ f (s * y)) a (x / s)
  have hi : IntegrableOn g (Ico 0 1) := by
    simpa only [zero_add, smul_eq_mul] using
      integrableOn_haarShiftGeneration hk hM hks (hf.comp_smul hs.ne') 0 (x / s)
  simp_rw [randomHaarShiftGeneration_def]
  refine ((measurePreserving_normalized_randomDyadicOffset j).hasLaw.integral_comp
    hi.aestronglyMeasurable).trans ?_
  have hchange := intervalIntegral.inv_smul_integral_comp_div (a := 0) (b := s) g s
  simp only [zero_div, div_self hs.ne',
    intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc] at hchange
  rw [← hchange]
  simpa only [g, zero_add] using
    integral_haarShiftGeneration_dilate hs hk hM hks hf 0 x

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 X] [SMulCommClass ℝ 𝕜 X]

/-- Finite weighted sums can be averaged using the same grid at every scale.
No independence between the offsets of different generations is asserted or needed. -/
theorem integral_sum_randomHaarShiftGeneration {ι : Type*} {k : ℝ → ℝ} {f : ℝ → X} {M r : ℝ}
    (hr : 0 < r) (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : support k ⊆ Ico 0 1) (hf : LocallyIntegrable f)
    (s : Finset ι) (j : ι → ℤ) (c : ι → 𝕜) (x : ℝ) :
    (∫ ω, ∑ i ∈ s, c i • randomHaarShiftGeneration k f r (j i) ω x ∂randomDyadicGridLaw) =
      ∑ i ∈ s, c i •
        ((fun t ↦ ((2 : ℝ) ^ j i * r)⁻¹ *
          shiftCorrelation k (t / ((2 : ℝ) ^ j i * r))) ⋆ f) x := by
  rw [integral_finsetSum]
  · simp_rw [integral_smul, integral_randomHaarShiftGeneration hr hk hM hks hf]
  · intro i _
    exact (integrable_randomHaarShiftGeneration hr hk hM hks hf (j i) x).smul (c i)

/-- Averaging random-grid Haar generations preserves a bound after evaluation along a
measurable spatial map, with a.e. strongly measurable scalar coefficients. The parameter
measure may be s-finite, the finite scales may repeat, and the generator may have any uniform
bound. -/
theorem eLpNorm_sum_smul_dyadic_convolution_comp_le_of_randomHaarShiftGeneration_bound
    {ι T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {k : ℝ → ℝ} {f : ℝ → X} {M r : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hr : 0 < r) (hk : Measurable k)
    (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1) (hf : LocallyIntegrable f)
    (s : Finset ι) (j : ι → ℤ) (g : T → ℝ) (hg : Measurable g) (c : ι → T → 𝕜)
    (hc : ∀ i, AEStronglyMeasurable (c i) ν) (C : ℝ≥0∞)
    (hC : ∀ᵐ ω ∂randomDyadicGridLaw,
      eLpNorm (fun t ↦ ∑ i ∈ s,
        c i t • randomHaarShiftGeneration k f r (j i) ω (g t)) p ν ≤ C) :
    eLpNorm (fun t ↦ ∑ i ∈ s, c i t •
      ((fun y ↦ ((2 : ℝ) ^ j i * r)⁻¹ *
        shiftCorrelation k (y / ((2 : ℝ) ^ j i * r))) ⋆ f) (g t)) p ν ≤ C := by
  have hmeas : AEStronglyMeasurable
      (fun z : T × (ℤ → Fin 2) ↦ ∑ i ∈ s, c i z.1 •
        randomHaarShiftGeneration k f r (j i) z.2 (g z.1))
      (ν.prod randomDyadicGridLaw) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    exact (hc i).comp_fst.smul
      (((stronglyMeasurable_randomHaarShiftGeneration
        hk hf.aestronglyMeasurable r (j i)).comp_measurable
          ((hg.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable)
  simp_rw [← integral_sum_randomHaarShiftGeneration hr hk hM hks hf s j]
  exact (eLpNorm_integral_le_lintegral_eLpNorm_of_ne_top hmeas hp hp_top).trans
    (lintegral_le_const hC)

/-- Averaging a uniformly bounded finite sum of random-grid Haar shifts yields the same
bound for the corresponding weighted sum of dyadic convolutions. The exponent is arbitrary
in `1 ≤ p < ∞`, as are the Banach fibre, finite scales and real or complex coefficients. -/
theorem eLpNorm_sum_dyadic_convolution_le_of_randomHaarShiftGeneration_bound
    {k : ℝ → ℝ} {f : ℝ → X} {M r : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hr : 0 < r) (hk : Measurable k)
    (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1) (hf : LocallyIntegrable f)
    (s : Finset ℤ) (c : ℤ → 𝕜) (C : ℝ≥0∞)
    (hC : ∀ᵐ ω ∂randomDyadicGridLaw,
      eLpNorm (fun x ↦ ∑ j ∈ s, c j • randomHaarShiftGeneration k f r j ω x) p volume ≤ C) :
    eLpNorm (fun x ↦ ∑ j ∈ s, c j •
      ((fun t ↦ ((2 : ℝ) ^ j * r)⁻¹ * shiftCorrelation k (t / ((2 : ℝ) ^ j * r))) ⋆ f) x)
        p volume ≤ C := by
  exact eLpNorm_sum_smul_dyadic_convolution_comp_le_of_randomHaarShiftGeneration_bound
    hp hp_top hr hk hM hks hf s (fun j ↦ j) id measurable_id (fun j _ ↦ c j)
    (fun _ ↦ aestronglyMeasurable_const) C hC

/-- Averaging random-grid Haar generations preserves a bound for their joint spatial and
coefficient seminorm. The finite scales may repeat, the coefficients may be any a.e. strongly
measurable scalar functions on an s-finite measure space, and the generator may have any
uniform bound. -/
theorem eLpNorm_sum_smul_dyadic_convolution_prod_le_of_randomHaarShiftGeneration_bound
    {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    {k : ℝ → ℝ} {f : ℝ → X} {M r : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (hr : 0 < r) (hk : Measurable k)
    (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1) (hf : LocallyIntegrable f)
    (s : Finset ι) (j : ι → ℤ) (c : ι → Ω → 𝕜)
    (hc : ∀ i, AEStronglyMeasurable (c i) μ) (C : ℝ≥0∞)
    (hC : ∀ᵐ ω ∂randomDyadicGridLaw,
      eLpNorm (fun z : ℝ × Ω ↦ ∑ i ∈ s,
        c i z.2 • randomHaarShiftGeneration k f r (j i) ω z.1) p (volume.prod μ) ≤ C) :
    eLpNorm (fun z : ℝ × Ω ↦ ∑ i ∈ s, c i z.2 •
      ((fun t ↦ ((2 : ℝ) ^ j i * r)⁻¹ *
        shiftCorrelation k (t / ((2 : ℝ) ^ j i * r))) ⋆ f) z.1) p (volume.prod μ) ≤ C := by
  exact eLpNorm_sum_smul_dyadic_convolution_comp_le_of_randomHaarShiftGeneration_bound
    hp hp_top hr hk hM hks hf s j Prod.fst measurable_fst (fun i z ↦ c i z.2)
    (fun i ↦ (hc i).comp_snd) C hC

end TauCeti
