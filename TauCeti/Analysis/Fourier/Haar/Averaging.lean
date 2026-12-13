/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Periodization
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Averaging translated Haar-shift kernels

At unit scale a translated Haar shift has integral kernel
`∑ n : ℤ, h(y - s - n) k(x - s - n)`. Averaging the grid offset `s` uniformly over a
unit interval gives the convolution kernel `shiftCorrelation k (x - y)`. This calculation
works for integrable normed-space-valued generators, with no smoothness assumption.
For scalar generators supported on the unit cell it also identifies the averaged action on
every locally integrable Banach-valued input, at every positive scale.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (averaging translated dyadic shifts).
-/

public noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral kernel of a unit-scale Haar shift on the grid with offset `s`, generated
by `k`. For a generator supported on `[0, 1)`, this is the usual sum over the grid cells. -/
def haarShiftKernel (k : ℝ → E) (s x y : ℝ) : E :=
  ∑' n : ℤ, haarStep (y - (s + n)) • k (x - (s + n))

/-- The defining sum of the translated Haar-shift kernel. -/
theorem haarShiftKernel_def (k : ℝ → E) (s x y : ℝ) :
    haarShiftKernel k s x y =
      ∑' n : ℤ, haarStep (y - (s + n)) • k (x - (s + n)) := (rfl)

/-- A zero generator gives the zero kernel. -/
@[simp] theorem haarShiftKernel_zero (s x y : ℝ) :
    haarShiftKernel (0 : ℝ → E) s x y = 0 := by
  simp [haarShiftKernel_def]

/-- The Haar factor makes the translated generator integrable in the cell origin. -/
theorem integrable_haarStep_smul_sub {k : ℝ → E} (hk : Integrable k) (x y : ℝ) :
    Integrable (fun t ↦ haarStep (y - t) • k (x - t)) := by
  exact (hk.comp_sub_left x).bdd_smul 1
    (measurable_haarStep.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ norm_haarStep_le (y - t))

/-- The integral over all cell origins is the Haar correlation at the spatial difference. -/
theorem integral_haarStep_smul_sub (k : ℝ → E) (x y : ℝ) :
    (∫ t, haarStep (y - t) • k (x - t)) = shiftCorrelation k (x - y) := by
  rw [← integral_sub_left_eq_self (fun t ↦ haarStep (y - t) • k (x - t)) volume y]
  simp only [sub_sub_cancel, shiftCorrelation_def]
  congr 1
  ext u
  congr 2
  ring

/-- The kernel sum has only the term belonging to the cell containing the input point. -/
theorem haarShiftKernel_eq_single (k : ℝ → E) (s x y : ℝ) :
    haarShiftKernel k s x y =
      haarStep (y - (s + ⌊y - s⌋)) • k (x - (s + ⌊y - s⌋)) := by
  rw [haarShiftKernel_def]
  apply tsum_eq_single
  intro n hn
  rw [haarStep_eq_zero_of_not_mem, zero_smul]
  intro h
  apply hn
  exact (Int.floor_eq_iff.mpr (by simp only [mem_Ico] at h; constructor <;> linarith)).symm

/-- The translated kernel is periodic in the grid offset. -/
theorem haarShiftKernel_add_one (k : ℝ → E) (s x y : ℝ) :
    haarShiftKernel k (s + 1) x y = haarShiftKernel k s x y := by
  simp only [haarShiftKernel_def]
  have he := (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun n : ℤ ↦ haarStep (y - (s + n)) • k (x - (s + n)))
  simpa only [Equiv.coe_addRight, Int.cast_add, Int.cast_one, add_assoc, add_comm (1 : ℝ)] using he

/-- The translated Haar-shift kernel is integrable over a unit interval of offsets. -/
theorem integrableOn_haarShiftKernel [CompleteSpace E] {k : ℝ → E} (hk : Integrable k) (x y : ℝ) :
    IntegrableOn (fun s ↦ haarShiftKernel k s x y) (Ioc 0 1) := by
  exact (integrable_haarStep_smul_sub hk x y).integrableOn_tsum_comp_add_int

/-- Averaging one translated Haar-shift generation produces its correlation convolution
kernel. The offset has uniform probability measure on the unit interval. -/
theorem integral_haarShiftKernel {k : ℝ → E} (hk : Integrable k) (x y : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, haarShiftKernel k s x y) = shiftCorrelation k (x - y) := by
  simp only [haarShiftKernel_def]
  rw [(integrable_haarStep_smul_sub hk x y).integral_tsum_comp_add_int]
  exact integral_haarStep_smul_sub k x y

/-- The action of one generation of the translated Haar shift. The input coefficient is the
integral against the unnormalized Haar step on each unit cell. -/
def haarShiftGeneration (k : ℝ → ℝ) (f : ℝ → E) (s x : ℝ) : E :=
  ∑' n : ℤ, k (x - (s + n)) • (∫ y, haarStep (y - (s + n)) • f y)

/-- The defining sum of a translated Haar-shift generation. -/
theorem haarShiftGeneration_def (k : ℝ → ℝ) (f : ℝ → E) (s x : ℝ) :
    haarShiftGeneration k f s x =
      ∑' n : ℤ, k (x - (s + n)) • (∫ y, haarStep (y - (s + n)) • f y) := (rfl)

/-- A zero generator gives the zero shift. -/
@[simp] theorem haarShiftGeneration_zero_left (f : ℝ → E) (s x : ℝ) :
    haarShiftGeneration 0 f s x = 0 := by
  simp [haarShiftGeneration_def]

/-- The shift sends the zero input to zero. -/
@[simp] theorem haarShiftGeneration_zero (k : ℝ → ℝ) (s x : ℝ) :
    haarShiftGeneration k (0 : ℝ → E) s x = 0 := by
  simp [haarShiftGeneration_def]

/-- For a unit-cell-supported generator, one generation has only the term corresponding to
the cell containing the output point. -/
theorem haarShiftGeneration_eq_single {k : ℝ → ℝ} (f : ℝ → E)
    (hk : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (s x : ℝ) :
    haarShiftGeneration k f s x = k (x - (s + ⌊x - s⌋)) •
      (∫ y, haarStep (y - (s + ⌊x - s⌋)) • f y) := by
  rw [haarShiftGeneration_def]
  apply tsum_eq_single
  intro n hn
  rw [hk, zero_smul]
  intro h
  apply hn
  exact (Int.floor_eq_iff.mpr (by simp only [mem_Ico] at h; constructor <;> linarith)).symm

/-- The shift generation is periodic in the grid offset. -/
theorem haarShiftGeneration_add_one (k : ℝ → ℝ) (f : ℝ → E) (s x : ℝ) :
    haarShiftGeneration k f (s + 1) x = haarShiftGeneration k f s x := by
  simp only [haarShiftGeneration_def]
  have he := (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun n : ℤ ↦ k (x - (s + n)) • (∫ y, haarStep (y - (s + n)) • f y))
  simpa only [Equiv.coe_addRight, Int.cast_add, Int.cast_one, add_assoc, add_comm (1 : ℝ)] using he

private theorem integrable_shiftGeneration_integrand {k : ℝ → ℝ} {f : ℝ → E}
    (hk : Integrable k) (hf : Integrable f) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ haarStep (p.2 - p.1) • (k (x - p.1) • f p.2)) := by
  exact ((hk.comp_sub_left x).smul_prod hf).bdd_smul 1
    (measurable_haarStep.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ norm_haarStep_le (p.2 - p.1))

/-- The action of a translated Haar-shift generation is integrable over the grid offset. -/
theorem integrableOn_haarShiftGeneration [CompleteSpace E] {k : ℝ → ℝ} {f : ℝ → E}
    (hk : Integrable k) (hf : Integrable f) (x : ℝ) :
    IntegrableOn (fun s ↦ haarShiftGeneration k f s x) (Ioc 0 1) := by
  have h := (integrable_shiftGeneration_integrand hk hf x).integral_prod_left
    |>.integrableOn_tsum_comp_add_int
  simp_rw [smul_comm (haarStep _), integral_smul] at h
  exact h

/-- The Haar correlation can be convolved with an integrable input at every point. -/
theorem integrable_shiftCorrelation_smul [CompleteSpace E] {k : ℝ → ℝ} {f : ℝ → E}
    (hk : Integrable k) (hf : Integrable f) (x : ℝ) :
    Integrable (fun y ↦ shiftCorrelation k (x - y) • f y) := by
  have h := (integrable_shiftGeneration_integrand hk hf x).integral_prod_right
  have heq (y : ℝ) : (∫ t, haarStep (y - t) • (k (x - t) • f y)) =
      shiftCorrelation k (x - y) • f y := by
    simp only [← mul_smul, integral_smul_const]
    congr 1
    simpa only [smul_eq_mul] using integral_haarStep_smul_sub k x y
  simpa only [heq] using h

/-- For integrable inputs and generators, averaging a translated Haar-shift generation gives
convolution with the Haar correlation. No support or smoothness assumption is needed. -/
theorem integral_haarShiftGeneration [CompleteSpace E] {k : ℝ → ℝ} {f : ℝ → E}
    (hk : Integrable k) (hf : Integrable f) (x : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, haarShiftGeneration k f s x) =
      ∫ y, shiftCorrelation k (x - y) • f y := by
  have hprod := integrable_shiftGeneration_integrand hk hf x
  have hperiod := hprod.integral_prod_left.integral_tsum_comp_add_int
  have heq (t : ℝ) : (∫ y, haarStep (y - t) • (k (x - t) • f y)) =
      k (x - t) • (∫ y, haarStep (y - t) • f y) := by
    rw [← integral_smul]
    congr 1
    ext y
    exact smul_comm _ _ _
  simp_rw [heq] at hperiod
  simp_rw [haarShiftGeneration_def]
  rw [hperiod]
  simp_rw [← heq]
  rw [integral_integral_swap hprod]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y ↦ by
    simp only [← mul_smul]
    rw [integral_smul_const]
    congr 1
    simpa only [smul_eq_mul] using integral_haarStep_smul_sub k x y

private theorem haarShiftGeneration_indicator {k : ℝ → ℝ} (f : ℝ → E)
    (hk : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (s x : ℝ) :
    haarShiftGeneration k ((Icc (x - 1) (x + 1)).indicator f) s x =
      haarShiftGeneration k f s x := by
  simp only [haarShiftGeneration_def]
  apply tsum_congr
  intro n
  by_cases hn : x - (s + n) ∈ Ico (0 : ℝ) 1
  · congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      by_cases hy : y - (s + n) ∈ Ico (0 : ℝ) 1
      · have hymem : y ∈ Icc (x - 1) (x + 1) := by
          simp only [mem_Ico, mem_Icc] at *
          grind
        rw [indicator_of_mem hymem]
      · rw [haarStep_eq_zero_of_not_mem hy, zero_smul, zero_smul]
  · rw [hk _ hn, zero_smul, zero_smul]

private theorem shiftCorrelation_smul_indicator {k : ℝ → ℝ} (f : ℝ → E)
    (hk : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (x : ℝ) :
    (fun y ↦ shiftCorrelation k (x - y) • (Icc (x - 1) (x + 1)).indicator f y) =
      (fun y ↦ shiftCorrelation k (x - y) • f y) := by
  funext y
  by_cases hy : y ∈ Icc (x - 1) (x + 1)
  · rw [indicator_of_mem hy]
  · rw [shiftCorrelation_eq_zero_of_not_mem hk
      (by simp only [mem_Icc, mem_Ioo] at *; grind), zero_smul, zero_smul]

/-- The correlation of a unit-cell-supported generator can be convolved with any locally
integrable input at every point. -/
theorem integrable_shiftCorrelation_smul_of_locallyIntegrable [CompleteSpace E]
    {k : ℝ → ℝ} {f : ℝ → E} (hk : Integrable k)
    (hks : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (hf : LocallyIntegrable f) (x : ℝ) :
    Integrable (fun y ↦ shiftCorrelation k (x - y) • f y) := by
  have hi := (hf.integrableOn_isCompact (isCompact_Icc : IsCompact (Icc (x - 1) (x + 1))))
    |>.integrable_indicator measurableSet_Icc
  simpa only [shiftCorrelation_smul_indicator f hks] using integrable_shiftCorrelation_smul hk hi x

/-- For locally integrable inputs, averaging a unit-cell-supported Haar shift gives convolution
with the Haar correlation, at every spatial point. -/
theorem integral_haarShiftGeneration_of_locallyIntegrable [CompleteSpace E]
    {k : ℝ → ℝ} {f : ℝ → E} (hk : Integrable k)
    (hks : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (hf : LocallyIntegrable f) (x : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, haarShiftGeneration k f s x) =
      ∫ y, shiftCorrelation k (x - y) • f y := by
  have hi := (hf.integrableOn_isCompact (isCompact_Icc : IsCompact (Icc (x - 1) (x + 1))))
    |>.integrable_indicator measurableSet_Icc
  simpa only [haarShiftGeneration_indicator f hks, shiftCorrelation_smul_indicator f hks] using
    integral_haarShiftGeneration hk hi x

/-- A locally integrable input and an integrable generator supported on the unit cell give a
Bochner-integrable Haar shift as the grid offset varies over one period. -/
theorem integrableOn_haarShiftGeneration_of_locallyIntegrable [CompleteSpace E]
    {k : ℝ → ℝ} {f : ℝ → E} (hk : Integrable k)
    (hks : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (hf : LocallyIntegrable f) (x : ℝ) :
    IntegrableOn (fun s ↦ haarShiftGeneration k f s x) (Ioc 0 1) := by
  have hi := (hf.integrableOn_isCompact (isCompact_Icc : IsCompact (Icc (x - 1) (x + 1))))
    |>.integrable_indicator measurableSet_Icc
  simpa only [haarShiftGeneration_indicator f hks] using integrableOn_haarShiftGeneration hk hi x

/-- Averaging the generation at any positive scale gives the normalized dilation of the
correlation kernel. The offset `s` is expressed in units of the cell length `r`. -/
theorem integral_haarShiftGeneration_dilate_of_locallyIntegrable [CompleteSpace E]
    {k : ℝ → ℝ} {f : ℝ → E} (hk : Integrable k)
    (hks : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (hf : LocallyIntegrable f)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, haarShiftGeneration k (fun y ↦ f (r * y)) s (x / r)) =
      ∫ y, (r⁻¹ * shiftCorrelation k ((x - y) / r)) • f y := by
  have hfr : LocallyIntegrable (fun y ↦ f (r * y)) := by
    simpa only [smul_eq_mul, locallyIntegrableOn_univ] using
      (hf.locallyIntegrableOn univ).comp_smul_of_mapsTo hr.ne'
        (mapsTo_univ (fun y : ℝ ↦ r • y) univ)
  rw [integral_haarShiftGeneration_of_locallyIntegrable hk hks hfr]
  have heq (y : ℝ) : x / r - y = (x - r * y) / r := by field_simp [hr.ne']
  simp_rw [heq]
  rw [Measure.integral_comp_mul_left
    (fun y ↦ shiftCorrelation k ((x - y) / r) • f y) r]
  rw [abs_of_pos (inv_pos.mpr hr), ← integral_smul]
  simp only [mul_smul]

end TauCeti
