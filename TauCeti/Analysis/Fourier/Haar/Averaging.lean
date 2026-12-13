/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Periodization
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Integral.Dilation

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

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral kernel of a unit-scale Haar shift on the grid with offset `s`, generated
by `k`. For a generator supported on `[0, 1)`, this is the usual sum over the grid cells. -/
def TauCeti.haarShiftKernel (k : ℝ → E) (s x y : ℝ) : E :=
  ∑' n : ℤ, haarStep (y - (s + n)) • k (x - (s + n))

/-- The defining sum of the translated Haar-shift kernel. -/
theorem TauCeti.haarShiftKernel_def (k : ℝ → E) (s x y : ℝ) :
    haarShiftKernel k s x y =
      ∑' n : ℤ, haarStep (y - (s + n)) • k (x - (s + n)) := (rfl)

/-- A zero generator gives the zero kernel. -/
@[simp] theorem TauCeti.haarShiftKernel_zero (s x y : ℝ) :
    haarShiftKernel (0 : ℝ → E) s x y = 0 := by
  simp [haarShiftKernel_def]

/-- The Haar factor makes the translated generator integrable in the cell origin. -/
theorem MeasureTheory.Integrable.integrable_haarStep_smul_sub
    {k : ℝ → E} (hk : Integrable k) (x y : ℝ) :
    Integrable (fun t ↦ haarStep (y - t) • k (x - t)) := by
  exact (hk.comp_sub_left x).bdd_smul 1
    (measurable_haarStep.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ norm_haarStep_le (y - t))

/-- The integral over all cell origins is the Haar correlation at the spatial difference. -/
theorem TauCeti.integral_haarStep_smul_sub (k : ℝ → E) (x y : ℝ) :
    (∫ t, haarStep (y - t) • k (x - t)) = shiftCorrelation k (x - y) := by
  rw [← integral_sub_left_eq_self (fun t ↦ haarStep (y - t) • k (x - t)) volume y]
  simp only [sub_sub_cancel, shiftCorrelation_def]
  congr 1
  ext u
  congr 2
  ring

/-- The kernel sum has only the term belonging to the cell containing the input point. -/
theorem TauCeti.haarShiftKernel_eq_single (k : ℝ → E) (s x y : ℝ) :
    haarShiftKernel k s x y =
      haarStep (y - (s + ⌊y - s⌋)) • k (x - (s + ⌊y - s⌋)) := by
  rw [haarShiftKernel_def]
  apply tsum_eq_single
  intro n hn
  rw [haarStep_eq_zero_of_notMem, zero_smul]
  intro h
  apply hn
  rw [sub_add_eq_sub_sub] at h
  exact (Int.floor_eq_on_Ico n _ (by
    simpa only [zero_add, add_comm (1 : ℝ)] using sub_mem_Ico_iff_left.mp h)).symm

/-- The translated kernel is periodic in the grid offset. -/
theorem TauCeti.haarShiftKernel_add_one (k : ℝ → E) (s x y : ℝ) :
    haarShiftKernel k (s + 1) x y = haarShiftKernel k s x y := by
  simp only [haarShiftKernel_def]
  exact periodic_tsum_add_intCast
    (fun p : (ℝ × ℝ) × ℝ ↦ haarStep (p.1.2 - p.2) • k (p.1.1 - p.2)) (x, y) s

/-- The translated Haar-shift kernel is integrable over a unit interval of offsets. -/
theorem MeasureTheory.Integrable.integrableOn_haarShiftKernel
    [CompleteSpace E] {k : ℝ → E} (hk : Integrable k) (x y : ℝ) :
    IntegrableOn (fun s ↦ haarShiftKernel k s x y) (Ioc 0 1) := by
  exact (hk.integrable_haarStep_smul_sub x y).integrableOn_tsum_comp_add_int

/-- Averaging one translated Haar-shift generation produces its correlation convolution
kernel. The offset has uniform probability measure on the unit interval. -/
theorem MeasureTheory.Integrable.integral_haarShiftKernel
    {k : ℝ → E} (hk : Integrable k) (x y : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, haarShiftKernel k s x y) = shiftCorrelation k (x - y) := by
  simp only [haarShiftKernel_def]
  rw [(hk.integrable_haarStep_smul_sub x y).integral_tsum_comp_add_int]
  exact integral_haarStep_smul_sub k x y

/-- The action of one generation of the translated Haar shift. The input coefficient is the
integral against the unnormalized Haar step on each unit cell. -/
def TauCeti.haarShiftGeneration (k : ℝ → ℝ) (f : ℝ → E) (s x : ℝ) : E :=
  ∑' n : ℤ, k (x - (s + n)) • (∫ y, haarStep (y - (s + n)) • f y)

/-- The defining sum of a translated Haar-shift generation. -/
theorem TauCeti.haarShiftGeneration_def (k : ℝ → ℝ) (f : ℝ → E) (s x : ℝ) :
    haarShiftGeneration k f s x =
      ∑' n : ℤ, k (x - (s + n)) • (∫ y, haarStep (y - (s + n)) • f y) := (rfl)

/-- A zero generator gives the zero shift. -/
@[simp] theorem TauCeti.haarShiftGeneration_zero_left (f : ℝ → E) (s x : ℝ) :
    haarShiftGeneration 0 f s x = 0 := by
  simp [haarShiftGeneration_def]

/-- The shift sends the zero input to zero. -/
@[simp] theorem TauCeti.haarShiftGeneration_zero (k : ℝ → ℝ) (s x : ℝ) :
    haarShiftGeneration k (0 : ℝ → E) s x = 0 := by
  simp [haarShiftGeneration_def]

/-- For a unit-cell-supported generator, one generation has only the term corresponding to
the cell containing the output point. -/
theorem TauCeti.haarShiftGeneration_eq_single {k : ℝ → ℝ} (f : ℝ → E)
    (hk : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (s x : ℝ) :
    haarShiftGeneration k f s x = k (x - (s + ⌊x - s⌋)) •
      (∫ y, haarStep (y - (s + ⌊x - s⌋)) • f y) := by
  rw [haarShiftGeneration_def]
  apply tsum_eq_single
  intro n hn
  rw [hk, zero_smul]
  intro h
  apply hn
  rw [sub_add_eq_sub_sub] at h
  exact (Int.floor_eq_on_Ico n _ (by
    simpa only [zero_add, add_comm (1 : ℝ)] using sub_mem_Ico_iff_left.mp h)).symm

/-- The shift generation is periodic in the grid offset. -/
theorem TauCeti.haarShiftGeneration_add_one (k : ℝ → ℝ) (f : ℝ → E) (s x : ℝ) :
    haarShiftGeneration k f (s + 1) x = haarShiftGeneration k f s x := by
  simp only [haarShiftGeneration_def]
  exact periodic_tsum_add_intCast
    (fun p : ℝ × ℝ ↦ k (p.1 - p.2) • (∫ y, haarStep (y - p.2) • f y)) x s

private theorem MeasureTheory.Integrable.integrable_shiftGeneration_integrand
    {k : ℝ → ℝ} {f : ℝ → E}
    (hk : Integrable k) (hf : Integrable f) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ haarStep (p.2 - p.1) • (k (x - p.1) • f p.2)) := by
  exact ((hk.comp_sub_left x).smul_prod hf).bdd_smul 1
    (measurable_haarStep.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ norm_haarStep_le (p.2 - p.1))

/-- The action of a translated Haar-shift generation is integrable over the grid offset. -/
theorem MeasureTheory.Integrable.integrableOn_haarShiftGeneration
    [CompleteSpace E] {k : ℝ → ℝ} {f : ℝ → E}
    (hk : Integrable k) (hf : Integrable f) (x : ℝ) :
    IntegrableOn (fun s ↦ haarShiftGeneration k f s x) (Ioc 0 1) := by
  have h := (hk.integrable_shiftGeneration_integrand hf x).integral_prod_left
    |>.integrableOn_tsum_comp_add_int
  simp_rw [smul_comm (haarStep _), MeasureTheory.integral_smul] at h
  exact h

private theorem TauCeti.integral_haarStep_smul_smul_const [CompleteSpace E]
    (k : ℝ → ℝ) (x y : ℝ) (v : E) :
    (∫ t, haarStep (y - t) • (k (x - t) • v)) = shiftCorrelation k (x - y) • v := by
  simp only [← mul_smul, integral_smul_const]
  congr 1
  simpa only [smul_eq_mul] using integral_haarStep_smul_sub k x y

/-- The Haar correlation can be convolved with an integrable input at every point. -/
theorem MeasureTheory.Integrable.integrable_shiftCorrelation_smul
    [CompleteSpace E] {k : ℝ → ℝ} {f : ℝ → E}
    (hk : Integrable k) (hf : Integrable f) (x : ℝ) :
    Integrable (fun y ↦ shiftCorrelation k (x - y) • f y) := by
  have h := (hk.integrable_shiftGeneration_integrand hf x).integral_prod_right
  simpa only [integral_haarStep_smul_smul_const] using h

/-- For integrable inputs and generators, averaging a translated Haar-shift generation gives
convolution with the Haar correlation. No support or smoothness assumption is needed. -/
theorem MeasureTheory.Integrable.integral_haarShiftGeneration
    [CompleteSpace E] {k : ℝ → ℝ} {f : ℝ → E}
    (hk : Integrable k) (hf : Integrable f) (x : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, haarShiftGeneration k f s x) =
      ∫ y, shiftCorrelation k (x - y) • f y := by
  have hprod := hk.integrable_shiftGeneration_integrand hf x
  have heq (t : ℝ) : (∫ y, haarStep (y - t) • (k (x - t) • f y)) =
      k (x - t) • (∫ y, haarStep (y - t) • f y) := by
    rw [← MeasureTheory.integral_smul]
    congr 1
    ext y
    exact smul_comm _ _ _
  simp_rw [haarShiftGeneration_def, ← heq]
  rw [hprod.integral_prod_left.integral_tsum_comp_add_int, integral_integral_swap hprod]
  simp only [integral_haarStep_smul_smul_const]

private theorem TauCeti.haarShiftGeneration_indicator {k : ℝ → ℝ} (f : ℝ → E)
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
      · rw [haarStep_eq_zero_of_notMem hy, zero_smul, zero_smul]
  · rw [hk _ hn, zero_smul, zero_smul]

private theorem TauCeti.shiftCorrelation_smul_indicator {k : ℝ → ℝ} (f : ℝ → E)
    (hk : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (x : ℝ) :
    (fun y ↦ shiftCorrelation k (x - y) • (Icc (x - 1) (x + 1)).indicator f y) =
      (fun y ↦ shiftCorrelation k (x - y) • f y) := by
  funext y
  by_cases hy : y ∈ Icc (x - 1) (x + 1)
  · rw [indicator_of_mem hy]
  · rw [shiftCorrelation_eq_zero_of_notMem hk
      (by simp only [mem_Icc, mem_Ioo] at *; grind), zero_smul, zero_smul]

omit [NormedSpace ℝ E] in
private theorem MeasureTheory.LocallyIntegrable.integrable_indicator_Icc_of_locallyIntegrable
    {f : ℝ → E}
    (hf : LocallyIntegrable f) (x : ℝ) :
    Integrable ((Icc (x - 1) (x + 1)).indicator f) :=
  (hf.integrableOn_isCompact isCompact_Icc).integrable_indicator measurableSet_Icc

/-- The correlation of a unit-cell-supported generator can be convolved with any locally
integrable input at every point. -/
theorem MeasureTheory.Integrable.integrable_shiftCorrelation_smul_of_locallyIntegrable
    [CompleteSpace E]
    {k : ℝ → ℝ} {f : ℝ → E} (hk : Integrable k)
    (hks : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (hf : LocallyIntegrable f) (x : ℝ) :
    Integrable (fun y ↦ shiftCorrelation k (x - y) • f y) := by
  have hi := hf.integrable_indicator_Icc_of_locallyIntegrable x
  simpa only [shiftCorrelation_smul_indicator f hks] using hk.integrable_shiftCorrelation_smul hi x

/-- For locally integrable inputs, averaging a unit-cell-supported Haar shift gives convolution
with the Haar correlation, at every spatial point. -/
theorem MeasureTheory.Integrable.integral_haarShiftGeneration_of_locallyIntegrable [CompleteSpace E]
    {k : ℝ → ℝ} {f : ℝ → E} (hk : Integrable k)
    (hks : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (hf : LocallyIntegrable f) (x : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, haarShiftGeneration k f s x) =
      ∫ y, shiftCorrelation k (x - y) • f y := by
  have hi := hf.integrable_indicator_Icc_of_locallyIntegrable x
  simpa only [haarShiftGeneration_indicator f hks, shiftCorrelation_smul_indicator f hks] using
    hk.integral_haarShiftGeneration hi x

/-- A locally integrable input and an integrable generator supported on the unit cell give a
Bochner-integrable Haar shift as the grid offset varies over one period. -/
theorem MeasureTheory.Integrable.integrableOn_haarShiftGeneration_of_locallyIntegrable
    [CompleteSpace E]
    {k : ℝ → ℝ} {f : ℝ → E} (hk : Integrable k)
    (hks : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (hf : LocallyIntegrable f) (x : ℝ) :
    IntegrableOn (fun s ↦ haarShiftGeneration k f s x) (Ioc 0 1) := by
  have hi := hf.integrable_indicator_Icc_of_locallyIntegrable x
  simpa only [haarShiftGeneration_indicator f hks] using hk.integrableOn_haarShiftGeneration hi x

/-- Averaging the generation at any positive scale gives the normalized dilation of the
correlation kernel. The offset `s` is expressed in units of the cell length `r`. -/
theorem MeasureTheory.Integrable.integral_haarShiftGeneration_dilate_of_locallyIntegrable
    [CompleteSpace E]
    {k : ℝ → ℝ} {f : ℝ → E} (hk : Integrable k)
    (hks : ∀ t ∉ Ico (0 : ℝ) 1, k t = 0) (hf : LocallyIntegrable f)
    {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∫ s in Ioc (0 : ℝ) 1, haarShiftGeneration k (fun y ↦ f (r * y)) s (x / r)) =
      ∫ y, (r⁻¹ * shiftCorrelation k ((x - y) / r)) • f y := by
  have hfr : LocallyIntegrable (fun y ↦ f (r * y)) := by
    simpa only [smul_eq_mul, locallyIntegrableOn_univ] using
      (hf.locallyIntegrableOn univ).comp_smul_of_mapsTo hr.ne'
        (mapsTo_univ (fun y : ℝ ↦ r • y) univ)
  rw [hk.integral_haarShiftGeneration_of_locallyIntegrable hks hfr]
  simpa only [Module.finrank_self, pow_one, smul_eq_mul, inv_mul_eq_div, ← sub_div] using
    (integral_comp_inv_smul_smul (μ := volume) hr
      (fun z ↦ shiftCorrelation k (x / r - z)) f).symm
