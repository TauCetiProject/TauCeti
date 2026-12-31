/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Group.ZMultiples
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Averaging a translated Haar-shift generation

A generation pairs the input with each translate of the Haar step and places the resulting
coefficient on the corresponding translate of a bounded generator supported on the unit cell.
Averaging the translation over one cell gives convolution with the Haar correlation. The
identity holds at every spatial point for locally integrable Banach-valued inputs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped Convolution ENNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The rank-one Haar shift on the cell `[a, a + 1)`, before summing over a generation. -/
def haarShiftTerm (k : ℝ → ℝ) (f : ℝ → X) (a x : ℝ) : X :=
  k (x - a) • ∫ y, haarStep (y - a) • f y

/-- Evaluation of one Haar-shift term. -/
theorem haarShiftTerm_def (k : ℝ → ℝ) (f : ℝ → X) (a x : ℝ) :
    haarShiftTerm k f a x = k (x - a) • ∫ y, haarStep (y - a) • f y := (rfl)

/-- One translated unit-scale Haar-shift generation. The generator is normally supported
on `[0, 1)`, so at each spatial point at most one term is nonzero. -/
def haarShiftGeneration (k : ℝ → ℝ) (f : ℝ → X) (a x : ℝ) : X :=
  ∑' n : ℤ, haarShiftTerm k f (a + n) x

/-- Evaluation of a translated Haar-shift generation. -/
theorem haarShiftGeneration_def (k : ℝ → ℝ) (f : ℝ → X) (a x : ℝ) :
    haarShiftGeneration k f a x = ∑' n : ℤ, haarShiftTerm k f (a + n) x := (rfl)

/-- The zero generator gives the zero Haar-shift term. -/
@[simp]
theorem haarShiftTerm_zero_left (f : ℝ → X) (a x : ℝ) :
    haarShiftTerm 0 f a x = 0 := by simp [haarShiftTerm_def]

/-- The zero input gives the zero Haar-shift term. -/
@[simp]
theorem haarShiftTerm_zero_right (k : ℝ → ℝ) (a x : ℝ) :
    haarShiftTerm k (0 : ℝ → X) a x = 0 := by simp [haarShiftTerm_def]

/-- The zero generator gives the zero Haar-shift generation. -/
@[simp]
theorem haarShiftGeneration_zero_left (f : ℝ → X) (a x : ℝ) :
    haarShiftGeneration 0 f a x = 0 := by simp [haarShiftGeneration_def]

/-- The zero input gives the zero Haar-shift generation. -/
@[simp]
theorem haarShiftGeneration_zero_right (k : ℝ → ℝ) (a x : ℝ) :
    haarShiftGeneration k (0 : ℝ → X) a x = 0 := by simp [haarShiftGeneration_def]

/-- Shifting the translation parameter by an integer leaves a generation unchanged. -/
@[simp]
theorem haarShiftGeneration_add_intCast (k : ℝ → ℝ) (f : ℝ → X) (a x : ℝ) (m : ℤ) :
    haarShiftGeneration k f (a + m) x = haarShiftGeneration k f a x := by
  simpa only [haarShiftGeneration_def, Equiv.coe_addLeft, Int.cast_add, add_assoc] using
    (Equiv.addLeft m).tsum_eq (fun n : ℤ ↦ haarShiftTerm k f (a + n) x)

private theorem haarShiftGeneration_eq_tsum_op_zmultiples (k : ℝ → ℝ) (f : ℝ → X)
    (a x : ℝ) :
    haarShiftGeneration k f a x =
      ∑' g : (AddSubgroup.zmultiples (1 : ℝ)).op, haarShiftTerm k f (g +ᵥ a) x := by
  rw [haarShiftGeneration_def, ← (intEquivOpZMultiples
    (not_isOfFinAddOrder_of_isAddTorsionFree (by norm_num : (1 : ℝ) ≠ 0))).tsum_eq]
  simp only [intEquivOpZMultiples_vadd, zsmul_eq_mul, mul_one]

private theorem integrable_shiftTerm_pair {k : ℝ → ℝ} {f : ℝ → X} {M : ℝ}
    (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1)
    (hf : LocallyIntegrable f) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ k (x - p.1) • (haarStep (p.2 - p.1) • f p.2)) := by
  let g := (Icc (x - 1) (x + 1)).indicator f
  have hg : Integrable g :=
    (hf.integrableOn_isCompact isCompact_Icc).integrable_indicator measurableSet_Icc
  have heq : (fun p : ℝ × ℝ ↦ k (x - p.1) • (haarStep (p.2 - p.1) • f p.2)) =
      (fun p : ℝ × ℝ ↦ k (x - p.1) • (haarStep (p.2 - p.1) • g p.2)) := by
    ext ⟨a, y⟩
    by_cases hk0 : k (x - a) = 0
    · simp [hk0]
    by_cases hh0 : haarStep (y - a) = 0
    · simp [hh0]
    have hx := hks hk0
    have hy : y - a ∈ Ico (0 : ℝ) 1 := by
      contrapose hh0
      simp only [haarStep_apply]
      split_ifs <;> grind
    have hyx : y ∈ Icc (x - 1) (x + 1) := by
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    simp only [g, indicator_of_mem hyx]
  rw [heq]
  have hi := hg.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ).flip
    integrable_haarStep.comp_neg
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, neg_sub] at hi
  exact hi.bdd_smul M ((hk.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ hM (x - p.1))

private theorem integral_shiftTerm_kernel (k : ℝ → ℝ) (x y : ℝ) :
    (∫ a, k (x - a) * haarStep (y - a)) = shiftCorrelation k (x - y) := by
  rw [← integral_sub_left_eq_self (fun a ↦ k (x - a) * haarStep (y - a)) volume y]
  simp only [shiftCorrelation_def, smul_eq_mul, sub_sub_cancel]
  apply integral_congr_ae
  filter_upwards with u
  have heq : x - (y - u) = x - y + u := by ring
  rw [heq, mul_comm]

variable [CompleteSpace X]

private theorem integral_shiftTerm_integrable {k : ℝ → ℝ} {f : ℝ → X} {M : ℝ}
    (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1)
    (hf : LocallyIntegrable f) (x : ℝ) :
    Integrable (fun a ↦ haarShiftTerm k f a x) ∧
      (∫ a, haarShiftTerm k f a x) = (shiftCorrelation k ⋆ f) x := by
  have hi := integrable_shiftTerm_pair hk hM hks hf x
  have heq (a : ℝ) : haarShiftTerm k f a x =
      ∫ y, k (x - a) • (haarStep (y - a) • f y) := by
    rw [haarShiftTerm_def, integral_smul]
  refine ⟨by simpa only [← heq] using hi.integral_prod_left, ?_⟩
  simp_rw [heq]
  rw [integral_integral_swap hi]
  rw [convolution_eq_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp_rw [smul_smul]
  rw [integral_smul_const, integral_shiftTerm_kernel, ContinuousLinearMap.lsmul_apply]

/-- The Haar correlation can be convolved with a locally integrable input at every point. -/
theorem convolutionExistsAt_shiftCorrelation {k : ℝ → ℝ} {f : ℝ → X} {M : ℝ}
    (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1)
    (hf : LocallyIntegrable f) (x : ℝ) :
    ConvolutionExistsAt (shiftCorrelation k) f x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  rw [convolutionExistsAt_iff_integrable_swap]
  have hi := (integrable_shiftTerm_pair hk hM hks hf x).integral_prod_right
  simpa only [smul_smul, integral_smul_const, integral_shiftTerm_kernel,
    ContinuousLinearMap.lsmul_apply] using hi

omit [CompleteSpace X] in
/-- A generator supported on the unit cell gives a zero shift term on every translate
except the one containing the evaluation point. -/
theorem haarShiftTerm_eq_zero_of_ne_floor {k : ℝ → ℝ} (hks : support k ⊆ Ico 0 1)
    (f : ℝ → X) {a x : ℝ} {n : ℤ} (hn : n ≠ ⌊x - a⌋) :
    haarShiftTerm k f (a + n) x = 0 := by
  have hk0 : k (x - (a + n)) = 0 := by
    by_contra hk0
    have hx := hks hk0
    have he : ⌊x - a⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact hn he.symm
  simp [haarShiftTerm_def, hk0]

omit [CompleteSpace X] in
/-- At each spatial point the generation is the single term on the cell containing that point.
The half-open-cell convention includes every endpoint in precisely one cell. -/
theorem haarShiftGeneration_eq_haarShiftTerm_floor {k : ℝ → ℝ} (hks : support k ⊆ Ico 0 1)
    (f : ℝ → X) (a x : ℝ) :
    haarShiftGeneration k f a x = haarShiftTerm k f (a + ⌊x - a⌋) x := by
  rw [haarShiftGeneration_def]
  exact tsum_eq_single ⌊x - a⌋ fun _ hn ↦ haarShiftTerm_eq_zero_of_ne_floor hks f hn

omit [CompleteSpace X] in
/-- Replacing the Haar step by a generator supported on the unit cell multiplies each
pointwise generation value by the generator times the Haar sign at the fractional coordinate. -/
theorem haarShiftGeneration_eq_smul_haarShiftGeneration_haarStep {k : ℝ → ℝ}
    (hks : support k ⊆ Ico 0 1) (f : ℝ → X) (a x : ℝ) :
    haarShiftGeneration k f a x =
      (k (Int.fract (x - a)) * haarStep (Int.fract (x - a))) •
        haarShiftGeneration haarStep f a x := by
  rw [haarShiftGeneration_eq_haarShiftTerm_floor hks,
    haarShiftGeneration_eq_haarShiftTerm_floor support_haarStep_subset]
  have hcoord : x - (a + ⌊x - a⌋) = Int.fract (x - a) := by
    rw [Int.fract]
    ring
  have hs := haarStep_mul_self_of_mem_Ico
    ⟨Int.fract_nonneg (x - a), Int.fract_lt_one (x - a)⟩
  simp only [haarShiftTerm_def, hcoord, smul_smul, mul_assoc, hs, mul_one]

omit [CompleteSpace X] in
/-- A bounded generator on the unit cell sends each Haar coefficient to a value bounded by
the global `Lᵖ` seminorm of the input, uniformly in the offset and spatial point. -/
theorem eNorm_haarShiftGeneration_le {k : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℝ → X} (hf : AEStronglyMeasurable f volume) (a x : ℝ) :
    ‖haarShiftGeneration k f a x‖ₑ ≤ ENNReal.ofReal M * eLpNorm f p volume := by
  rw [haarShiftGeneration_eq_haarShiftTerm_floor hks, haarShiftTerm_def, eNorm_smul]
  refine mul_le_mul' ?_ ?_
  · simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
      ENNReal.ofReal_le_ofReal (hM (x - (a + ⌊x - a⌋)))
  set b := a + (⌊x - a⌋ : ℝ)
  have heq : (∫ y, haarStep (y - b) • f y) =
      ⨍ y in Ico b (b + 1), haarStep (y - b) • f y := by
    rw [setAverage_eq, Real.volume_real_Ico]
    norm_num only [add_sub_cancel_left, max_eq_left (by norm_num : (0 : ℝ) ≤ 1),
      inv_one, one_smul]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [haarStep_eq_zero_of_notMem_Ico (by simp only [mem_Ico] at *; grind), zero_smul]
  rw [heq]
  have hb := enorm_setAverage_le (f := fun y ↦ haarStep (y - b) • f y)
    (mu := volume) (s := Ico b (b + 1)) hp
  simp only [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_one,
    ENNReal.one_rpow, one_mul] at hb
  refine hb.trans ((eLpNorm_mono_ae
    ((measurable_haarStep.comp (measurable_id.sub_const b)).aestronglyMeasurable.smul
      hf.restrict) (.of_forall fun y ↦ ?_)).trans
    (eLpNorm_restrict_le f p volume _))
  simp only [Pi.smul_apply', Function.comp_apply, id_eq, norm_smul, haarStep_apply]
  split_ifs <;> simp

omit [CompleteSpace X] in
/-- Changing the input on a null set leaves every translated Haar-shift generation unchanged.
Only integrated Haar coefficients enter the generation. -/
theorem haarShiftGeneration_congr_ae (k : ℝ → ℝ) {f g : ℝ → X}
    (hfg : f =ᵐ[volume] g) (a x : ℝ) :
    haarShiftGeneration k f a x = haarShiftGeneration k g a x := by
  simp only [haarShiftGeneration_def, haarShiftTerm_def]
  apply tsum_congr
  intro n
  congr 1
  exact integral_congr_ae (hfg.mono fun y hy ↦ by simp only [hy])

omit [CompleteSpace X] in
/-- The translation and spatial variables of a Haar-shift generation are jointly strongly
measurable. An a.e. strongly measurable input suffices because it enters only through integrals.
Only measurability of the generator is needed; no support or boundedness assumption is required. -/
theorem stronglyMeasurable_haarShiftGeneration {k : ℝ → ℝ} {f : ℝ → X}
    (hk : Measurable k) (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable (fun z : ℝ × ℝ ↦ haarShiftGeneration k f z.1 z.2) := by
  by_cases hX : CompleteSpace X
  · let := hX
    have hcoeff : StronglyMeasurable
        (fun a : ℝ ↦ ∫ y, haarStep (y - a) • hf.mk f y) :=
      (((measurable_haarStep.comp (measurable_snd.sub measurable_fst)).stronglyMeasurable).smul
        (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right'
    have h : StronglyMeasurable (fun z : ℝ × ℝ ↦
        ∑' n : ℤ, k (z.2 - (z.1 + n)) • ∫ y, haarStep (y - (z.1 + n)) • hf.mk f y) :=
      StronglyMeasurable.tsum fun n ↦
        ((hk.comp (measurable_snd.sub (measurable_fst.add_const (n : ℝ)))).stronglyMeasurable).smul
          (hcoeff.comp_measurable (measurable_fst.add_const (n : ℝ)))
    simp_rw [haarShiftGeneration_congr_ae k hf.ae_eq_mk, haarShiftGeneration_def,
      haarShiftTerm_def]
    exact h
  · simpa only [haarShiftGeneration_def, haarShiftTerm_def,
      integral_of_not_completeSpace hX, smul_zero, tsum_zero] using
        (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ × ℝ ↦ (0 : X)))

/-- The translation parameter of a Haar-shift generation is integrable over every cell,
even when the input is only locally integrable. -/
theorem integrableOn_haarShiftGeneration {k : ℝ → ℝ} {f : ℝ → X} {M : ℝ}
    (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1)
    (hf : LocallyIntegrable f) (b x : ℝ) :
    IntegrableOn (fun a ↦ haarShiftGeneration k f a x) (Ico b (b + 1)) := by
  obtain ⟨hi, _⟩ := integral_shiftTerm_integrable hk hM hks hf x
  let : MeasurableSpace (AddSubgroup.zmultiples (1 : ℝ)).op := ⊤
  have hD := isAddFundamentalDomain_Ico_op_zmultiples zero_lt_one b volume
  obtain ⟨hs, _⟩ := hD.measurePreserving_vadd_prod_count.integral_tsum hi
  apply hs.congr
  filter_upwards with a
  exact (haarShiftGeneration_eq_tsum_op_zmultiples k f a x).symm

/-- The translation average of a complete Haar-shift generation is convolution with its
correlation kernel, at every spatial point of a locally integrable input. -/
theorem integral_haarShiftGeneration {k : ℝ → ℝ} {f : ℝ → X} {M : ℝ}
    (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M) (hks : support k ⊆ Ico 0 1)
    (hf : LocallyIntegrable f) (b x : ℝ) :
    (∫ a in Ico b (b + 1), haarShiftGeneration k f a x) = (shiftCorrelation k ⋆ f) x := by
  obtain ⟨hi, hI⟩ := integral_shiftTerm_integrable hk hM hks hf x
  have hD := isAddFundamentalDomain_Ico_op_zmultiples zero_lt_one b volume
  rw [← hI, hD.integral_eq_setIntegral_tsum hi]
  apply setIntegral_congr_fun measurableSet_Ico
  intro a _
  dsimp only
  exact haarShiftGeneration_eq_tsum_op_zmultiples k f a x

/-- The translation parameter remains Bochner integrable on a cell of any positive length. -/
theorem integrableOn_haarShiftGeneration_dilate {k : ℝ → ℝ} {f : ℝ → X} {M r : ℝ}
    (hr : 0 < r) (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : support k ⊆ Ico 0 1) (hf : LocallyIntegrable f) (b x : ℝ) :
    IntegrableOn (fun a ↦ haarShiftGeneration k (fun y ↦ f (r * y)) (a / r) (x / r))
      (Ico b (b + r)) := by
  have hfr : LocallyIntegrable (fun y ↦ f (r * y)) := hf.comp_smul hr.ne'
  have hi : IntervalIntegrable (fun a ↦ haarShiftGeneration k (fun y ↦ f (r * y)) a (x / r))
      volume (b / r) ((b + r) / r) := by
    rw [add_div, div_self hr.ne',
      intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith : b / r ≤ b / r + 1)]
    exact integrableOn_haarShiftGeneration hk hM hks hfr _ _
  have hd := hi.comp_mul_right (c := r⁻¹)
  simp only [div_inv_eq_mul, div_mul_cancel₀ _ hr.ne'] at hd
  apply (intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith : b ≤ b + r)).mp
  simpa only [div_eq_mul_inv] using hd

omit [CompleteSpace X] in
/-- Dilation of a single Haar-shift term has the coefficient normalized by the cell length. -/
theorem haarShiftTerm_dilate (k : ℝ → ℝ) (f : ℝ → X) {r : ℝ} (hr : 0 < r)
    (a x : ℝ) :
    haarShiftTerm k (fun y ↦ f (r * y)) (a / r) (x / r) =
      k ((x - a) / r) • (r⁻¹ • ∫ y, haarStep ((y - a) / r) • f y) := by
  rw [haarShiftTerm_def, sub_div]
  have heq : (fun y ↦ haarStep (y - a / r) • f (r * y)) =
      (fun y ↦ haarStep ((r * y - a) / r) • f (r * y)) := by
    ext y
    rw [sub_div, mul_div_cancel_left₀ _ hr.ne']
  rw [heq, Measure.integral_comp_mul_left
    (fun y ↦ haarStep ((y - a) / r) • f y) r, abs_of_pos (inv_pos.mpr hr)]

omit [CompleteSpace X] in
/-- At scale `r`, the generation uses the cells `[a + r n, a + r (n + 1))` and the
Haar coefficients divided by `r`. -/
theorem haarShiftGeneration_dilate_eq (k : ℝ → ℝ) (f : ℝ → X) {r : ℝ}
    (hr : 0 < r) (a x : ℝ) :
    haarShiftGeneration k (fun y ↦ f (r * y)) (a / r) (x / r) =
      ∑' n : ℤ, k ((x - a) / r - n) •
        (r⁻¹ • ∫ y, haarStep ((y - a) / r - n) • f y) := by
  rw [haarShiftGeneration_def]
  apply tsum_congr
  intro n
  have ha : a / r + n = (a + r * n) / r := by field_simp
  rw [ha, haarShiftTerm_dilate k f hr]
  have heq (y : ℝ) : (y - (a + r * n)) / r = (y - a) / r - n := by
    field_simp
    ring
  simp_rw [heq]

/-- Averaging a generation on cells of length `r > 0` gives convolution with
`r⁻¹ * shiftCorrelation k (· / r)`. Rescaling the input and both coordinates in the unit
generation includes the usual division of each Haar coefficient by the cell length. -/
theorem integral_haarShiftGeneration_dilate {k : ℝ → ℝ} {f : ℝ → X} {M r : ℝ}
    (hr : 0 < r) (hk : Measurable k) (hM : ∀ t, ‖k t‖ ≤ M)
    (hks : support k ⊆ Ico 0 1) (hf : LocallyIntegrable f) (b x : ℝ) :
    (r⁻¹ • ∫ a in Ico b (b + r),
      haarShiftGeneration k (fun y ↦ f (r * y)) (a / r) (x / r)) =
        ((fun t ↦ r⁻¹ * shiftCorrelation k (t / r)) ⋆ f) x := by
  have hfr : LocallyIntegrable (fun y ↦ f (r * y)) := hf.comp_smul hr.ne'
  have hlen : (b + r) / r = b / r + 1 := by field_simp
  have hI := intervalIntegral.inv_smul_integral_comp_div (a := b) (b := b + r)
    (fun a ↦ haarShiftGeneration k (fun y ↦ f (r * y)) a (x / r)) r
  simp only [hlen, intervalIntegral.integral_of_le (le_add_of_nonneg_right hr.le),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),
    ← integral_Ico_eq_integral_Ioc] at hI
  rw [hI, integral_haarShiftGeneration hk hM hks hfr]
  rw [convolution_lsmul_swap, convolution_lsmul_swap]
  simp only [mul_smul, integral_smul]
  have heq : (fun y ↦ shiftCorrelation k (x / r - y) • f (r * y)) =
      (fun y ↦ shiftCorrelation k ((x - r * y) / r) • f (r * y)) := by
    ext y
    rw [sub_div, mul_div_cancel_left₀ _ hr.ne']
  rw [heq]
  simpa only [abs_of_pos (inv_pos.mpr hr)] using
    Measure.integral_comp_mul_left (fun y ↦ shiftCorrelation k ((x - y) / r) • f y) r

end TauCeti
