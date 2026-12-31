/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Haar step on the real line

The function `TauCeti.haarStep` is one on the left half of `[0, 1)`, minus one on the
right half, and zero elsewhere. Unlike the Haar basis on the unit interval, it is defined
on the whole line, so its translates and dilates can be convolved with functions on ℝ.
It vanishes off `[0, 1)`, and so do the Haar steps `u ↦ haarStep (2 ^ d * u - i)`,
`i < 2 ^ d`, of depth `d` and every combination of them; such combinations are measurable.
The correlation `TauCeti.shiftCorrelation k` averages a normed-space-valued shift generator
against this real scalar step. It is convolution with the reflected step and preserves
integrability.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Convolution

namespace TauCeti

/-- The mean-zero Haar step supported on the half-open unit interval. -/
def haarStep (x : ℝ) : ℝ :=
  (Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ 1) x -
    (Ico (1 / 2 : ℝ) 1).indicator (fun _ ↦ 1) x

/-- The pointwise values of the Haar step. -/
theorem haarStep_apply (x : ℝ) : haarStep x =
    if 0 ≤ x ∧ x < 1 / 2 then 1 else if 1 / 2 ≤ x ∧ x < 1 then -1 else 0 := by
  simp only [haarStep, indicator, mem_Ico]
  split_ifs <;> norm_num at *; grind

/-- The Haar step is measurable. -/
@[fun_prop]
theorem measurable_haarStep : Measurable haarStep :=
  (measurable_const.indicator measurableSet_Ico).sub
    (measurable_const.indicator measurableSet_Ico)

/-- The Haar step is integrable on the real line. -/
theorem integrable_haarStep : Integrable haarStep := by
  exact (integrable_indicator_Ico_one 0 (1 / 2)).sub (integrable_indicator_Ico_one (1 / 2) 1)

/-- The integral of the Haar step is zero. -/
@[simp]
theorem integral_haarStep : ∫ x, haarStep x = 0 := by
  simp only [haarStep]
  rw [integral_sub]
  · norm_num [integral_indicator_const, Real.volume_real_Ico]
  all_goals exact integrable_indicator_Ico_one _ _

/-- The Haar step vanishes off the half-open unit interval. -/
theorem haarStep_eq_zero_of_notMem_Ico {x : ℝ} (hx : x ∉ Ico (0 : ℝ) 1) : haarStep x = 0 := by
  rw [haarStep_apply]
  simp only [mem_Ico] at hx
  split_ifs <;> grind

/-- The support of the Haar step lies in the half-open unit interval. -/
theorem support_haarStep_subset : Function.support haarStep ⊆ Ico 0 1 :=
  Function.support_subset_iff'.2 fun _ ↦ haarStep_eq_zero_of_notMem_Ico

/-- The Haar step has norm at most one everywhere. -/
theorem norm_haarStep_le (x : ℝ) : ‖haarStep x‖ ≤ 1 := by
  rw [haarStep_apply]
  split_ifs <;> norm_num

/-- The square of the Haar step is one on the half-open unit interval. -/
theorem haarStep_mul_self_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    haarStep x * haarStep x = 1 := by
  rw [haarStep_apply]
  split_ifs <;> norm_num at *
  grind [hx.1, hx.2]

section Depth

variable {d : ℕ} {c : ℕ → ℝ} {k : ℝ → ℝ}

/-- A Haar step `u ↦ haarStep (2 ^ d * u - i)` of depth `d`, with `i < 2 ^ d`, vanishes off
`[0, 1)`. -/
theorem haarStep_two_pow_mul_sub_eq_zero_of_notMem_Ico {i : ℕ} (hi : i < 2 ^ d) {u : ℝ}
    (hu : u ∉ Ico (0 : ℝ) 1) : haarStep (2 ^ d * u - i) = 0 := by
  refine haarStep_eq_zero_of_notMem_Ico fun h ↦ hu ?_
  have hi' : (i : ℝ) + 1 ≤ 2 ^ d := by exact_mod_cast hi
  constructor
  · nlinarith [h.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  · nlinarith [h.2]

/-- A combination `k u = ∑ i < 2 ^ d, c i * haarStep (2 ^ d * u - i)` of the Haar steps of
depth `d` is supported in `[0, 1)`. -/
theorem support_subset_Ico_of_eq_sum_haarStep
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i)) :
    Function.support k ⊆ Ico 0 1 := by
  intro u hu
  rw [Function.mem_support, hk] at hu
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  exact not_not.1 fun h ↦ right_ne_zero_of_mul hne
    (haarStep_two_pow_mul_sub_eq_zero_of_notMem_Ico (Finset.mem_range.1 hi) h)

/-- A combination `k u = ∑ i < 2 ^ d, c i * haarStep (2 ^ d * u - i)` of the Haar steps of
depth `d` is measurable. -/
theorem measurable_of_eq_sum_haarStep
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i)) :
    Measurable k := by
  rw [funext hk]
  fun_prop

/-- A combination of Haar steps of depth `d` is bounded pointwise by the sum of the
norms of its coefficients. -/
theorem norm_le_of_eq_sum_haarStep
    (hk : ∀ u, k u = ∑ i ∈ Finset.range (2 ^ d), c i * haarStep (2 ^ d * u - i)) (u : ℝ) :
    ‖k u‖ ≤ ∑ i ∈ Finset.range (2 ^ d), ‖c i‖ := by
  rw [hk]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, haarStep_apply]
  split_ifs <;> simp

end Depth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The correlation of a shift generator with the Haar step, with the convention
`φ(t) = ∫ h(u) k(t + u) du`. -/
def shiftCorrelation (k : ℝ → E) (t : ℝ) : E := ∫ u, haarStep u • k (t + u)

/-- The defining integral of the Haar correlation. -/
theorem shiftCorrelation_def (k : ℝ → E) (t : ℝ) :
    shiftCorrelation k t = ∫ u, haarStep u • k (t + u) := (rfl)

/-- Haar correlation is convolution with the reflected Haar step. -/
theorem shiftCorrelation_eq_convolution (k : ℝ → E) :
    shiftCorrelation k = (fun u ↦ haarStep (-u)) ⋆ k := by
  ext t
  rw [shiftCorrelation_def, convolution_def]
  simpa only [sub_eq_add_neg, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    (integral_neg_eq_self (fun u ↦ haarStep u • k (t + u)) volume).symm

/-- Correlation with the Haar step preserves integrability. -/
theorem integrable_shiftCorrelation {k : ℝ → E} (hk : Integrable k) :
    Integrable (shiftCorrelation k) := by
  rw [shiftCorrelation_eq_convolution]
  exact integrable_haarStep.comp_neg.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hk

/-- Every integrable generator has a Haar correlation of integral zero. -/
@[simp]
theorem _root_.MeasureTheory.Integrable.integral_shiftCorrelation {k : ℝ → E} (hk : Integrable k) :
    ∫ t, shiftCorrelation k t = 0 := by
  by_cases h : CompleteSpace E
  · rw [shiftCorrelation_eq_convolution, integral_convolution _ integrable_haarStep.comp_neg hk,
      integral_neg_eq_self, integral_haarStep, ContinuousLinearMap.lsmul_apply, zero_smul]
  · exact integral_of_not_completeSpace h

/-- The Haar correlation of a strongly measurable generator is strongly measurable. -/
@[fun_prop]
theorem stronglyMeasurable_shiftCorrelation {k : ℝ → E} (hk : StronglyMeasurable k) :
    StronglyMeasurable (shiftCorrelation k) := by
  rw [funext (shiftCorrelation_def k)]
  exact ((measurable_haarStep.comp measurable_snd).stronglyMeasurable.smul
    (hk.comp_measurable (measurable_fst.add measurable_snd))).integral_prod_right'

/-- Haar correlation preserves a uniform pointwise norm bound. -/
theorem norm_shiftCorrelation_le {k : ℝ → E} {M : ℝ} (hM : ∀ t, ‖k t‖ ≤ M) (t : ℝ) :
    ‖shiftCorrelation k t‖ ≤ M := by
  have hi : Integrable ((Ico (0 : ℝ) 1).indicator (fun _ ↦ M)) :=
    (integrableOn_const (C := M)).integrable_indicator measurableSet_Ico
  have hbound := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun u ↦
    show ‖haarStep u • k (t + u)‖ ≤ (Ico (0 : ℝ) 1).indicator (fun _ ↦ M) u from by
      by_cases hu : u ∈ Ico (0 : ℝ) 1
      · rw [indicator_of_mem hu, norm_smul, haarStep_apply]
        split_ifs <;> simp_all
      · simp [haarStep_eq_zero_of_notMem_Ico hu, indicator_of_notMem hu])
  simpa [shiftCorrelation_def, integral_indicator_const, Real.volume_real_Ico] using hbound

/-- A generator supported on the unit cell has Haar correlation supported in `[-1, 1]`. -/
theorem support_shiftCorrelation_subset {k : ℝ → E}
    (hks : Function.support k ⊆ Ico 0 1) :
    Function.support (shiftCorrelation k) ⊆ Icc (-1) 1 := by
  rw [shiftCorrelation_eq_convolution]
  rintro t ht
  obtain ⟨u, hu, v, hv, rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) ht
  have hu' : -u ∈ Ico (0 : ℝ) 1 := by
    by_contra h
    exact hu (haarStep_eq_zero_of_notMem_Ico h)
  have hv' := hks hv
  constructor <;> linarith [hu'.1, hu'.2, hv'.1, hv'.2]

/-- Correlation with the Haar step is the difference of the integrals over its two halves. -/
theorem shiftCorrelation_eq_intervalIntegral {k : ℝ → E} (t : ℝ)
    (hk : IntervalIntegrable (fun u ↦ k (t + u)) volume 0 1) :
    shiftCorrelation k t = (∫ u in (0 : ℝ)..(1 / 2), k (t + u)) -
      ∫ u in (1 / 2 : ℝ)..1, k (t + u) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hk
  have hiIco (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) :
      Integrable ((Ico a b).indicator (fun u ↦ k (t + u))) :=
    (hi.mono_set (fun u (hu : u ∈ Ico a b) ↦
      ⟨ha.trans hu.1, hu.2.le.trans hb⟩)).integrable_indicator measurableSet_Ico
  have hIco (a b : ℝ) (hab : a ≤ b) :
      (∫ u, (Ico a b).indicator (fun u ↦ k (t + u)) u) = ∫ u in a..b, k (t + u) := by
    simp only [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le hab]
  have hstep (u : ℝ) : haarStep u • k (t + u) =
      (Ico (0 : ℝ) (1 / 2)).indicator (fun u ↦ k (t + u)) u -
        (Ico (1 / 2 : ℝ) 1).indicator (fun u ↦ k (t + u)) u := by
    simp only [haarStep, sub_smul, indicator, ite_smul, one_smul, zero_smul]
  simp_rw [shiftCorrelation_def, hstep]
  rw [integral_sub (hiIco 0 (1 / 2) le_rfl (by norm_num))
      (hiIco (1 / 2) 1 (by norm_num) le_rfl),
    hIco 0 (1 / 2) (by norm_num), hIco (1 / 2) 1 (by norm_num)]

end TauCeti
