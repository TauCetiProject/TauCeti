/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.InformationTheory.LabelEntropy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Finite atomic entropy and Gibbs weights

A finite atomic law with distinct labels has the entropy of its weights. The exponential
Gibbs weights form a probability and attain the log-sum-exp bound. On a finite space this holds for
every measure whose point masses are the Gibbs weights
(`TauCeti.labelEntropy_add_integral_of_measureReal_singleton_eq`).
-/

public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [MeasurableSingletonClass X] in
/-- Entropy of a finite atomic law whose atoms have distinct labels. -/
theorem labelEntropy_sum_smul_dirac_of_injective {J : Type*} [Fintype J]
    (p : J → ℝ≥0) {y : J → X} {a : X → ι} (ha : Measurable a)
    (hy : Injective (a ∘ y)) :
    labelEntropy (∑ j, p j • Measure.dirac (y j)) a =
      ∑ j, Real.negMulLog (p j : ℝ) := by
  classical
  let f := a ∘ y
  let σ := ∑ j, p j • Measure.dirac (y j)
  have hmeas (i : ι) : MeasurableSet (a ⁻¹' {i}) := ha (measurableSet_singleton i)
  have hmass (i : ι) :
      σ (a ⁻¹' {i}) = ∑ j, if f j = i then (p j : ℝ≥0∞) else 0 := by
    dsimp only [σ]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ (hmeas i)]
    by_cases hj : a (y j) = i <;> simp [f, indicator, hj]
  have hhit (j : J) : σ.real (a ⁻¹' {f j}) = p j := by
    rw [measureReal_def, hmass]
    have he : (∑ k, if f k = f j then (p k : ℝ≥0∞) else 0) = p j := by
      rw [Finset.sum_eq_single j]
      · simp
      · exact fun k _ hk ↦ ite_eq_right (fun h ↦ hk (hy h))
      · simp
    rw [he, ENNReal.coe_toReal]
  have hmiss (i : ι) (hi : i ∉ Finset.univ.image f) :
      Real.negMulLog (σ.real (a ⁻¹' {i})) = 0 := by
    have h0 (j : J) : f j ≠ i := fun hj ↦ hi (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
    simp only [measureReal_def, hmass, h0, ite_false, Finset.sum_const_zero,
      ENNReal.toReal_zero, Real.negMulLog_zero]
  rw [labelEntropy_def, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun i _ hi ↦ hmiss i hi), Finset.sum_image (fun x _ y _ hxy ↦ hy hxy)]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg Real.negMulLog (hhit j)

/-- The normalized exponential weight of an element of a finite set. -/
noncomputable def gibbsFinsetWeight (s : Finset X) (W : X → ℝ) (x : s) : ℝ≥0 :=
  ⟨Real.exp (W x) / ∑ y ∈ s, Real.exp (W y), by positivity⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- The real value of a normalized exponential weight. -/
theorem gibbsFinsetWeight_coe (s : Finset X) (W : X → ℝ) (x : s) :
    (gibbsFinsetWeight s W x : ℝ) = Real.exp (W x) / ∑ y ∈ s, Real.exp (W y) := by
  unfold gibbsFinsetWeight
  rfl

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- The Gibbs weights of a nonempty finite set sum to one. -/
theorem sum_gibbsFinsetWeight {s : Finset X} (hs : s.Nonempty) (W : X → ℝ) :
    ∑ x, gibbsFinsetWeight s W x = 1 := by
  have hZ : 0 < ∑ x ∈ s, Real.exp (W x) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum, NNReal.coe_one, gibbsFinsetWeight_coe]
  rw [← Finset.sum_div, Finset.sum_coe_sort s (fun x ↦ Real.exp (W x)), div_self hZ.ne']

/-- The probability measure obtained from exponential weights on a nonempty finite set. -/
noncomputable def gibbsFinsetProbability
    (s : Finset X) (hs : s.Nonempty) (W : X → ℝ) : ProbabilityMeasure X :=
  ⟨∑ x : s, gibbsFinsetWeight s W x • Measure.dirac (x : X),
    isProbabilityMeasure_sum_smul_dirac (sum_gibbsFinsetWeight hs W) Subtype.val⟩

omit [MeasurableSingletonClass X] in
/-- The Gibbs probability is the sum of its weighted point masses. -/
theorem coe_gibbsFinsetProbability (s : Finset X) (hs : s.Nonempty) (W : X → ℝ) :
    (gibbsFinsetProbability s hs W : Measure X) =
      ∑ x : s, gibbsFinsetWeight s W x • Measure.dirac (x : X) := by
  unfold gibbsFinsetProbability
  rfl

omit [MeasurableSingletonClass X] in
/-- The Gibbs probability of a measurable set is the share of the exponential weights that it
carries. -/
theorem measureReal_gibbsFinsetProbability {s : Finset X} (hs : s.Nonempty) (W : X → ℝ) {A : Set X}
    (hA : MeasurableSet A) [DecidablePred (· ∈ A)] :
    (gibbsFinsetProbability s hs W : Measure X).real A =
      (∑ x ∈ s with x ∈ A, Real.exp (W x)) / ∑ x ∈ s, Real.exp (W x) := by
  rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_coe_sort s]
  rw [coe_gibbsFinsetProbability, measureReal_def, sum_apply,
    ENNReal.toReal_sum fun x _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : (x : X) ∈ A <;>
    simp [Measure.dirac_apply' _ hA, gibbsFinsetWeight_coe, hx]

/-- The Gibbs law attains the log-sum-exp bound when the label distinguishes the atoms. -/
theorem labelEntropy_add_integral_gibbsFinsetProbability
    {s : Finset X} (hs : s.Nonempty) {a : X → ι} (ha : Measurable a)
    (hinj : Set.InjOn a s) (W : X → ℝ) :
    labelEntropy (gibbsFinsetProbability s hs W : Measure X) a +
      (∫ x, W x ∂(gibbsFinsetProbability s hs W : Measure X)) =
        Real.log (∑ x ∈ s, Real.exp (W x)) := by
  let Z := ∑ x ∈ s, Real.exp (W x)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  let p := gibbsFinsetWeight s W
  have hp : ∑ x, p x = 1 := sum_gibbsFinsetWeight hs W
  let σ : Measure X := ∑ x : s, p x • Measure.dirac (x : X)
  have hσ : (gibbsFinsetProbability s hs W : Measure X) = σ :=
    coe_gibbsFinsetProbability s hs W
  rw [hσ]
  have hE : ∫ x, W x ∂σ = ∑ x : s, (p x : ℝ) * W x := by
    dsimp only [σ]
    rw [← Measure.sum_fintype]
    simpa only [tsum_fintype, smul_eq_mul, ENNReal.coe_toReal, ← ENNReal.smul_def] using
      (integral_sum_dirac (x := fun z : s ↦ (z : X)) (c := fun z : s ↦ (p z : ℝ≥0∞))
        (f := W) (fun _ ↦ ENNReal.coe_ne_top))
  have hj : Injective (a ∘ (Subtype.val : s → X)) := fun x y hxy ↦
    Subtype.ext (hinj x.property y.property hxy)
  rw [hE, labelEntropy_sum_smul_dirac_of_injective p ha hj, ← Finset.sum_add_distrib]
  have hid (x : s) : Real.negMulLog (p x : ℝ) + (p x : ℝ) * W x =
      (p x : ℝ) * Real.log Z := by
    simp only [p, gibbsFinsetWeight_coe, Real.negMulLog, Z]
    rw [Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    ring
  simp_rw [hid]
  rw [← Finset.sum_mul, ← NNReal.coe_sum, hp, NNReal.coe_one, one_mul]

/-- **Gibbs' formula on a finite space.** A measure whose point masses are the normalized
exponential weights `exp (W x) / ∑ y, exp (W y)` attains the log-sum-exp bound, for every label that
distinguishes the points. -/
theorem labelEntropy_add_integral_of_measureReal_singleton_eq [Fintype X] {W : X → ℝ}
    {p : Measure X} (hp : ∀ x, p.real {x} = Real.exp (W x) / ∑ y, Real.exp (W y)) {a : X → ι}
    (ha : Injective a) :
    labelEntropy p a + ∫ x, W x ∂p = Real.log (∑ x, Real.exp (W x)) := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [Measure.eq_zero_of_isEmpty p, labelEntropy_def]
  have hpG : p = gibbsFinsetProbability Finset.univ Finset.univ_nonempty W := by
    refine Measure.ext_of_singleton fun x ↦ ?_
    have hx : p.real {x} = (gibbsFinsetProbability Finset.univ Finset.univ_nonempty W :
        Measure X).real {x} := by
      have hfilter : Finset.univ.filter (· ∈ ({x} : Set X)) = {x} := by ext; simp
      rw [measureReal_gibbsFinsetProbability _ _ (measurableSet_singleton x), hfilter,
        Finset.sum_singleton, hp]
    have hpos : 0 < p.real {x} := by
      rw [hp]
      exact div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
    exact (measureReal_eq_measureReal_iff (ENNReal.toReal_pos_iff.1 hpos).2.ne).1 hx
  rw [hpG]
  exact labelEntropy_add_integral_gibbsFinsetProbability _ .of_discrete ha.injOn W

end TauCeti
