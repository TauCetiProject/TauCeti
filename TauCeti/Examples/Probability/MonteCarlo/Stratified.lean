/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MonteCarlo.Stratified
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Tactic.NormNum

/-!
# Stratified sampling of the uniform law on two halves of the unit interval

The uniform law on `(0, 1]` is cut at `1/2` and the observable is the identity. Each stratum has
weight `1/2` and conditional variance `1/48`.

* One point in each half, which is both proportional and Neyman allocation, gives variance `1/96`,
  against `1/24` for the mean of two independent points of the whole law
  (`TauCeti.Examples.variance_stratifiedEstimator_halves`).
* All `N` points in the upper half give variance `1/(192 N)`, a quarter of Neyman's bound
  `1/(48 N)`: the bound needs every stratum of nonzero weight to be sampled
  (`TauCeti.Examples.variance_stratifiedEstimator_missing_half`).

A last example computes the mean `3/2` and the variance `5/4` on a space of four points.
-/

public section

open MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

namespace TauCeti.Examples

/-- The two halves of the unit interval: `false` up to `1/2`, `true` above. -/
noncomputable def half (x : ℝ) : Bool := decide (1 / 2 < x)

/-- The left endpoint of a half. -/
noncomputable def halfLeft (h : Bool) : ℝ := if h then 1 / 2 else 0

theorem measurableSet_half (h : Bool) : MeasurableSet (half ⁻¹' {h}) := by
  cases h
  · simpa [half, preimage, Iic] using measurableSet_Iic (a := (1 / 2 : ℝ))
  · simpa [half, preimage, Ioi] using measurableSet_Ioi (a := (1 / 2 : ℝ))

private theorem inter_half (h : Bool) :
    Ioc 0 1 ∩ half ⁻¹' {h} = Ioc (halfLeft h) (halfLeft h + 1 / 2) := by
  ext x
  cases h <;> simp only [half, halfLeft, mem_inter_iff, mem_Ioc, mem_preimage, mem_singleton_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, not_lt, ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> try refine ⟨?_, ?_⟩
  all_goals linarith [h.1, h.2]

private theorem uniformMeasure_eq_cond (a b : ℝ) : uniformMeasure a b = volume[|Ioc a b] := by
  rw [uniformMeasure_eq_smul, ProbabilityTheory.cond, Real.volume_Ioc]

/-- The uniform law conditioned on a half is the uniform law on that half. -/
theorem uniformMeasure_cond_half (h : Bool) :
    (uniformMeasure 0 1)[|half ⁻¹' {h}] = uniformMeasure (halfLeft h) (halfLeft h + 1 / 2) := by
  rw [uniformMeasure_eq_cond, uniformMeasure_eq_cond,
    cond_cond_eq_cond_inter' measurableSet_Ioc
    (measurableSet_half h) measure_Ioc_lt_top.ne, inter_half]

theorem stratumWeight_half (h : Bool) : stratumWeight (uniformMeasure 0 1) half h = 1 / 2 := by
  rw [stratumWeight_def, uniformMeasure_eq_cond, measureReal_def, cond_apply measurableSet_Ioc,
    inter_half]
  norm_num

theorem variance_cond_half (h : Bool) :
    Var[id; (uniformMeasure 0 1)[|half ⁻¹' {h}]] = 1 / 48 := by
  rw [uniformMeasure_cond_half, variance_id_uniformMeasure (by linarith)]
  ring

theorem memLp_id_uniformMeasure_zero_one : MemLp id 2 (uniformMeasure 0 1) := by
  have := isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
  simpa [abs_of_pos hx.1] using hx.2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Bool × ℕ → Ω → ℝ}

/-- One point in each half has the correct mean `1/2` and variance `1/96`, a quarter of the
variance `1/24` of the mean of two independent uniform points. -/
theorem variance_stratifiedEstimator_halves
    (hX : ∀ k, HasLaw (X k) (uniformMeasure 0 1)[|half ⁻¹' {k.1}] P) (hindep : iIndepFun X P) :
    ∫ ω, stratifiedEstimator (uniformMeasure 0 1) half id (fun _ ↦ 1) X ω ∂P = 1 / 2 ∧
      Var[stratifiedEstimator (uniformMeasure 0 1) half id (fun _ ↦ 1) X; P] = 1 / 96 ∧
      Var[id; uniformMeasure 0 1] / 2 = 1 / 24 := by
  have := isProbabilityMeasure_uniformMeasure (zero_lt_one' ℝ)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_stratifiedEstimator measurableSet_half
      (memLp_id_uniformMeasure_zero_one.integrable one_le_two) (by simp) fun k _ ↦ hX k]
    simp [integral_id_uniformMeasure]
  · rw [variance_stratifiedEstimator_of_proportional (N := 2) (by simp [stratumWeight_half])
      memLp_id_uniformMeasure_zero_one (fun k _ ↦ hX k) fun k _ l _ hkl ↦ hindep.indepFun hkl]
    simp only [stratumWeight_half, variance_cond_half, Fintype.sum_bool]
    norm_num
  · rw [variance_id_uniformMeasure zero_le_one]
    norm_num

/-- One point in each half attains Neyman's bound. -/
theorem variance_stratifiedEstimator_halves_eq_neyman
    (hX : ∀ k, HasLaw (X k) (uniformMeasure 0 1)[|half ⁻¹' {k.1}] P) (hindep : iIndepFun X P) :
    Var[stratifiedEstimator (uniformMeasure 0 1) half id (fun _ ↦ 1) X; P] =
      (∑ h, stratumWeight (uniformMeasure 0 1) half h *
        √Var[id; (uniformMeasure 0 1)[|half ⁻¹' {h}]]) ^ 2 / (∑ _h : Bool, 1 : ℕ) := by
  refine (variance_stratifiedEstimator_eq_sq_sum_iff (by simp) memLp_id_uniformMeasure_zero_one
    (fun k _ ↦ hX k) fun k _ l _ hkl ↦ hindep.indepFun hkl).2 fun h ↦ ?_
  simp only [stratumWeight_half, variance_cond_half, Fintype.sum_bool]
  push_cast
  ring

/-- With all `N` points in the upper half the variance is `1/(192 N)`, below Neyman's bound, which
would be `1/(48 N)`. -/
theorem variance_stratifiedEstimator_missing_half (N : ℕ)
    (hX : ∀ k, HasLaw (X k) (uniformMeasure 0 1)[|half ⁻¹' {k.1}] P) (hindep : iIndepFun X P) :
    Var[stratifiedEstimator (uniformMeasure 0 1) half id (fun h ↦ if h then N else 0) X; P] =
        1 / (192 * N) ∧
      (∑ h, stratumWeight (uniformMeasure 0 1) half h *
        √Var[id; (uniformMeasure 0 1)[|half ⁻¹' {h}]]) ^ 2 / N = 1 / (48 * N) := by
  constructor
  · rw [variance_stratifiedEstimator memLp_id_uniformMeasure_zero_one (fun k _ ↦ hX k)
      fun k _ l _ hkl ↦ hindep.indepFun hkl]
    simp only [stratumWeight_half, variance_cond_half, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Nat.cast_zero, div_zero, add_zero]
    rw [one_div (192 * (N : ℝ)), mul_inv]
    ring
  · simp only [stratumWeight_half, variance_cond_half, Fintype.sum_bool]
    rw [← add_mul, mul_pow, Real.sq_sqrt (by norm_num), one_div (48 * (N : ℝ)), mul_inv]
    ring

/-- An observable that is constant on each stratum is estimated without error. -/
theorem variance_stratifiedEstimator_of_factorsThrough {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] {Q : Measure α} {s : α → ι} {n : ι → ℕ} {Y : ι × ℕ → Ω → α} {g : ι → ℝ}
    (hs : ∀ h, MeasurableSet (s ⁻¹' {h})) (hf : MemLp (fun x ↦ g (s x)) 2 Q)
    (hY : ∀ k, HasLaw (Y k) Q[|s ⁻¹' {k.1}] P) (hindep : iIndepFun Y P) :
    Var[stratifiedEstimator Q s (fun x ↦ g (s x)) n Y; P] = 0 := by
  rw [variance_stratifiedEstimator hf (fun k _ ↦ hY k) fun k _ l _ hkl ↦ hindep.indepFun hkl]
  refine Finset.sum_eq_zero fun h _ ↦ ?_
  have hc : (fun x ↦ g (s x)) =ᵐ[Q[|s ⁻¹' {h}]] fun _ ↦ g h := by
    filter_upwards [ae_cond_mem (hs h)] with x hx
    rw [show s x = h from hx]
  have := (hY (h, 0)).isProbabilityMeasure_iff.1 ‹_›
  rw [variance_congr hc]
  simp [variance_eq_integral aemeasurable_const]

/-! ### A space of four points -/

/-- The probability masses `1/6, 1/3, 1/4, 1/4` of the four points. -/
noncomputable def fourMass : Fin 4 → ℝ := ![1 / 6, 1 / 3, 1 / 4, 1 / 4]

/-- The law on four points with masses `1/6, 1/3, 1/4, 1/4`. -/
noncomputable def fourLaw : Measure (Fin 4) :=
  ∑ i, ENNReal.ofReal (fourMass i) • Measure.dirac i

/-- The observable `2, -1, 5, 1` on the four points. -/
def fourObs : Fin 4 → ℝ := ![2, -1, 5, 1]

/-- The strata `{0, 1}` and `{2, 3}`. -/
def fourStratum : Fin 4 → Fin 2 := ![0, 0, 1, 1]

private theorem fourLaw_real (i : Fin 4) : fourLaw.real {i} = fourMass i := by
  have h0 : 0 ≤ fourMass i := by fin_cases i <;> norm_num [fourMass]
  rw [fourLaw, measureReal_def, sum_apply, Finset.sum_eq_single i]
  · simp [h0]
  · intro j _ hj
    simp [hj]
  · simp

instance : IsProbabilityMeasure fourLaw := by
  constructor
  rw [fourLaw, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by fin_cases i <;> norm_num [fourMass]]
  norm_num [fourMass, Fin.sum_univ_four]

private theorem integral_cond_fourStratum (g : Fin 4 → ℝ) (h : Fin 2) :
    ∫ x, g x ∂fourLaw[|fourStratum ⁻¹' {h}] =
      (stratumWeight fourLaw fourStratum h)⁻¹ *
        ∑ i, fourMass i * (fourStratum ⁻¹' {h}).indicator g i := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    ← integral_indicator (MeasurableSet.of_discrete),
    integral_fintype .of_finite, ENNReal.toReal_inv, stratumWeight_def, measureReal_def]
  simp only [fourLaw_real, smul_eq_mul]

private theorem stratumWeight_four (h : Fin 2) : stratumWeight fourLaw fourStratum h = 1 / 2 := by
  have h1 : stratumWeight fourLaw fourStratum h =
      ∑ i, fourMass i * (fourStratum ⁻¹' {h}).indicator (fun _ ↦ 1) i := by
    rw [stratumWeight_def, ← integral_indicator_one MeasurableSet.of_discrete,
      integral_fintype .of_finite]
    simp only [fourLaw_real, smul_eq_mul]
    rfl
  rw [h1]
  fin_cases h <;> norm_num [Fin.sum_univ_four, fourMass, fourStratum, indicator]

private theorem variance_cond_fourStratum (h : Fin 2) :
    Var[fourObs; fourLaw[|fourStratum ⁻¹' {h}]] = ![2, 4] h := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, integral_cond_fourStratum,
    integral_cond_fourStratum, stratumWeight_four]
  fin_cases h <;> norm_num [Fin.sum_univ_four, fourMass, fourStratum, fourObs, indicator]

/-- Two points in the first stratum and one in the second estimate the mean `3/2` with
variance `5/4`. -/
theorem integral_variance_stratifiedEstimator_four {Y : Fin 2 × ℕ → Ω → Fin 4}
    (hY : ∀ k, HasLaw (Y k) fourLaw[|fourStratum ⁻¹' {k.1}] P) (hindep : iIndepFun Y P) :
    ∫ ω, stratifiedEstimator fourLaw fourStratum fourObs ![2, 1] Y ω ∂P = 3 / 2 ∧
      Var[stratifiedEstimator fourLaw fourStratum fourObs ![2, 1] Y; P] = 5 / 4 := by
  constructor
  · rw [integral_stratifiedEstimator (fun _ ↦ .of_discrete) .of_finite
      (fun h _ ↦ by fin_cases h <;> simp) fun k _ ↦ hY k, integral_fintype .of_finite]
    simp only [fourLaw_real, smul_eq_mul]
    norm_num [Fin.sum_univ_four, fourMass, fourObs]
  · rw [variance_stratifiedEstimator .of_discrete (fun k _ ↦ hY k)
      fun k _ l _ hkl ↦ hindep.indepFun hkl]
    simp only [stratumWeight_four, variance_cond_fourStratum, Fin.sum_univ_two]
    norm_num

end TauCeti.Examples
