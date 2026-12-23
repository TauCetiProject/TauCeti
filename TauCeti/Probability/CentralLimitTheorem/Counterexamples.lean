/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CentralLimitTheorem.McLeish
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# A Rademacher counterexample for McLeish's hypotheses

The one-entry rows `X n 0 = ε`, where `ε` is a fair sign, have sums of squares equal to one and
row sums with the fixed two-point Rademacher law. Their row maxima are also constantly one, so they
do not tend to zero in probability. The row sums therefore cannot converge to the standard
Gaussian law. This is the first counterexample in the martingale central-limit-theorem roadmap and
shows why the small-row-maximum hypothesis in McLeish's theorem is necessary.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set Complex
open TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace Probability

/-- A fair sign on the two-point sample space. -/
def rademacher (ω : Bool) : ℝ := if ω then 1 else -1

@[simp]
theorem rademacher_true : rademacher true = 1 := by
  simp [rademacher]

@[simp]
theorem rademacher_false : rademacher false = -1 := by
  simp [rademacher]

private lemma uniformOn_bool_true :
    (uniformOn (Set.univ : Set Bool)).real {true} = (1 / 2 : ℝ) := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  norm_num

private lemma uniformOn_bool_false :
    (uniformOn (Set.univ : Set Bool)).real {false} = (1 / 2 : ℝ) := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton]
  norm_num

/-- The Rademacher law is centred. -/
theorem integral_rademacher :
    ∫ ω : Bool, rademacher ω ∂(uniformOn (Set.univ : Set Bool)) = 0 := by
  rw [integral_fintype (by fun_prop)]
  simp only [Fintype.sum_bool, smul_eq_mul]
  rw [uniformOn_bool_true, uniformOn_bool_false]
  simp [rademacher]

/-- The one-entry Rademacher array, with all entries after index zero set to zero. -/
def rademacherArray (_n j : ℕ) (ω : Bool) : ℝ := if j = 0 then rademacher ω else 0

@[simp]
theorem rademacherArray_zero (n : ℕ) (ω : Bool) : rademacherArray n 0 ω = rademacher ω := by
  simp [rademacherArray]

@[simp]
theorem rademacherArray_of_pos {n j : ℕ} (hj : 0 < j) (ω : Bool) :
    rademacherArray n j ω = 0 := by
  simp [rademacherArray, Nat.ne_of_gt hj]

/-- Every row sum of the one-entry Rademacher array is the same fair sign. -/
theorem sum_rademacherArray (n : ℕ) (ω : Bool) :
    ∑ j ∈ range 1, rademacherArray n j ω = rademacher ω := by
  simp [rademacherArray]

/-- Every row of the one-entry Rademacher array has sum of squares equal to one. -/
theorem sum_sq_rademacherArray (n : ℕ) (ω : Bool) :
    ∑ j ∈ range 1, rademacherArray n j ω ^ 2 = 1 := by
  simp [rademacherArray, rademacher]

/-- The row maximum of the one-entry Rademacher array, written as a real number. -/
def rademacherRowMax (n : ℕ) (ω : Bool) : ℝ :=
  ((range 1).sup fun j ↦ ‖rademacherArray n j ω‖₊ : ℝ≥0)

@[simp]
theorem rademacherRowMax_eq_one (n : ℕ) (ω : Bool) : rademacherRowMax n ω = 1 := by
  simp [rademacherRowMax, rademacherArray]
  by_cases h : ω <;> simp [rademacher, h]

/-- The filtration that reveals the fair sign at time one. -/
def rademacherFiltration (_n : ℕ) : Filtration ℕ (⊤ : MeasurableSpace Bool) where
  seq i := if i = 0 then ⊥ else ⊤
  mono' := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      simp
    · by_cases hj : j = 0
      · omega
      · simp [hi, hj]
  le' := by
    intro i
    exact le_top

/-- The Rademacher rows form a martingale difference array for this filtration. -/
theorem isMartingaleDiffArray_rademacher :
    IsMartingaleDiffArray (uniformOn (Set.univ : Set Bool))
      (fun n ↦ rademacherFiltration n) (fun _ ↦ 1) rademacherArray := by
  constructor
  · intro n j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [show rademacherFiltration n 1 = ⊤ by rfl]
    fun_prop
  · intro n j hj
    have hj0 : j = 0 := by omega
    subst j
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with ω
    by_cases hω : ω <;> simp [rademacherArray, rademacher, hω]
  · intro n j hj
    have hj0 : j = 0 := by omega
    subst j
    rw [show rademacherFiltration n 0 = ⊥ by rfl, condExp_bot]
    have hfun : (fun x : Bool => rademacherArray n 0 x) = rademacher := by
      funext x
      simp
    rw [hfun, integral_rademacher]
    filter_upwards [] with _ω
    rfl

/-- The Rademacher row maxima do not converge to zero in probability. -/
theorem not_tendstoInMeasure_rademacherRowMax :
    ¬ TendstoInMeasure (uniformOn (Set.univ : Set Bool))
      (fun n ω ↦ rademacherRowMax n ω) atTop 0 := by
  intro h
  have ht := (tendstoInMeasure_iff_norm.1 h) 1 one_pos
  have hevent (n : ℕ) :
      {x : Bool | (1 : ℝ) ≤ ‖rademacherRowMax n x - (0 : Bool → ℝ) x‖} = Set.univ := by
    ext x
    simp [rademacherRowMax_eq_one]
  have ht' : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop (𝓝 0) := by
    convert ht using 1
    funext n
    rw [hevent n, measure_univ]
  have heq := tendsto_nhds_unique ht' tendsto_const_nhds
  norm_num at heq

private lemma charFun_rademacher_pi :
    charFun ((uniformOn (Set.univ : Set Bool)).map rademacher) Real.pi = -1 := by
  have hcont : Continuous (fun x : ℝ ↦ Complex.exp (Real.pi * x * I)) := by fun_prop
  have hmap := integral_map (μ := uniformOn (Set.univ : Set Bool)) (φ := rademacher)
    (f := fun x : ℝ ↦ Complex.exp (Real.pi * x * I)) (by fun_prop)
    hcont.aestronglyMeasurable
  rw [charFun_apply_real, hmap]
  have hi : Integrable (fun x : Bool ↦ Complex.exp (Real.pi * rademacher x * I))
      (uniformOn (Set.univ : Set Bool)) :=
    Integrable.of_bound (by fun_prop) 1 (by
      filter_upwards [] with x
      simp [rademacher, Complex.norm_exp])
  rw [integral_fintype hi]
  simp only [Fintype.sum_bool]
  rw [uniformOn_bool_true, uniformOn_bool_false]
  norm_num [rademacher, Real.pi_ne_zero]

/-- The fixed Rademacher row sums do not converge in law to the standard Gaussian. -/
theorem not_tendstoInDistribution_rademacher_to_gaussian :
    ¬ TendstoInDistribution (fun _ : ℕ ↦ rademacher) atTop id
      (fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) (gaussianReal 0 1) := by
  intro h
  have ht := (h.tendsto_charFun Real.pi).norm
  rw [Measure.map_id] at ht
  have heq : ‖charFun (gaussianReal 0 1) Real.pi‖ = 1 := by
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun _ ↦ by
      rw [charFun_rademacher_pi]
      norm_num)
  norm_num [charFun_gaussianReal, Complex.norm_exp, Real.exp_eq_one_iff] at heq
  have heq' : Real.pi ^ 2 = 0 := by exact_mod_cast heq
  nlinarith [Real.pi_pos]

end Probability

end TauCeti
