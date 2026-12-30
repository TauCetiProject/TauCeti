/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.Basic

/-!
# Dependent displacements inside one family

The root has two children which always share a fair random sign. Since the whole family is
sampled at once, the first population is `2 δ₁` or `2 δ₋₁`, each with probability one half.
Sampling the two signs independently instead gives `δ₁ + δ₋₁` with probability one half, and
`2 δ₁` or `2 δ₋₁` with probability one quarter each.
-/

public section

open MeasureTheory TauCeti.BranchingRandomWalk

namespace TauCeti.Examples.BranchingRandomWalk

/-- Two children at a common displacement `s`, all other slots empty. -/
def twins (s : ℝ) : Family := fun i ↦ if i < 2 then some s else none

/-- The environment carrying the same family at every address. -/
def constEnv (f : Family) : Environment := fun _ ↦ f

/-- Twins at a common displacement give a double unit mass there in the first population. -/
theorem population_one_twins (s : ℝ) :
    population 1 (constEnv (twins s)) = 2 • Measure.dirac s := by
  ext t ht
  have h : {i | ∃ x ∈ t, twins s i = some x} = {i | s ∈ t ∧ (i = 0 ∨ i = 1)} := by
    ext (_ | _ | i) <;> simp [twins]
  rw [population_one, constEnv, childMeasure_apply, h]
  by_cases hs : s ∈ t <;> simp [hs, ht, Set.ofPred_or, Set.encard_pair]

/-- Twins at displacement `1` or `-1`, with probability one half each. -/
noncomputable def sharedSign : Measure Family :=
  (1 / 2 : ENNReal) • (Measure.dirac (twins 1) + Measure.dirac (twins (-1)))

instance : IsProbabilityMeasure sharedSign := by
  constructor
  simp [sharedSign, ENNReal.inv_two_add_inv_two]

/-- The first population is `2 δ₁` or `2 δ₋₁`, each with probability one half. -/
example :
    (fieldLaw sharedSign).map (population 1) =
      (1 / 2 : ENNReal) • (Measure.dirac (2 • Measure.dirac (1 : ℝ)) +
        Measure.dirac (2 • Measure.dirac (-1 : ℝ))) := by
  have hc : Measurable constEnv := measurable_pi_iff.2 fun _ ↦ measurable_id
  have hm := (measurable_population 1).comp hc
  have hpop : population 1 = (population 1 ∘ constEnv) ∘ fun ω : Environment ↦ ω [] := by
    ext1 ω
    simp [population_one, constEnv]
  rw [hpop, ← Measure.map_map hm (measurable_pi_apply _), fieldLaw_map_eval, sharedSign,
    Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm]
  simp [Measure.map_dirac' hm, population_one_twins]

/-- Two children, the first at displacement `x` and the second at displacement `y`, all other
slots empty. -/
private def pair (x y : ℝ) : Family :=
  fun i ↦ if i = 0 then some x else if i = 1 then some y else none

/-- The point measure of a pair of children is the sum of the unit masses at their
displacements. -/
private theorem childMeasure_pair (x y : ℝ) :
    childMeasure (pair x y) = Measure.dirac x + Measure.dirac y := by
  ext t ht
  have h : {i | ∃ z ∈ t, pair x y i = some z} = {i | i = 0 ∧ x ∈ t} ∪ {i | i = 1 ∧ y ∈ t} := by
    ext (_ | _ | i) <;> simp [pair]
  rw [childMeasure_apply, h, Set.encard_union_eq (by simp +contextual [Set.disjoint_left])]
  by_cases hx : x ∈ t <;> by_cases hy : y ∈ t <;> simp [hx, hy, ht]

/-- Two children at independent fair signs. -/
private noncomputable def independentSigns : Measure Family :=
  (1 / 4 : ENNReal) • (Measure.dirac (pair 1 1) + Measure.dirac (pair 1 (-1)) +
    Measure.dirac (pair (-1) 1) + Measure.dirac (pair (-1) (-1)))

private instance : IsProbabilityMeasure independentSigns := by
  constructor
  have h4 : (1 : ENNReal) + 1 + 1 + 1 = 4 := by norm_num
  simp only [independentSigns, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [h4, one_div, ENNReal.inv_mul_cancel four_ne_zero ENNReal.ofNat_ne_top]

/-- With independent signs, the first population is `δ₁ + δ₋₁` with probability one half, and
`2 δ₁` or `2 δ₋₁` with probability one quarter each. -/
example :
    (fieldLaw independentSigns).map (population 1) =
      (1 / 4 : ENNReal) • (Measure.dirac (2 • Measure.dirac (1 : ℝ)) +
        2 • Measure.dirac (Measure.dirac (1 : ℝ) + Measure.dirac (-1)) +
        Measure.dirac (2 • Measure.dirac (-1 : ℝ))) := by
  rw [fieldLaw_map_population_one, independentSigns,
    Measure.map_smul _ measurable_childMeasure.aemeasurable]
  simp only [Measure.map_add _ _ measurable_childMeasure,
    Measure.map_dirac' measurable_childMeasure, childMeasure_pair, two_smul]
  rw [add_comm (Measure.dirac (-1 : ℝ)) (Measure.dirac 1)]
  abel_nf

end TauCeti.Examples.BranchingRandomWalk
