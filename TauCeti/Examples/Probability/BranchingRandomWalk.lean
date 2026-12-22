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
Sampling the two displacements independently would instead give `δ₁ + δ₋₁` with probability
one half.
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
  rw [population_one, Measure.sum_apply _ ht, tsum_eq_sum (s := Finset.range 2)]
  · simp [constEnv, twins, Finset.sum_range_succ, two_smul]
  · intro i hi
    have hi2 : ¬ i < 2 := by simpa using hi
    simp [constEnv, twins, hi2]

/-- Twins at displacement `1` or `-1`, with probability one half each. -/
noncomputable def sharedSign : Measure Family :=
  (1 / 2 : ENNReal) • (Measure.dirac (twins 1) + Measure.dirac (twins (-1)))

instance : IsProbabilityMeasure sharedSign := by
  constructor
  simp only [sharedSign, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    measure_univ, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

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
    Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm, Function.comp_apply, Function.comp_apply, population_one_twins,
    population_one_twins]

end TauCeti.Examples.BranchingRandomWalk
