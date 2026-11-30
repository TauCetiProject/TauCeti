/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.BrownianMotion.Vector.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.HasLaw

/-!
# Basic properties of real Brownian motion

Complements Mathlib's `Mathlib.Probability.BrownianMotion.Basic` with basic unfiltered
properties and closure properties of standard real pre-Brownian and Brownian motions:

* any measure supporting a pre-Brownian motion assigns zero mass to every singleton
  (`MeasureTheory.NullSingletonClass`), since evaluation at time `1` has the nondegenerate
  Gaussian law `gaussianReal 0 1`;
* every even moment `(B s - B t) ^ (2 * m)` of a pre-Brownian increment equals
  `(2 * m - 1)‼ * dist s t ^ m`, regardless of the order of `s` and `t`;
* orthogonal linear combinations `t ↦ a * B₁ t + b * B₂ t` (`a ^ 2 + b ^ 2 = 1`) of two
  independent real pre-Brownian or Brownian motions are again pre-Brownian and Brownian.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.nullSingletonClass`: any measure supporting a pre-Brownian
  motion assigns zero mass to singletons.
* `ProbabilityTheory.IsPreBrownianReal.integral_pow_two_mul_sub`: even moments of pre-Brownian
  increments in either time order.
* `ProbabilityTheory.IsPreBrownianReal.const_mul_add_const_mul_of_indepFun`: orthogonal linear
  combinations of independent pre-Brownian motions are pre-Brownian.
* `ProbabilityTheory.IsBrownianReal.const_mul_add_const_mul_of_indepFun`: orthogonal linear
  combinations of independent Brownian motions are Brownian.
-/

public section

open MeasureTheory
open scoped Nat NNReal Matrix

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Any measure supporting a pre-Brownian motion assigns zero mass to every single sample point. -/
theorem IsPreBrownianReal.nullSingletonClass {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    NullSingletonClass P where
  measure_singleton ω := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    exact (hB.hasLaw_eval 1).measure_singleton_eq_zero ω

/-- Every even moment `(B s - B t) ^ (2 m)` of a pre-Brownian increment equals
`(2 m - 1)‼ * dist s t ^ m`, regardless of the order of `s` and `t`. -/
theorem IsPreBrownianReal.integral_pow_two_mul_sub {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (s t : ℝ≥0) (m : ℕ) :
    ∫ ω, (B s ω - B t ω) ^ (2 * m) ∂P = (2 * m - 1 : ℕ)‼ * dist s t ^ m := by
  have h := (hB.hasLaw_sub s t).integral_comp (f := fun x : ℝ ↦ x ^ (2 * m)) (by fun_prop)
  have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (nndist s t) m
  simp only [sub_zero, coe_nndist] at hm
  simpa only [Function.comp_apply, Pi.sub_apply, mul_comm] using h.trans hm

private lemma iIndepFun_fin_two_of_indepFun {B₁ B₂ : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P]
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P) :
    iIndepFun (fun (i : Fin 2) ω t ↦ ![B₁, B₂] i t ω) P :=
  (iIndepFun_iff _ _ _).2 fun s f hf ↦ by
    rcases (by decide : ∀ t : Finset (Fin 2), (t = ∅ ∨ t = {0} ∨ t = {1}) ∨ t = {0, 1}) s with
      h | rfl
    · rcases h with rfl | rfl | rfl <;> simp
    · rw [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_pair (by decide)]
      exact (Indep_iff ..).1 ((IndepFun_iff_Indep ..).1 hind) _ _
        (hf 0 (by simp)) (hf 1 (by simp))

/-- An orthogonal linear combination `t ↦ a * B₁ t + b * B₂ t` (`a ^ 2 + b ^ 2 = 1`) of two
independent real pre-Brownian motions is a real pre-Brownian motion. -/
theorem IsPreBrownianReal.const_mul_add_const_mul_of_indepFun {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsPreBrownianReal (fun t ω ↦ a * B₁ t ω + b * B₂ t ω) P := by
  have := (hB₁.hasLaw_eval 0).isProbabilityMeasure
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![a, b]
  have hA : A * Aᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simpa [A, Matrix.mul_apply, sq] using hab
  have hvec : TauCeti.Probability.IsPreBrownianVector ![B₁, B₂] P :=
    ⟨Fin.forall_fin_two.2 ⟨hB₁, hB₂⟩, iIndepFun_fin_two_of_indepFun hind⟩
  convert (hvec.mulVec_of_mul_transpose_eq_one hA).isPreBrownianReal 0 using 1
  ext t ω; simp [A, Matrix.mulVec, dotProduct]

/-- An orthogonal linear combination `t ↦ a * B₁ t + b * B₂ t` (`a ^ 2 + b ^ 2 = 1`) of two
independent real Brownian motions is a real Brownian motion. -/
theorem IsBrownianReal.const_mul_add_const_mul_of_indepFun {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (hB₁ : IsBrownianReal B₁ P) (hB₂ : IsBrownianReal B₂ P)
    (hind : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    IsBrownianReal (fun t ω ↦ a * B₁ t ω + b * B₂ t ω) P := by
  have := (hB₁.hasLaw_eval 0).isProbabilityMeasure
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![a, b]
  have hA : A * Aᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simpa [A, Matrix.mul_apply, sq] using hab
  have hvec : TauCeti.Probability.IsBrownianVector ![B₁, B₂] P :=
    .of_isBrownianReal (Fin.forall_fin_two.2 ⟨hB₁, hB₂⟩) (iIndepFun_fin_two_of_indepFun hind)
  convert (hvec.mulVec_of_mul_transpose_eq_one hA).isBrownianReal 0 using 1
  ext t ω; simp [A, Matrix.mulVec, dotProduct]

end ProbabilityTheory
