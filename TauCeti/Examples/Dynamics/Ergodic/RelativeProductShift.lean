/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Predecessor

/-!
# The relative self-product over the one-sided fair shift is not invariant

The invariance of the relatively independent product
(`TauCeti.IsFactorMapSMul.relativeSelfJoining_measurePreserving`) is a statement about group
actions. This file checks that it fails for the endomorphism factor `π = shift` of the one-sided
fair-coin shift `(ℕ → Bool, fairBernoulli)`, which distinguishes monoid joinings from the
group-relative construction.

The disintegration of `fairBernoulli` over the shift is the predecessor kernel: over `y`, the two
paths `false :: y` and `true :: y` with weight `1/2` each
(`TauCeti.MeasureEntropyExamples.condDistrib_shift_fairBernoulli`). So the relative self-product
`λ = relativeSelfJoining (shift Bool) fairBernoulli` is the law of `(b :: y, b' :: y)` with
`y` a fair path and `b`, `b'` independent fair bits
(`TauCeti.MeasureEntropyExamples.relativeSelfJoining_shift_fairBernoulli`). Applying the shift in
both coordinates forgets `b` and `b'`, and carries `λ` to the diagonal measure
(`TauCeti.MeasureEntropyExamples.map_prodMap_shift_relativeSelfJoining`, the shift case of
`TauCeti.map_prodMap_relativeSelfJoining`). The first coordinates
differ with probability `1/2` under `λ` and never under the diagonal measure, so `shift × shift`
does not preserve `λ`
(`TauCeti.MeasureEntropyExamples.not_measurePreserving_prodMap_shift_relativeSelfJoining`).

## Main results

* `TauCeti.MeasureEntropyExamples.map_prodMap_shift_relativeSelfJoining`: the shift in both
  coordinates carries the relative self-product to the diagonal measure.
* `TauCeti.MeasureEntropyExamples.not_measurePreserving_prodMap_shift_relativeSelfJoining`: the
  relative self-product over the shift is not invariant under the shift in both coordinates.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- The relative self-product of the one-sided fair shift over itself is the law of
`(b :: y, b' :: y)` for a fair path `y` and independent fair bits `b`, `b'`: the composition of
the fair Bernoulli law with the square of the predecessor kernel. -/
theorem relativeSelfJoining_shift_fairBernoulli :
    relativeSelfJoining (shift Bool) fairBernoulli =
      (fairBernoulliPredecessorKernel ×ₖ fairBernoulliPredecessorKernel) ∘ₘ fairBernoulli := by
  rw [relativeSelfJoining_def, relativeIndependentJoining_eq_comp
    measurePreserving_shift_fairBernoulli]
  refine Measure.comp_congr ?_
  filter_upwards [condDistrib_shift_fairBernoulli] with y hy
  rw [Kernel.prod_apply, Kernel.prod_apply, factorDisintegration_def, hy]

/-- **The shift in both coordinates carries the relative self-product to the diagonal.** For the
one-sided fair shift, `(shift × shift)_* λ` is the diagonal coupling of `fairBernoulli`, where `λ`
is the relative self-product of `fairBernoulli` over the shift. -/
theorem map_prodMap_shift_relativeSelfJoining :
    (relativeSelfJoining (shift Bool) fairBernoulli).map (Prod.map (shift Bool) (shift Bool)) =
      fairBernoulli.diagonalCoupling :=
  map_prodMap_relativeSelfJoining measurePreserving_shift_fairBernoulli

/-- The set of pairs of paths whose first coordinates differ is measurable. -/
private theorem measurableSet_setOf_fst_zero_ne_snd_zero :
    MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 0 ≠ p.2 0} :=
  (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
    ((measurable_pi_apply 0).comp measurable_snd)).compl

/-- Under the square of a predecessor law, the first coordinates differ with probability `1/2`. -/
theorem fairBernoulliPredecessorKernel_prod_setOf_ne (y : ℕ → Bool) :
    ((fairBernoulliPredecessorKernel ×ₖ fairBernoulliPredecessorKernel) y)
      {p | p.1 0 ≠ p.2 0} = 2⁻¹ := by
  have hs := measurableSet_setOf_fst_zero_ne_snd_zero
  rw [Kernel.prod_apply, fairBernoulliPredecessorKernel_apply,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_apply (by fun_prop) hs]
  have hpre : (Prod.map (fun b ↦ processCons Prod.fst Prod.snd (b, y))
      (fun b ↦ processCons Prod.fst Prod.snd (b, y))) ⁻¹' {p | p.1 0 ≠ p.2 0} =
        {(false, true), (true, false)} := by
    ext ⟨b, b'⟩
    cases b <;> cases b' <;> simp
  rw [hpre, Set.insert_eq, measure_union (by simp) (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.prod_prod]
  simp only [fairBit_singleton]
  rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Under the relative self-product over the one-sided fair shift, the first coordinates differ
with probability `1/2`. -/
theorem relativeSelfJoining_shift_setOf_ne :
    relativeSelfJoining (shift Bool) fairBernoulli {p | p.1 0 ≠ p.2 0} = 2⁻¹ := by
  have hs := measurableSet_setOf_fst_zero_ne_snd_zero
  rw [relativeSelfJoining_shift_fairBernoulli, Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [fairBernoulliPredecessorKernel_prod_setOf_ne, lintegral_const, measure_univ, mul_one]

/-- **The relative self-product over a noninvertible factor need not be invariant.** For the
one-sided fair shift, `shift × shift` does not preserve the relative self-product of
`fairBernoulli` over the shift: it carries it to the diagonal measure, under which the first
coordinates never differ. -/
theorem not_measurePreserving_prodMap_shift_relativeSelfJoining :
    ¬ MeasurePreserving (Prod.map (shift Bool) (shift Bool))
      (relativeSelfJoining (shift Bool) fairBernoulli)
      (relativeSelfJoining (shift Bool) fairBernoulli) := by
  intro h
  have hs := measurableSet_setOf_fst_zero_ne_snd_zero
  have h₁ := congrArg (fun m : Measure ((ℕ → Bool) × (ℕ → Bool)) ↦ m {p | p.1 0 ≠ p.2 0}) h.map_eq
  rw [map_prodMap_shift_relativeSelfJoining, Measure.diagonalCoupling_apply _ hs,
    relativeSelfJoining_shift_setOf_ne] at h₁
  simp only [ne_eq, Set.mem_ofPred_eq, not_true_eq_false, Set.ofPred_false, measure_empty] at h₁
  exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top h₁.symm

end TauCeti.MeasureEntropyExamples
