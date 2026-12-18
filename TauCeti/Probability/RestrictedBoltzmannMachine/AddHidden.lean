/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

import TauCeti.Analysis.SpecialFunctions.Log.SumMulLogOneAdd
import TauCeti.Combinatorics.Optimization.QuadraticBinary.Exp
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# Restricted Boltzmann machines: adding a hidden unit

Given a machine `θ` with hidden units `κ`, a weight vector `w : ι → ℝ` and a bias `c`, the machine
`addHidden θ w c` has hidden units `Option κ`: the old units `some i` keep their weights and
biases, and the new unit `none` has weights `w` to the visible units and bias `c`. Its free energy
is that of `θ` minus `log (1 + exp (c + ∑ j, w j * v j))`, so its visible law is the visible law of
`θ` exponentially tilted by `v ↦ log (1 + exp (c + ∑ j, w j * v j))`. With `w = 0` the tilt is
constant, so adding a unit never shrinks the set of visible laws a machine can represent.

The main theorem is Le Roux and Bengio's: if a probability measure `q` on the visible
configurations is not the visible law `p` of `θ`, then some added unit gives a machine whose
visible law is strictly closer to `q` in relative entropy. Writing `t = exp c` and
`u v = exp (∑ j, w j * v j)`, the relative entropy changes by
`log (1 + t ∑ v, p v * u v) - ∑ v, q v * log (1 + t * u v)`, whose derivative at `t = 0` is
`∑ v, (p v - q v) * u v`. Some `v̂` has `q v̂ > p v̂`, and for `w = a (2 v̂ - 1)` with `a` large the
weight `u` concentrates on `v̂`, which makes that derivative negative; a small `t > 0` then
decreases the relative entropy.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.addHidden`: the machine with one more hidden unit.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.freeEnergy_addHidden`: the new unit subtracts
  `log (1 + exp (c + ∑ j, w j * v j))` from the free energy.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_addHidden`: the new visible law is a tilt of
  the old one.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_addHidden_zero`: a unit with zero weights does
  not change the visible law.
* `TauCeti.RestrictedBoltzmannMachine.exists_klDiv_addHidden_lt`: a target law that is not the
  visible law of `θ` is approximated strictly better after adding a suitable hidden unit.

## References

* N. Le Roux and Y. Bengio, *Representational power of restricted Boltzmann machines and deep
  belief networks*, Neural Computation **20** (2008), 1631–1649, Lemma 2.1 and Theorem 2.3, with
  proofs in Appendices 5.1 and 5.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### The machine with one more hidden unit -/

/-- The machine with one more hidden unit, indexed by `none`, which has weights `w` to the visible
units and bias `c`; the units `some i` keep the weights and biases of `θ`, and so do the visible
units. -/
def addHidden (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) : Params ι (Option κ) :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ p.1.elim (w p.2) fun i ↦ θ (Sum.inl (i, p.2)))
    (Sum.elim (fun j ↦ θ (Sum.inr (Sum.inl j))) fun o ↦ o.elim c fun i ↦ θ (Sum.inr (Sum.inr i))))

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem addHidden_inl_none (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (j : ι) :
    addHidden θ w c (Sum.inl (none, j)) = w j :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem addHidden_inl_some (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (i : κ) (j : ι) :
    addHidden θ w c (Sum.inl (some i, j)) = θ (Sum.inl (i, j)) :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem addHidden_inr_inl (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (j : ι) :
    addHidden θ w c (Sum.inr (Sum.inl j)) = θ (Sum.inr (Sum.inl j)) :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem addHidden_inr_inr_none (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) :
    addHidden θ w c (Sum.inr (Sum.inr none)) = c :=
  (rfl)

omit [Fintype ι] [Fintype κ] in
@[simp]
theorem addHidden_inr_inr_some (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (i : κ) :
    addHidden θ w c (Sum.inr (Sum.inr (some i))) = θ (Sum.inr (Sum.inr i)) :=
  (rfl)

omit [Fintype κ] in
/-- The input of the new hidden unit is `c + ∑ j, w j * v j`. -/
@[simp]
theorem hiddenField_addHidden_none (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (v : ι → Bool) :
    hiddenField (addHidden θ w c) v none = c + ∑ j, w j * bit v j := by
  simp [hiddenField_def]

omit [Fintype κ] in
/-- The old hidden units keep their inputs. -/
@[simp]
theorem hiddenField_addHidden_some (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (v : ι → Bool) (i : κ) :
    hiddenField (addHidden θ w c) v (some i) = hiddenField θ v i := by
  simp [hiddenField_def]

/-- **The free energy after adding a hidden unit**: the new unit subtracts
`log (1 + exp (c + ∑ j, w j * v j))` from the free energy. -/
@[simp]
theorem freeEnergy_addHidden (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (v : ι → Bool) :
    freeEnergy (addHidden θ w c) v =
      freeEnergy θ v - log (1 + exp (c + ∑ j, w j * bit v j)) := by
  simp only [freeEnergy_def, Fintype.sum_option, hiddenField_addHidden_none,
    hiddenField_addHidden_some, addHidden_inr_inl]
  ring

/-- **The visible law after adding a hidden unit** (Le Roux–Bengio, Lemma 2.1): it is the visible
law of `θ` exponentially tilted by `v ↦ log (1 + exp (c + ∑ j, w j * v j))`. -/
theorem visibleLaw_addHidden (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) :
    visibleLaw (addHidden θ w c) =
      (visibleLaw θ).tilted fun v ↦ log (1 + exp (c + ∑ j, w j * bit v j)) := by
  classical
  simp only [visibleLaw_eq_gibbs_freeEnergy, gibbs_eq_tilted, one_mul, freeEnergy_addHidden]
  rw [tilted_tilted Integrable.of_finite]
  congr 1
  funext v
  simp only [Pi.add_apply]
  ring

/-- A hidden unit with zero weights does not change the visible law. -/
@[simp]
theorem visibleLaw_addHidden_zero (θ : Params ι κ) (c : ℝ) :
    visibleLaw (addHidden θ 0 c) = visibleLaw θ := by
  simp only [visibleLaw_addHidden, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact tilted_const _ _

/-! ### Adding a hidden unit improves the approximation -/

/-- **Adding a hidden unit improves the approximation** (Le Roux–Bengio, Theorem 2.3): if a
probability measure `q` on the visible configurations is not the visible law of `θ`, then some
added hidden unit gives a machine whose visible law is strictly closer to `q` in relative
entropy. -/
theorem exists_klDiv_addHidden_lt (θ : Params ι κ) {q : Measure (ι → Bool)}
    [IsProbabilityMeasure q] (hq : q ≠ visibleLaw θ) :
    ∃ (w : ι → ℝ) (c : ℝ), klDiv q (visibleLaw (addHidden θ w c)) < klDiv q (visibleLaw θ) := by
  classical
  have hP (v : ι → Bool) : 0 < (visibleLaw θ).real {v} := visibleLaw_real_singleton_pos θ v
  have hP1 : ∑ v, (visibleLaw θ).real {v} = 1 := by simp
  have hQ1 : ∑ v, q.real {v} = 1 := by simp
  -- Some configuration is charged more by `q` than by the visible law.
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, (visibleLaw θ).real {v₀} < q.real {v₀} := by
    by_contra! h
    refine hq (Measure.ext_of_measureReal_singleton fun v ↦ ?_)
    exact (Finset.sum_eq_sum_iff_of_le fun v _ ↦ h v).1 (hQ1.trans hP1.symm) v (Finset.mem_univ v)
  obtain ⟨w, hw⟩ := exists_sum_sub_mul_exp_sum_mul_bit_neg (fun v ↦ (hP v).le) hP1
    (fun _ ↦ measureReal_nonneg) hv₀
  obtain ⟨t, ht, hlt⟩ := exists_log_one_add_mul_sum_lt (fun v ↦ (hP v).le)
    (fun _ ↦ measureReal_nonneg) (fun v ↦ (exp_pos (∑ j, w j * bit v j)).le) hw
  refine ⟨w, log t, ?_⟩
  -- The relative entropy to the visible law of `θ` is a finite sum of log-ratios.
  have hne : klDiv q (visibleLaw θ) ≠ ⊤ := by
    rw [klDiv_eq_ofReal_sum_log_singleton
      (absolutelyContinuous_of_forall_singleton_ne_zero fun v ↦ (visibleLaw_singleton_pos θ v).ne')]
    exact ENNReal.ofReal_ne_top
  -- The new visible law is a tilt of the old one, so the Gibbs variational identity applies.
  rw [visibleLaw_addHidden, ← ENNReal.toReal_lt_toReal
      (klDiv_tilted_right_ne_top Integrable.of_finite Integrable.of_finite hne) hne,
    toReal_klDiv_tilted_right Integrable.of_finite Integrable.of_finite hne,
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  have hexp (v : ι → Bool) : exp (log t + ∑ j, w j * bit v j) = t * exp (∑ j, w j * bit v j) := by
    rw [exp_add, exp_log ht]
  have hexp' (v : ι → Bool) : exp (log (1 + t * exp (∑ j, w j * bit v j))) =
      1 + t * exp (∑ j, w j * bit v j) := exp_log (by positivity)
  have hS : ∑ v, (visibleLaw θ).real {v} * (1 + t * exp (∑ j, w j * bit v j)) =
      1 + t * ∑ v, (visibleLaw θ).real {v} * exp (∑ j, w j * bit v j) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hP1, Finset.mul_sum, mul_left_comm t]
  simp only [hexp, hexp', smul_eq_mul, hS]
  linarith

end TauCeti.RestrictedBoltzmannMachine
