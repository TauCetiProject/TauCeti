/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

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

/-- A first-order decrease: if the weights `u > 0` have a smaller mean under `p` than under the
nonnegative vector `q`, then `t ↦ log (1 + t ∑ v, p v * u v) - ∑ v, q v * log (1 + t * u v)`, which
vanishes at `0` with derivative `∑ v, (p v - q v) * u v`, is negative at some `t > 0`. -/
private theorem exists_log_one_add_mul_sum_lt {V : Type*} [Fintype V] {p q u : V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ v, 0 ≤ q v) (hu : ∀ v, 0 < u v)
    (hA : ∑ v, (p v - q v) * u v < 0) :
    ∃ t : ℝ, 0 < t ∧ log (1 + t * ∑ v, p v * u v) < ∑ v, q v * log (1 + t * u v) := by
  set A := ∑ v, (p v - q v) * u v
  set B := ∑ v, q v * u v ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hq v) (sq_nonneg _)
  set t := -A / (2 * (B + 1)) with ht
  have htpos : 0 < t := div_pos (neg_pos.2 hA) (by positivity)
  have htB : t * (B + 1) = -A / 2 := by rw [ht]; field_simp
  refine ⟨t, htpos, ?_⟩
  -- `log (1 + x) ≤ x` on the left, and `log (1 + x) ≥ x / (1 + x) ≥ x - x ^ 2` on the right.
  have hpu : 0 ≤ ∑ v, p v * u v := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hp v) (hu v).le
  have hleft : log (1 + t * ∑ v, p v * u v) ≤ t * ∑ v, p v * u v := by
    have := log_le_sub_one_of_pos (show 0 < 1 + t * ∑ v, p v * u v by positivity)
    linarith
  have hlog (v : V) : t * u v - (t * u v) ^ 2 ≤ log (1 + t * u v) := by
    have hx : 0 < t * u v := mul_pos htpos (hu v)
    have h1 := one_sub_inv_le_log_of_pos (show 0 < 1 + t * u v by positivity)
    have h2 : t * u v - (t * u v) ^ 2 ≤ 1 - (1 + t * u v)⁻¹ := by
      rw [← sub_nonneg]
      have : 1 - (1 + t * u v)⁻¹ - (t * u v - (t * u v) ^ 2) = (t * u v) ^ 3 / (1 + t * u v) := by
        field_simp
        ring
      rw [this]
      positivity
    linarith
  have hright : t * ∑ v, q v * u v - t ^ 2 * B ≤ ∑ v, q v * log (1 + t * u v) := by
    have : t * ∑ v, q v * u v - t ^ 2 * B = ∑ v, q v * (t * u v - (t * u v) ^ 2) := by
      simp only [B, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [this]
    exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hlog v) (hq v)
  have hAeq : A = ∑ v, p v * u v - ∑ v, q v * u v := by
    simp only [A, ← Finset.sum_sub_distrib, sub_mul]
  nlinarith

/-- A direction separating two different probability vectors on the visible configurations: if
`q v₀ > p v₀`, the weights `exp (∑ j, w j * v j)` with `w = a (2 v₀ - 1)` and `a` large concentrate
on `v₀`, so their mean under `p` is smaller than under `q`. -/
private theorem exists_sum_sub_mul_exp_neg [DecidableEq ι] {p q : (ι → Bool) → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hq : ∀ v, 0 ≤ q v) {v₀ : ι → Bool}
    (hv₀ : p v₀ < q v₀) :
    ∃ w : ι → ℝ, ∑ v, (p v - q v) * exp (∑ j, w j * bit v j) < 0 := by
  set δ := q v₀ - p v₀
  have hδ : 0 < δ := sub_pos.2 hv₀
  set a := 2 / δ
  have ha : 0 < a := div_pos two_pos hδ
  have hea : exp (-a) < δ / 2 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos a) (half_pos hδ), inv_div]
    linarith [add_one_le_exp a]
  set s : (ι → Bool) → ℝ := fun v ↦ ∑ j, a * (2 * bit v₀ j - 1) * bit v j
  -- Away from `v₀` the exponent drops by at least `a`, one unit of `a` per differing coordinate.
  have hs (v : ι → Bool) (hv : v ≠ v₀) : s v - s v₀ ≤ -a := by
    have hterm (j : ι) : a * (2 * bit v₀ j - 1) * bit v j - a * (2 * bit v₀ j - 1) * bit v₀ j =
        -(a * if v j = v₀ j then 0 else 1) := by
      simp only [bit_def]
      cases v j <;> cases v₀ j <;> norm_num
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    have h1 : a ≤ ∑ j, a * if v j = v₀ j then 0 else 1 :=
      le_of_eq_of_le (by simp [hj]) (Finset.single_le_sum (f := fun j ↦ a * if v j = v₀ j then 0
        else 1) (fun j _ ↦ by positivity) (Finset.mem_univ j))
    simp only [s, ← Finset.sum_sub_distrib, hterm, Finset.sum_neg_distrib]
    linarith
  have hbound (v : ι → Bool) : (p v - q v) * exp (s v - s v₀) ≤
      (if v = v₀ then p v₀ - q v₀ else 0) + p v * exp (-a) := by
    by_cases hv : v = v₀
    · subst hv
      simp only [sub_self, exp_zero, mul_one, ↓reduceIte]
      have := mul_nonneg (hp v) (exp_pos (-a)).le
      linarith
    · simp only [hv, ↓reduceIte, zero_add]
      calc (p v - q v) * exp (s v - s v₀) ≤ p v * exp (s v - s v₀) :=
            mul_le_mul_of_nonneg_right (by linarith [hq v]) (exp_pos _).le
        _ ≤ p v * exp (-a) := mul_le_mul_of_nonneg_left (exp_le_exp.2 (hs v hv)) (hp v)
  have hneg : ∑ v, (p v - q v) * exp (s v - s v₀) < 0 := by
    refine (Finset.sum_le_sum fun v _ ↦ hbound v).trans_lt ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.sum_mul, hp1]
    simp only [Finset.mem_univ, ↓reduceIte, one_mul]
    linarith
  refine ⟨fun j ↦ a * (2 * bit v₀ j - 1), ?_⟩
  have hexp (v : ι → Bool) : exp (∑ j, a * (2 * bit v₀ j - 1) * bit v j) =
      exp (s v₀) * exp (s v - s v₀) := by
    rw [← exp_add, add_sub_cancel]
  simp only [hexp, mul_left_comm _ (exp (s v₀)), ← Finset.mul_sum]
  exact mul_neg_of_pos_of_neg (exp_pos _) hneg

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
  obtain ⟨w, hw⟩ := exists_sum_sub_mul_exp_neg (fun v ↦ (hP v).le) hP1
    (fun _ ↦ measureReal_nonneg) hv₀
  obtain ⟨t, ht, hlt⟩ := exists_log_one_add_mul_sum_lt (fun v ↦ (hP v).le)
    (fun _ ↦ measureReal_nonneg) (fun v ↦ exp_pos (∑ j, w j * bit v j)) hw
  refine ⟨w, log t, ?_⟩
  -- The relative entropy to the visible law of `θ` is a finite sum of log-ratios.
  have hne : klDiv q (visibleLaw θ) ≠ ⊤ := by
    rw [klDiv_eq_ofReal_sum_log_singleton fun v ↦ (visibleLaw_singleton_pos θ v).ne']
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
