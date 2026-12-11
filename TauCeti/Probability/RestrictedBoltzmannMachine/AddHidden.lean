/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.Tilted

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
theorem visibleLaw_addHidden_zero (θ : Params ι κ) (c : ℝ) :
    visibleLaw (addHidden θ 0 c) = visibleLaw θ := by
  simp only [visibleLaw_addHidden, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact tilted_const _ _

/-- The mass of a visible configuration after adding a hidden unit:
`p'(v) = p(v) (1 + exp (c + ∑ j, w j * v j)) / ∑ v', p(v') (1 + exp (c + ∑ j, w j * v' j))`. -/
theorem visibleLaw_addHidden_real_singleton [DecidableEq ι] (θ : Params ι κ) (w : ι → ℝ) (c : ℝ)
    (v : ι → Bool) :
    (visibleLaw (addHidden θ w c)).real {v} =
      (visibleLaw θ).real {v} * (1 + exp (c + ∑ j, w j * bit v j)) /
        ∑ v', (visibleLaw θ).real {v'} * (1 + exp (c + ∑ j, w j * bit v' j)) := by
  rw [visibleLaw_addHidden, measureReal_def, tilted_singleton, ENNReal.toReal_mul,
    ← measureReal_def, ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le
      (integral_nonneg fun _ ↦ (exp_pos _).le)), integral_fintype Integrable.of_finite]
  have h1 (x : ι → Bool) : exp (log (1 + exp (c + ∑ j, w j * bit x j))) =
      1 + exp (c + ∑ j, w j * bit x j) := exp_log (by positivity)
  simp only [h1, smul_eq_mul]
  ring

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

/-- The log-ratio sum of the relative entropy from a target with masses `q` to the visible law
after adding a hidden unit, in terms of that to the visible law of `θ`. -/
private theorem sum_mul_log_div_visibleLaw_addHidden [DecidableEq ι] (θ : Params ι κ)
    (w : ι → ℝ) (c : ℝ) (q : (ι → Bool) → ℝ) :
    ∑ v, q v * log (q v / (visibleLaw (addHidden θ w c)).real {v}) =
      ∑ v, q v * log (q v / (visibleLaw θ).real {v}) +
        (∑ v, q v) * log (∑ v, (visibleLaw θ).real {v} * (1 + exp (c + ∑ j, w j * bit v j))) -
        ∑ v, q v * log (1 + exp (c + ∑ j, w j * bit v j)) := by
  set S := ∑ v, (visibleLaw θ).real {v} * (1 + exp (c + ∑ j, w j * bit v j)) with hSdef
  have hS : 0 < S := Finset.sum_pos (fun v _ ↦ mul_pos (visibleLaw_real_singleton_pos θ v)
    (by positivity)) Finset.univ_nonempty
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases eq_or_ne (q v) 0 with hq | hq
  · simp [hq]
  have hP := visibleLaw_real_singleton_pos θ v
  have hg : 0 < 1 + exp (c + ∑ j, w j * bit v j) := by positivity
  rw [visibleLaw_addHidden_real_singleton, ← hSdef,
    show q v / ((visibleLaw θ).real {v} * (1 + exp (c + ∑ j, w j * bit v j)) / S) =
      q v / (visibleLaw θ).real {v} * S / (1 + exp (c + ∑ j, w j * bit v j)) by
      field_simp,
    log_div (by positivity) hg.ne', log_mul (by positivity) hS.ne']
  ring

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
  -- Both relative entropies are finite sums of log-ratios.
  have hkl (ν : Measure (ι → Bool)) [IsProbabilityMeasure ν] (hν : ∀ v, ν {v} ≠ 0) :
      klDiv q ν = ENNReal.ofReal (∑ v, q.real {v} * log (q.real {v} / ν.real {v})) := by
    rw [klDiv_eq_ofReal_sum_log_singleton hν]
    simp
  have hpos : 0 < ∑ v, q.real {v} * log (q.real {v} / (visibleLaw θ).real {v}) := by
    have h := klDiv_eq_zero_iff.not.2 hq
    rw [hkl _ fun v ↦ (visibleLaw_singleton_pos θ v).ne'] at h
    exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h)
  rw [hkl _ fun v ↦ (visibleLaw_singleton_pos _ v).ne',
    hkl _ fun v ↦ (visibleLaw_singleton_pos θ v).ne', ENNReal.ofReal_lt_ofReal_iff hpos,
    sum_mul_log_div_visibleLaw_addHidden, hQ1, one_mul]
  have hexp (v : ι → Bool) : exp (log t + ∑ j, w j * bit v j) = t * exp (∑ j, w j * bit v j) := by
    rw [exp_add, exp_log ht]
  have hS : ∑ v, (visibleLaw θ).real {v} * (1 + t * exp (∑ j, w j * bit v j)) =
      1 + t * ∑ v, (visibleLaw θ).real {v} * exp (∑ j, w j * bit v j) := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hP1, Finset.mul_sum, mul_left_comm t]
  simp only [hexp, hS]
  linarith

end TauCeti.RestrictedBoltzmannMachine
