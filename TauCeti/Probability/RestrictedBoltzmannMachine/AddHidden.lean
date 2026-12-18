/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Restricted Boltzmann machines: adding a hidden unit

Adding to a restricted Boltzmann machine `θ` one more hidden unit, with weights `w` to the visible
units and bias `c`, gives the machine `addHidden θ w c`, whose hidden units are indexed by
`Option κ`, the new unit being `none`. The new unit adds the term
`-log (1 + exp (c + ∑ j, w j * v j))` to the free energy, so the new visible law is the old one
tilted by `v ↦ log (1 + exp (c + ∑ j, w j * v j))`:
`p'(v) = p(v) (1 + exp (c + w ⬝ v)) / ∑ v', p(v') (1 + exp (c + w ⬝ v'))`. It depends on `θ` only
through its visible law, and a unit with zero weights does not change the visible law.

The main theorem says that adding a hidden unit strictly improves the approximation, in relative
entropy, of every law `q` on the visible configurations that is not already the machine's visible
law `p`. Writing `t = exp c` and `u(v) = exp (w ⬝ v)`, the Gibbs variational identity gives
`klDiv q p' - klDiv q p = log (1 + t ∫ u dp) - ∫ log (1 + t u) dq`, which is
`t (∫ u dp - ∫ u dq) + O(t²)`. So the relative entropy drops for every very negative bias `c` as
soon as `∫ u dp < ∫ u dq`. Such a weight vector exists whenever `q ≠ p`: pick a configuration `v̂`
with `q(v̂) > p(v̂)` and weights `w j = ±a`, with the sign `+` where `v̂ j` is true; then `u` is
largest at `v̂` and smaller by the factor `exp (-a)` at every other configuration, so for large `a`
both means are dominated by the mass at `v̂`.

Relabelling the hidden units along an equivalence does not change the visible law. Together with
the unit with zero weights, this shows that a machine with more hidden units can reproduce every
visible law of a machine with fewer, the monotonicity behind the universal approximation theorems.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.addHidden`: the machine with one more hidden unit.
* `TauCeti.RestrictedBoltzmannMachine.reindexHidden`: the machine with its hidden units
  relabelled along an equivalence.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.freeEnergy_addHidden`: the new unit subtracts
  `log (1 + exp (c + ∑ j, w j * bit v j))` from the free energy.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_addHidden`: the new visible law is the old one
  tilted by `log (1 + exp (c + ∑ j, w j * bit v j))`;
  `TauCeti.RestrictedBoltzmannMachine.visibleLaw_addHidden_real_singleton` gives its masses.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_addHidden_zero`: a unit with zero weights does
  not change the visible law.
* `TauCeti.RestrictedBoltzmannMachine.exists_integral_exp_sum_bit_mul_lt`: exponentials of linear
  forms separate the laws on the visible configurations.
* `TauCeti.RestrictedBoltzmannMachine.eventually_klDiv_addHidden_lt`: if
  `∫ exp (w ⬝ v) dp < ∫ exp (w ⬝ v) dq`, every unit with weights `w` and a very negative bias
  brings the visible law strictly closer to `q` in relative entropy.
* `TauCeti.RestrictedBoltzmannMachine.exists_klDiv_addHidden_lt`: if `q` is not the visible law of
  `θ`, some added hidden unit brings the visible law strictly closer to `q`.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_reindexHidden`: relabelling the hidden units
  does not change the visible law.
* `TauCeti.RestrictedBoltzmannMachine.exists_visibleLaw_eq_of_card_le`: every visible law of a
  machine with hidden units `κ` is a visible law of a machine with hidden units `κ'` when
  `Fintype.card κ ≤ Fintype.card κ'`.

## References

* N. Le Roux and Y. Bengio, *Representational power of restricted Boltzmann machines and deep
  belief networks*, Neural Computation **20** (2008), 1631–1649: Lemma 2.1 (proof in
  Appendix 5.1) for the new visible law, and Theorem 2.3 (proof in Appendix 5.2) for the strict
  improvement.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter
open scoped ENNReal Topology

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*}

/-! ### The machine with one more hidden unit -/

/-- The machine obtained from `θ` by adding one hidden unit, indexed by `none`, with weights `w`
to the visible units and bias `c`. The other hidden units keep their weights and biases, and the
visible biases are those of `θ`. -/
def addHidden (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) : Params ι (Option κ) :=
  WithLp.toLp 2 (Sum.elim (fun p ↦ p.1.elim (w p.2) fun i ↦ θ (Sum.inl (i, p.2)))
    (Sum.elim (fun j ↦ θ (Sum.inr (Sum.inl j))) fun o ↦ o.elim c fun i ↦ θ (Sum.inr (Sum.inr i))))

/-- The weight between the new hidden unit and visible unit `j` is `w j`. -/
@[simp]
theorem addHidden_inl_none (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (j : ι) :
    addHidden θ w c (Sum.inl (none, j)) = w j :=
  (rfl)

/-- The weights between the old hidden units and the visible units are those of `θ`. -/
@[simp]
theorem addHidden_inl_some (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (i : κ) (j : ι) :
    addHidden θ w c (Sum.inl (some i, j)) = θ (Sum.inl (i, j)) :=
  (rfl)

/-- The visible biases are those of `θ`. -/
@[simp]
theorem addHidden_inr_inl (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (j : ι) :
    addHidden θ w c (Sum.inr (Sum.inl j)) = θ (Sum.inr (Sum.inl j)) :=
  (rfl)

/-- The bias of the new hidden unit is `c`. -/
@[simp]
theorem addHidden_inr_inr_none (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) :
    addHidden θ w c (Sum.inr (Sum.inr none)) = c :=
  (rfl)

/-- The biases of the old hidden units are those of `θ`. -/
@[simp]
theorem addHidden_inr_inr_some (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (i : κ) :
    addHidden θ w c (Sum.inr (Sum.inr (some i))) = θ (Sum.inr (Sum.inr i)) :=
  (rfl)

variable [Fintype ι]

/-- The input of the new hidden unit is `c + ∑ j, w j * bit v j`. -/
@[simp]
theorem hiddenField_addHidden_none (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (v : ι → Bool) :
    hiddenField (addHidden θ w c) v none = c + ∑ j, w j * bit v j := by
  simp [hiddenField_def]

/-- The inputs of the old hidden units are unchanged. -/
@[simp]
theorem hiddenField_addHidden_some (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (v : ι → Bool) (i : κ) :
    hiddenField (addHidden θ w c) v (some i) = hiddenField θ v i := by
  simp [hiddenField_def]

variable [Fintype κ]

/-- **The free energy with one more hidden unit**: the new unit subtracts
`log (1 + exp (c + ∑ j, w j * bit v j))`. -/
@[simp]
theorem freeEnergy_addHidden (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) (v : ι → Bool) :
    freeEnergy (addHidden θ w c) v =
      freeEnergy θ v - log (1 + exp (c + ∑ j, w j * bit v j)) := by
  simp only [freeEnergy_def, Fintype.sum_option, hiddenField_addHidden_none,
    hiddenField_addHidden_some, addHidden_inr_inl]
  ring

/-! ### The new visible law -/

/-- **The visible law with one more hidden unit** (Le Roux–Bengio, Lemma 2.1): it is the old
visible law tilted by `v ↦ log (1 + exp (c + ∑ j, w j * bit v j))`, that is, reweighted by
`1 + exp (c + ∑ j, w j * bit v j)` and normalised. -/
theorem visibleLaw_addHidden (θ : Params ι κ) (w : ι → ℝ) (c : ℝ) :
    visibleLaw (addHidden θ w c) =
      (visibleLaw θ).tilted fun v ↦ log (1 + exp (c + ∑ j, w j * bit v j)) := by
  rw [visibleLaw_eq_gibbs_freeEnergy, visibleLaw_eq_gibbs_freeEnergy, gibbs_eq_tilted,
    gibbs_eq_tilted, tilted_tilted Integrable.of_finite]
  congr 1
  funext v
  simp only [freeEnergy_addHidden, Pi.add_apply]
  ring

/-- The masses of the visible law with one more hidden unit:
`p'(v) = p(v) (1 + exp (c + w ⬝ v)) / ∑ v', p(v') (1 + exp (c + w ⬝ v'))`. -/
theorem visibleLaw_addHidden_real_singleton [DecidableEq ι] (θ : Params ι κ) (w : ι → ℝ)
    (c : ℝ) (v : ι → Bool) :
    (visibleLaw (addHidden θ w c)).real {v} =
      (visibleLaw θ).real {v} * (1 + exp (c + ∑ j, w j * bit v j)) /
        ∑ v', (visibleLaw θ).real {v'} * (1 + exp (c + ∑ j, w j * bit v' j)) := by
  have hexp (v' : ι → Bool) : exp (log (1 + exp (c + ∑ j, w j * bit v' j))) =
      1 + exp (c + ∑ j, w j * bit v' j) := exp_log (by positivity)
  have hsum : 0 ≤ ∑ v', (visibleLaw θ).real {v'} * (1 + exp (c + ∑ j, w j * bit v' j)) :=
    Finset.sum_nonneg fun v' _ ↦ mul_nonneg measureReal_nonneg (by positivity)
  rw [visibleLaw_addHidden, measureReal_def, tilted_singleton, ENNReal.toReal_mul,
    ← measureReal_def, integral_fintype (μ := visibleLaw θ)
      (f := fun v' ↦ exp (log (1 + exp (c + ∑ j, w j * bit v' j)))) Integrable.of_finite]
  simp only [hexp, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) hsum)]
  ring

/-- **A hidden unit with zero weights does not change the visible law**, whatever its bias: adding
hidden units never makes the best approximation worse. -/
@[simp]
theorem visibleLaw_addHidden_zero (θ : Params ι κ) (c : ℝ) :
    visibleLaw (addHidden θ 0 c) = visibleLaw θ := by
  simp [visibleLaw_addHidden]

/-! ### Strict improvement by one more hidden unit -/

omit [Fintype κ] in
/-- With the weight `a ≥ 0` on the units where `v₀` is on and `-a` on the others, the linear form
`v ↦ ∑ j, w j * bit v j` is smaller by at least `a` at every configuration `v ≠ v₀` than at
`v₀`. -/
private theorem sum_ite_mul_bit_le_sub {a : ℝ} (ha : 0 ≤ a) {v v₀ : ι → Bool} (hv : v ≠ v₀) :
    ∑ j, (if v₀ j then a else -a) * bit v j ≤ ∑ j, (if v₀ j then a else -a) * bit v₀ j - a := by
  classical
  have hd (j : ι) : (if v₀ j then a else -a) * bit v j - (if v₀ j then a else -a) * bit v₀ j =
      if v j = v₀ j then 0 else -a := by
    cases hv : v j <;> cases hv₀ : v₀ j <;> simp [hv, hv₀]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hv
  have hle : ∑ j ∈ Finset.univ.erase j₀,
      ((if v₀ j then a else -a) * bit v j - (if v₀ j then a else -a) * bit v₀ j) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ by rw [hd]; split_ifs <;> linarith
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j ↦ (if v₀ j then a else -a) * bit v j - (if v₀ j then a else -a) * bit v₀ j)
    (Finset.mem_univ j₀)
  simp only [hd j₀, hj₀, ↓reduceIte, Finset.sum_sub_distrib] at hsplit
  rw [Finset.sum_sub_distrib] at hle
  linarith

omit [Fintype κ] in
/-- **Exponentials of linear forms separate the laws on `{0, 1}^ι`**: for distinct probability
measures `μ` and `ν` on the configurations, some weight vector `w` gives
`v ↦ exp (∑ j, w j * bit v j)` a smaller mean under `ν` than under `μ`. -/
theorem exists_integral_exp_sum_bit_mul_lt {μ ν : Measure (ι → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ ≠ ν) :
    ∃ w : ι → ℝ, ∫ v, exp (∑ j, w j * bit v j) ∂ν < ∫ v, exp (∑ j, w j * bit v j) ∂μ := by
  classical
  -- Some configuration `v₀` has more mass under `μ` than under `ν`.
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, ν.real {v₀} < μ.real {v₀} := by
    by_contra! hle
    have hsum : ∑ v, μ.real {v} = ∑ v, ν.real {v} := by
      simp only [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    exact h (Measure.ext_of_measureReal_singleton fun v ↦
      (Finset.sum_eq_sum_iff_of_le fun v _ ↦ hle v).1 hsum v (Finset.mem_univ v))
  set δ := μ.real {v₀} - ν.real {v₀}
  have hδ : 0 < δ := sub_pos.2 hv₀
  have hδ₁ : δ ≤ 1 := by
    linarith [measureReal_nonneg (μ := ν) (s := {v₀}), measureReal_le_one (μ := μ) (s := {v₀})]
  -- The weights `±a`, with `exp (-a) = δ / 2`, make `u = exp (w ⬝ v)` largest at `v₀` and smaller
  -- by the factor `exp (-a)` at every other configuration.
  set a := log (2 / δ)
  have ha : 0 ≤ a := log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hea : exp (-a) = δ / 2 := by rw [exp_neg, exp_log (by positivity), inv_div]
  set u : (ι → Bool) → ℝ := fun v ↦ exp (∑ j, (if v₀ j then a else -a) * bit v j)
  have hpt (v : ι → Bool) : u v ≤ u v₀ * (if v = v₀ then 1 else 0) + u v₀ * exp (-a) := by
    by_cases hv : v = v₀
    · subst hv
      simp only [↓reduceIte, mul_one, le_add_iff_nonneg_right]
      positivity
    · simpa only [hv, ↓reduceIte, mul_zero, zero_add, u, ← exp_add, exp_le_exp, ← sub_eq_add_neg]
        using sum_ite_mul_bit_le_sub ha hv
  refine ⟨fun j ↦ if v₀ j then a else -a, ?_⟩
  rw [integral_fintype (f := u) Integrable.of_finite,
    integral_fintype (f := u) Integrable.of_finite]
  -- `∫ u dν ≤ u v₀ (ν {v₀} + δ / 2) < u v₀ μ {v₀} ≤ ∫ u dμ`.
  have hν : ∑ v, ν.real {v} • u v ≤ u v₀ * ν.real {v₀} + u v₀ * exp (-a) := by
    calc ∑ v, ν.real {v} • u v
        ≤ ∑ v, ν.real {v} * (u v₀ * (if v = v₀ then 1 else 0) + u v₀ * exp (-a)) :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hpt v) measureReal_nonneg
      _ = u v₀ * ν.real {v₀} + u v₀ * exp (-a) := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
            sum_measureReal_singleton, Finset.coe_univ, probReal_univ, one_mul]
          ring
  have hμ : μ.real {v₀} * u v₀ ≤ ∑ v, μ.real {v} • u v :=
    Finset.single_le_sum (f := fun v ↦ μ.real {v} • u v)
      (fun v _ ↦ mul_nonneg measureReal_nonneg (exp_pos _).le) (Finset.mem_univ v₀)
  have hpos : 0 < u v₀ := exp_pos _
  rw [hea] at hν
  nlinarith

/-- **Adding a hidden unit with a very negative bias improves the machine.** If `q` is a
probability measure on the visible configurations and the weights `w` give
`v ↦ exp (∑ j, w j * bit v j)` a smaller mean under the visible law of `θ` than under `q`, then for
every sufficiently negative bias `c` the machine `addHidden θ w c` has a visible law strictly
closer to `q` in relative entropy. -/
theorem eventually_klDiv_addHidden_lt (θ : Params ι κ) (q : Measure (ι → Bool))
    [IsProbabilityMeasure q] {w : ι → ℝ}
    (hw : ∫ v, exp (∑ j, w j * bit v j) ∂visibleLaw θ < ∫ v, exp (∑ j, w j * bit v j) ∂q) :
    ∀ᶠ c in atBot, klDiv q (visibleLaw (addHidden θ w c)) < klDiv q (visibleLaw θ) := by
  classical
  set u : (ι → Bool) → ℝ := fun v ↦ exp (∑ j, w j * bit v j)
  have hfin : klDiv q (visibleLaw θ) ≠ ∞ :=
    klDiv_ne_top (absolutelyContinuous_of_forall_singleton_ne_zero fun v ↦
      (visibleLaw_singleton_pos θ v).ne') Integrable.of_finite
  have hbound (v : ι → Bool) : |u v| ≤ ∑ v', u v' := by
    rw [abs_of_pos (exp_pos _)]
    exact Finset.single_le_sum (f := u) (fun v' _ ↦ (exp_pos _).le) (Finset.mem_univ v)
  have hev := eventually_klDiv_tilted_log_one_add_mul_lt
    (measurable_of_countable u).aemeasurable (ae_of_all _ hbound) hfin hw
  filter_upwards [tendsto_exp_atBot_nhdsGT.eventually hev] with c hc
  have hf : (fun v ↦ log (1 + exp (c + ∑ j, w j * bit v j))) =
      fun v ↦ log (1 + exp c * u v) := by
    funext v
    rw [exp_add]
  rwa [visibleLaw_addHidden, hf]

/-- **One more hidden unit strictly improves the approximation of every law that is not a visible
law** (Le Roux–Bengio, Theorem 2.3): if a probability measure `q` on the visible configurations is
not the visible law of `θ`, then for some weights `w` and bias `c` the machine `addHidden θ w c`
has a visible law strictly closer to `q` in relative entropy. -/
theorem exists_klDiv_addHidden_lt (θ : Params ι κ) (q : Measure (ι → Bool))
    [IsProbabilityMeasure q] (hq : q ≠ visibleLaw θ) :
    ∃ (w : ι → ℝ) (c : ℝ), klDiv q (visibleLaw (addHidden θ w c)) < klDiv q (visibleLaw θ) := by
  obtain ⟨w, hw⟩ := exists_integral_exp_sum_bit_mul_lt hq
  exact ⟨w, (eventually_klDiv_addHidden_lt θ q hw).exists⟩

/-! ### Monotonicity in the number of hidden units -/

section Reindex

variable {κ' : Type*} [Fintype κ']

/-- The machine `θ` with its hidden units relabelled along an equivalence `e : κ ≃ κ'`: hidden
unit `e i` of the new machine has the weights and the bias of hidden unit `i` of `θ`. -/
def reindexHidden (e : κ ≃ κ') : Params ι κ ≃ₗᵢ[ℝ] Params ι κ' :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((e.prodCongr (Equiv.refl ι)).sumCongr ((Equiv.refl ι).sumCongr e))

/-- The inverse of relabelling the hidden units along `e` is relabelling them along `e.symm`. -/
@[simp]
theorem reindexHidden_symm (e : κ ≃ κ') :
    (reindexHidden e).symm = reindexHidden (ι := ι) e.symm :=
  LinearIsometryEquiv.piLpCongrLeft_symm _

/-- The weight between hidden unit `i` and visible unit `j` after relabelling is the weight
between `e.symm i` and `j` before. -/
@[simp]
theorem reindexHidden_inl (e : κ ≃ κ') (θ : Params ι κ) (i : κ') (j : ι) :
    reindexHidden e θ (Sum.inl (i, j)) = θ (Sum.inl (e.symm i, j)) := by
  simp [reindexHidden, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- Relabelling the hidden units does not change the visible biases. -/
@[simp]
theorem reindexHidden_inr_inl (e : κ ≃ κ') (θ : Params ι κ) (j : ι) :
    reindexHidden e θ (Sum.inr (Sum.inl j)) = θ (Sum.inr (Sum.inl j)) := by
  simp [reindexHidden, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The bias of hidden unit `i` after relabelling is the bias of `e.symm i` before. -/
@[simp]
theorem reindexHidden_inr_inr (e : κ ≃ κ') (θ : Params ι κ) (i : κ') :
    reindexHidden e θ (Sum.inr (Sum.inr i)) = θ (Sum.inr (Sum.inr (e.symm i))) := by
  simp [reindexHidden, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The input of hidden unit `i` after relabelling is the input of `e.symm i` before. -/
@[simp]
theorem hiddenField_reindexHidden (e : κ ≃ κ') (θ : Params ι κ) (v : ι → Bool) (i : κ') :
    hiddenField (reindexHidden e θ) v i = hiddenField θ v (e.symm i) := by
  simp [hiddenField_def]

/-- Relabelling the hidden units does not change the free energy. -/
@[simp]
theorem freeEnergy_reindexHidden (e : κ ≃ κ') (θ : Params ι κ) (v : ι → Bool) :
    freeEnergy (reindexHidden e θ) v = freeEnergy θ v := by
  simp only [freeEnergy_def, reindexHidden_inr_inl, hiddenField_reindexHidden,
    Equiv.sum_comp e.symm fun i ↦ log (1 + exp (hiddenField θ v i))]

/-- Relabelling the hidden units does not change the visible law. -/
@[simp]
theorem visibleLaw_reindexHidden (e : κ ≃ κ') (θ : Params ι κ) :
    visibleLaw (reindexHidden e θ) = visibleLaw θ := by
  rw [visibleLaw_eq_gibbs_freeEnergy, visibleLaw_eq_gibbs_freeEnergy,
    funext (freeEnergy_reindexHidden e θ)]

omit [Fintype κ] in
/-- The visible laws of machines with `n` hidden units are visible laws of machines with `m ≥ n`
hidden units: add `m - n` units with zero weights. -/
private theorem exists_visibleLaw_eq_of_le {n m : ℕ} (h : n ≤ m) (θ : Params ι (Fin n)) :
    ∃ θ' : Params ι (Fin m), visibleLaw θ' = visibleLaw θ := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨θ, rfl⟩
  | succ m _ ih =>
    obtain ⟨θ', hθ'⟩ := ih
    exact ⟨reindexHidden (finSuccEquiv m).symm (addHidden θ' 0 0), by
      rw [visibleLaw_reindexHidden, visibleLaw_addHidden_zero, hθ']⟩

/-- **More hidden units never lose approximation power**: every visible law of a machine with
hidden units `κ` is the visible law of a machine with hidden units `κ'` as soon as `κ'` has at
least as many elements as `κ`. -/
theorem exists_visibleLaw_eq_of_card_le (h : Fintype.card κ ≤ Fintype.card κ')
    (θ : Params ι κ) : ∃ θ' : Params ι κ', visibleLaw θ' = visibleLaw θ := by
  obtain ⟨θ', hθ'⟩ := exists_visibleLaw_eq_of_le h (reindexHidden (Fintype.equivFin κ) θ)
  exact ⟨reindexHidden (Fintype.equivFin κ').symm θ', by
    rw [visibleLaw_reindexHidden, hθ', visibleLaw_reindexHidden]⟩

end Reindex

end TauCeti.RestrictedBoltzmannMachine
