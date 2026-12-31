/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.PointProcess.Finite.ConfigLaw
public import TauCeti.Probability.PointProcess.Finite.Gibbs
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.PointProcess.Finite.Normalisability

/-!
# The variational principle for finite-volume Gibbs measures

Let `Π = poissonConfigLaw μ Λ` be the Poisson reference law of the window `Λ`, `H` an energy, `z`
an activity and `β` an inverse temperature. The free energy of a probability measure `Q` on
finite configurations with `Q(H = ⊤) = 0` and `H` integrable is
`β E_Q H - log z E_Q n + klDiv Q Π`. The **Gibbs variational principle** says that its minimum is
`-log Z`, with `Z = partitionFunction μ Λ z β H`, and that the finite-volume Gibbs measure
`Z⁻¹ z^{n(x)} e^{-β H x} Π`, the law `configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x`, is the
only minimiser.

At `β = 0` the Gibbs measure of an energy with infinite values can charge the set `{H = ⊤}`. It is
then not among the admissible `Q`, and the bound `-log Z` is not attained by an admissible `Q`.

The number of points need not be assumed integrable. A probability measure of finite relative
entropy with respect to `Π` has a finite mean number of points, and so has the Gibbs measure when
its mean energy is finite. For every other `Q` the relative entropy is infinite, so the value
given to `E_Q n` does not matter.

The energy is not assumed measurable. The integrability of `H` under `Q` is enough, and the
partition function is then a lower integral.

## Main statements

* `TauCeti.Probability.gibbs_variational`: the variational principle for a stable energy, `z > 0`
  and `β ≥ 0`.
* `TauCeti.Probability.gibbs_variational_of_partitionFunction_ne_top`: the same for any energy and
  `β` with `Z < ∞`.
* `TauCeti.Probability.integrable_card_of_klDiv_poissonConfigLaw_ne_top`: finite relative entropy
  with respect to the Poisson law gives a finite mean number of points.
* `TauCeti.Probability.integrable_card_configLaw_gibbsWeight`: under a Gibbs measure of finite mean
  energy the number of points has finite mean.

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in *Stochastic Geometry*,
  Lecture Notes in Mathematics 2237, Springer, 2019, Proposition 5.1, (5.7)–(5.8), p. 189.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti.Probability

variable {S : Type*}

/-- The bound `n(x) a ≤ |β H x| a + (2 e z)^{n(x)}` for a number `a` that is at most the Gibbs
weight `z^{n(x)} e^{-β H x}`: either `n(x) ≤ |β H x|`, or `a ≤ (e z)^{n(x)}`. -/
private theorem natCast_card_mul_le {z : ℝ≥0} {β : ℝ} {H : Finset S → WithTop ℝ} {x : Finset S}
    {a : ℝ≥0} (ha : a ≤ z ^ x.card * gibbsWeight β H x) :
    (x.card : ℝ≥0∞) * a ≤ ‖β * (H x).untopD 0‖ₑ * a +
      ((2 * (z * Real.toNNReal (Real.exp 1)) : ℝ≥0) : ℝ≥0∞) ^ x.card := by
  by_cases hn : (x.card : ℝ) ≤ |β * (H x).untopD 0|
  · refine le_add_right (mul_le_mul_left ?_ _)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hn
  refine le_add_left ?_
  have hw : gibbsWeight β H x ≤ Real.toNNReal (Real.exp 1) ^ x.card := by
    rw [← Real.toNNReal_pow (Real.exp_pos _).le, Real.exp_one_pow]
    by_cases hx : H x = ⊤
    · refine (?_ : gibbsWeight β H x ≤ 1).trans ?_
      · rw [gibbsWeight_def, dite_eq_left hx]
        split_ifs <;> simp
      · simp
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hx
      rw [gibbsWeight_of_eq_coe ha.symm]
      rw [← ha, WithTop.untopD_coe, not_le] at hn
      refine Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 ?_)
      linarith [neg_abs_le (β * a)]
  have h2 : (x.card : ℝ≥0) ≤ 2 ^ x.card := by exact_mod_cast Nat.lt_two_pow_self.le
  have h : (x.card : ℝ≥0) * a ≤ (2 * (z * Real.toNNReal (Real.exp 1))) ^ x.card := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul' h2 (ha.trans (mul_le_mul_right hw _))
  exact_mod_cast h

variable [MeasurableSpace S] [MeasurableEq S] {μ : Measure S} {Λ : Set S}

/-- **Finite relative entropy bounds the mean number of points.** In a space with measurable
diagonal, a σ-finite measure on finite configurations of finite relative entropy with respect to
the Poisson reference law has a finite mean number of points, since the number of points has
exponential moments under the Poisson law. -/
theorem integrable_card_of_klDiv_poissonConfigLaw_ne_top {Q : Measure (Finset S)}
    [SigmaFinite Q] (hQ : klDiv Q (poissonConfigLaw μ Λ) ≠ ∞) :
    Integrable (fun x ↦ (x.card : ℝ)) Q := by
  rcases eq_zero_or_neZero Q with rfl | _
  · exact integrable_zero_measure
  have hΛ : μ Λ ≠ ∞ := fun hΛ ↦ hQ <| by
    rw [poissonConfigLaw_eq_zero_of_measure_eq_top μ hΛ, klDiv_zero_right]
  have := isProbabilityMeasure_poissonConfigLaw μ hΛ
  refine integrable_of_integrable_exp_of_klDiv_ne_top (ae_of_all _ fun x ↦ Nat.cast_nonneg _)
    ⟨by fun_prop, ?_⟩ hQ
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  refine lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_)
    (lintegral_pow_card_poissonConfigLaw_ne_top μ Λ (Real.toNNReal (Real.exp 1))).lt_top
  rw [← Real.exp_one_pow, ENNReal.ofReal_pow (Real.exp_pos 1).le]
  rfl

variable {z : ℝ≥0} {β : ℝ} {H : Finset S → WithTop ℝ}

/-- In a space with measurable diagonal, a finite-volume Gibbs measure of finite mean energy has a
finite mean number of points. The energy need not be measurable. -/
theorem integrable_card_configLaw_gibbsWeight
    (hHi : Integrable (fun x ↦ (H x).untopD 0)
      (configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x)) :
    Integrable (fun x ↦ (x.card : ℝ)) (configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x) := by
  have hw : AEMeasurable (fun x ↦ z ^ x.card * gibbsWeight β H x)
      (configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x) := by
    refine (measurable_const.pow measurable_card).aemeasurable.mul ?_
    rcases eq_or_ne β 0 with rfl | hβ
    · exact (aemeasurable_const (b := 1)).congr
        (ae_of_all _ fun x ↦ (gibbsWeight_zero_left H x).symm)
    · -- the energy is finite where the weight is not zero
      refine (hHi.aemeasurable.const_mul (-β)).exp.real_toNNReal.congr ?_
      filter_upwards [ae_ne_zero_configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x] with x hx
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 fun h ↦
        (mul_ne_zero_iff.1 hx).2 (gibbsWeight_of_eq_top h hβ)
      rw [gibbsWeight_of_eq_coe ha.symm, ← ha, WithTop.untopD_coe]
  obtain ⟨g, hg, hgw, hG⟩ := exists_measurable_le_configLaw_eq hw
  rw [hG] at hHi ⊢
  by_cases hZ : ∫⁻ x, (g x : ℝ≥0∞) ∂poissonConfigLaw μ Λ = 0
  · rw [configLaw_eq_zero_of_lintegral_eq_zero hg.aemeasurable hZ]
    exact integrable_zero_measure
  refine ⟨by fun_prop, ?_⟩
  have hfin := (hHi.const_mul β).2
  rw [hasFiniteIntegral_iff_eNorm, lintegral_configLaw hg.aemeasurable] at hfin ⊢
  simp only [Real.eNorm_natCast]
  refine (ENNReal.div_le_div_right (lintegral_mono fun x ↦
    natCast_card_mul_le (hgw x)) _).trans_lt ?_
  rw [lintegral_add_right _ (measurable_const.pow measurable_card), ENNReal.add_div]
  exact ENNReal.add_lt_top.2 ⟨hfin, (ENNReal.div_lt_top
    (lintegral_pow_card_poissonConfigLaw_ne_top μ Λ _) hZ)⟩

/-- **The Gibbs variational principle.** In a space with measurable diagonal, let `H` be an
energy, measurable or not, `z ≠ 0`, and let `Z = partitionFunction μ Λ z β H` be finite. For every
probability measure `Q` on finite configurations with `Q(H = ⊤) = 0` and `H` integrable,
`-log Z ≤ β E_Q H - log z E_Q n + klDiv Q (poissonConfigLaw μ Λ)`, with equality exactly when `Q` is
the Gibbs measure `Z⁻¹ z^{n(x)} e^{-β H x} · poissonConfigLaw μ Λ`. For a stable energy and `β ≥ 0`
see `TauCeti.Probability.gibbs_variational`. -/
theorem gibbs_variational_of_partitionFunction_ne_top (hz : z ≠ 0)
    (hZ : partitionFunction μ Λ z β H ≠ ∞) (Q : Measure (Finset S)) [IsProbabilityMeasure Q]
    (hQH : Q {x | H x = ⊤} = 0) (hQi : Integrable (fun x ↦ (H x).untopD 0) Q) :
    ((-Real.log (partitionFunction μ Λ z β H).toReal : ℝ) : EReal) ≤
        ((β * ∫ x, (H x).untopD 0 ∂Q - Real.log z * ∫ x, (x.card : ℝ) ∂Q : ℝ) : EReal) +
          klDiv Q (poissonConfigLaw μ Λ) ∧
      (((-Real.log (partitionFunction μ Λ z β H).toReal : ℝ) : EReal) =
          ((β * ∫ x, (H x).untopD 0 ∂Q - Real.log z * ∫ x, (x.card : ℝ) ∂Q : ℝ) : EReal) +
            klDiv Q (poissonConfigLaw μ Λ) ↔
        Q = configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x) := by
  -- if the relative entropy is infinite, only `Q ≠ G` for the Gibbs measure `G` is to be shown
  have key (hkl : klDiv Q (poissonConfigLaw μ Λ) = ∞)
      (hne : Q ≠ configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x) (a b : ℝ) :
      (a : EReal) ≤ b + klDiv Q (poissonConfigLaw μ Λ) ∧
        ((a : EReal) = b + klDiv Q (poissonConfigLaw μ Λ) ↔
          Q = configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x) := by
    rw [hkl, EReal.coe_ennreal_top, EReal.coe_add_top]
    exact ⟨le_top, iff_of_false (EReal.coe_ne_top _) hne⟩
  by_cases hcard : Integrable (fun x ↦ (x.card : ℝ)) Q
  swap
  · refine key (not_ne_iff.1 (mt integrable_card_of_klDiv_poissonConfigLaw_ne_top hcard)) ?_ _ _
    rintro rfl
    exact hcard (integrable_card_configLaw_gibbsWeight hQi)
  by_cases hΛ : μ Λ = ∞
  · have h0 : poissonConfigLaw μ Λ = 0 := poissonConfigLaw_eq_zero_of_measure_eq_top μ hΛ
    refine key (by rw [h0, klDiv_zero_right]) ?_ _ _
    rw [configLaw_def, h0, withDensity_zero_left]
    exact IsProbabilityMeasure.ne_zero Q
  have := isProbabilityMeasure_poissonConfigLaw μ hΛ
  have hne : ∀ᵐ x ∂Q, H x ≠ ⊤ := ae_iff.2 (by simpa using hQH)
  have hlog : ∀ᵐ x ∂Q, Real.log (z ^ x.card * gibbsWeight β H x : ℝ≥0) =
      x.card * Real.log z - β * (H x).untopD 0 :=
    hne.mono fun x hx ↦ log_pow_card_mul_gibbsWeight hz β hx
  have hint : β * ∫ x, (H x).untopD 0 ∂Q - Real.log z * ∫ x, (x.card : ℝ) ∂Q =
      -∫ x, Real.log (z ^ x.card * gibbsWeight β H x : ℝ≥0) ∂Q := by
    rw [integral_congr_ae hlog, integral_sub (hcard.mul_const _) (hQi.const_mul β),
      integral_mul_const, integral_const_mul]
    ring
  have hh0 : ∀ᵐ x ∂Q, z ^ x.card * gibbsWeight β H x ≠ 0 :=
    hne.mono fun x hx ↦ mul_ne_zero (pow_ne_zero _ hz) (gibbsWeight_pos_of_ne_top hx).ne'
  have hi := ((hcard.mul_const (Real.log z)).sub (hQi.const_mul β)).congr
    (hlog.mono fun _ hx ↦ hx.symm)
  rw [partitionFunction_def] at hZ ⊢
  rw [hint, configLaw_def]
  exact ⟨neg_log_lintegral_le_neg_integral_log_add_klDiv hh0 hi hZ,
    neg_log_lintegral_eq_neg_integral_log_add_klDiv_iff hh0 hi hZ⟩

/-- **The Gibbs variational principle for a stable energy.** In a space with measurable diagonal,
let `H` be a stable energy, `z > 0` and `β ≥ 0`. For every probability measure `Q` on
finite configurations with `Q(H = ⊤) = 0` and `H` integrable,
`-log Z ≤ β E_Q H - log z E_Q n + klDiv Q (poissonConfigLaw μ Λ)` with
`Z = partitionFunction μ Λ z β H`, and equality holds exactly when `Q` is the Gibbs measure
`Z⁻¹ z^{n(x)} e^{-β H x} · poissonConfigLaw μ Λ`. -/
theorem gibbs_variational (hst : IsStableEnergy H) (hz : 0 < z) (hβ : 0 ≤ β)
    (Q : Measure (Finset S)) [IsProbabilityMeasure Q]
    (hQH : Q {x | H x = ⊤} = 0) (hQi : Integrable (fun x ↦ (H x).untopD 0) Q) :
    ((-Real.log (partitionFunction μ Λ z β H).toReal : ℝ) : EReal) ≤
        ((β * ∫ x, (H x).untopD 0 ∂Q - Real.log z * ∫ x, (x.card : ℝ) ∂Q : ℝ) : EReal) +
          klDiv Q (poissonConfigLaw μ Λ) ∧
      (((-Real.log (partitionFunction μ Λ z β H).toReal : ℝ) : EReal) =
          ((β * ∫ x, (H x).untopD 0 ∂Q - Real.log z * ∫ x, (x.card : ℝ) ∂Q : ℝ) : EReal) +
            klDiv Q (poissonConfigLaw μ Λ) ↔
        Q = configLaw μ Λ fun x ↦ z ^ x.card * gibbsWeight β H x) :=
  gibbs_variational_of_partitionFunction_ne_top hz.ne'
    (hst.partitionFunction_ne_top μ Λ z hβ) Q hQH hQi

end TauCeti.Probability
