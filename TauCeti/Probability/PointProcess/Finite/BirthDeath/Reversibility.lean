/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.BirthDeath.Basic
public import TauCeti.Probability.PointProcess.Finite.ConfigLaw
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.MeasurableSpace.Graph
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.PointProcess.Finite.GNZ
import TauCeti.Probability.PointProcess.Finite.JointMeasurability

/-!
# Reversibility of the birth–death Metropolis–Hastings kernel

The birth–death Metropolis–Hastings kernel for the unnormalised density `h` is reversible with
respect to `h · Π_W`, where `Π_W = poissonConfigLaw μ W` is the Poisson reference law of the window
`W` with a diffuse intensity `μ`. Hence the normalised target `configLaw μ W h` is invariant.

The flow of accepted births from `x` to `x ∪ {ξ}` and the flow of accepted deaths back are both

  `min (p h(x) φ(ξ) / c) ((1 - p) h(x ∪ {ξ}) / (n(x) + 1))`

against `Π_W(dx) μ(dξ)`, where `c = ∫_W φ dμ`; for the deaths this is the Mecke equation
`TauCeti.lintegral_sum_erase_poissonConfigLaw`.

Reversibility needs neither local stability of `h` nor `p < 1`: it holds for all measurable `φ` and
`h`. If `∫_W φ dμ` is `0` or `∞`, no birth is proposed. If it is `∞` and `p < 1`, every death from a
configuration with `h x ≠ 0` is rejected. If it is `0`, this holds for almost every configuration
under the target, as `φ = 0` almost everywhere on `W`.

## Main results

* `TauCeti.isReversible_birthDeathKernel`: reversibility with respect to `h · Π_W`.
* `TauCeti.invariant_birthDeathKernel`: invariance of `configLaw μ W h`.
* `TauCeti.birthDeathKernel_isReversible`: the three statements under the standing hypotheses
  `TauCeti.IsBirthDeathSetting`.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman and Hall/CRC, 2004, Proposition 7.12.
* M. N. M. van Lieshout, *Theory of Spatial Statistics: A Concise Introduction*, Chapman and
  Hall/CRC, 2019, Theorem 4.5.
-/

public section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S] [DecidableEq S] {μ : Measure S} {W : Set S}
  {φ : S → ℝ≥0} {p : ℝ≥0} {h : Finset S → ℝ≥0} {Q : Kernel (Finset S) (Finset S)}

/-- The common density of the accepted births `x → x ∪ {ξ}` and of the accepted deaths back. -/
private noncomputable def birthDeathFlow (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (h : Finset S → ℝ≥0) (ξ : S) (x : Finset S) : ℝ≥0∞ :=
  min (p * (∫⁻ u in W, φ u ∂μ)⁻¹ * (h x * φ ξ))
    (((1 - p : ℝ≥0) : ℝ≥0∞) * h (insert ξ x) / (x.card + 1))

/-- An identity in `ℝ≥0∞`: the ratio in the acceptance probability of a birth is the quotient of
the two proposal flows. -/
private theorem birth_ratio {c N : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) (hN : N ≠ 0) (hN' : N ≠ ∞)
    (A q H F r : ℝ≥0∞) :
    A * q * c / (H * F * r * N) = q * A / N / (r * c⁻¹ * (H * F)) := by
  have hden : r * c⁻¹ * (H * F) = c⁻¹ * (H * F * r) := by ring
  rw [hden, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (.inr hN') (.inr hN),
    ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.2 hc')) (.inl (ENNReal.inv_ne_top.2 hc)), inv_inv]
  ring

/-- An identity in `ℝ≥0∞`: the ratio in the acceptance probability of a death is the quotient of
the two proposal flows. The integral `c` may be `0` or `∞`. -/
private theorem death_ratio {q H N : ℝ≥0∞} (hq : H * q ≠ 0) (hq' : H * q ≠ ∞) (hN : N ≠ 0)
    (hN' : N ≠ ∞) (A F r c : ℝ≥0∞) :
    A * F * r * N / (H * q * c) = r * c⁻¹ * (A * F) / (q * H / N) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (.inl hq) (.inl hq'),
    ENNReal.mul_inv (.inr (ENNReal.inv_ne_top.2 hN)) (.inr (ENNReal.inv_ne_zero.2 hN')), inv_inv,
    mul_comm q H]
  ring

/-- The mass of the proposed births `x → x ∪ {ξ}`, thinned by the acceptance probability. -/
private theorem birth_mul_acceptance (hc : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ 0) {x : Finset S} {ξ : S}
    (hξ : ξ ∉ x) :
    p * (∫⁻ u in W, φ u ∂μ)⁻¹ * (h x * φ ξ) * birthDeathAcceptance μ W φ p h x (insert ξ x) =
      birthDeathFlow μ W φ p h ξ x := by
  rcases eq_or_ne (h x) 0 with hx | hx
  · simp [birthDeathFlow, hx]
  rcases eq_or_ne (∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ) ∞ with hc' | hc'
  · simp [birthDeathFlow, hc']
  have hci := ENNReal.inv_ne_top.2 hc
  rw [birthDeathAcceptance_insert hx hξ, birth_ratio hc hc' (by simp) (by finiteness),
    ENNReal.mul_min_one_div (by finiteness), birthDeathFlow]

/-- The mass of the proposed deaths `x → x ∖ {η}`, thinned by the acceptance probability. -/
private theorem death_mul_acceptance {x : Finset S} {η : S} (hη : η ∈ x) :
    ((1 - p : ℝ≥0) : ℝ≥0∞) * h x / x.card * birthDeathAcceptance μ W φ p h x (x.erase η) =
      birthDeathFlow μ W φ p h η (x.erase η) := by
  have hcard : ((x.erase η).card : ℝ≥0∞) + 1 = x.card := by
    exact_mod_cast Finset.card_erase_add_one hη
  have hn : (x.card : ℝ≥0∞) ≠ 0 := by simpa using Finset.ne_empty_of_mem hη
  rw [birthDeathFlow, Finset.insert_erase hη, hcard]
  rcases eq_or_ne (h x) 0 with hx | hx
  · simp [hx]
  rcases eq_or_ne ((1 - p : ℝ≥0) : ℝ≥0∞) 0 with hq | hq
  · simp [hq]
  rw [birthDeathAcceptance_erase hx hη,
    death_ratio (mul_ne_zero (ENNReal.coe_ne_zero.2 hx) hq) (by finiteness) hn (by finiteness),
    ENNReal.mul_min_one_div (ENNReal.div_ne_top (by finiteness) hn), min_comm]

/-- The accepted part of the proposal from `x`, weighted by `h x`: births, and deaths or the
stay at `∅`. -/
private theorem mul_lintegral_acceptance [MeasurableSpace.CountablySeparated S]
    [NullSingletonClass (μ.restrict W)] (hφ : Measurable φ)
    (hh : Measurable h) (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) (x : Finset S)
    {F : Finset S → ℝ≥0∞} (hF : Measurable F) :
    h x * ∫⁻ y, birthDeathAcceptance μ W φ p h x y * F y ∂Q x =
      ∫⁻ ξ in W, birthDeathFlow μ W φ p h ξ x * F (insert ξ x) ∂μ +
        if x = ∅ then ((1 - p : ℝ≥0) : ℝ≥0∞) * (h ∅ * F ∅)
        else ∑ η ∈ x, birthDeathFlow μ W φ p h η (x.erase η) * F (x.erase η) := by
  have ha : Measurable (birthDeathAcceptance μ W φ p h x) :=
    (measurable_birthDeathAcceptance μ W hφ p hh).of_uncurry_left
  rw [hQ, lintegral_birthDeathProposal hφ.aemeasurable p x
    (F := fun y ↦ birthDeathAcceptance μ W φ p h x y * F y) (ha.mul hF), mul_add]
  congr 1
  · rcases eq_or_ne (∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ) 0 with hc | hc
    · -- Here `φ = 0` almost everywhere on `W`, and both sides vanish.
      have h0 := (lintegral_eq_zero_iff hφ.coe_nnreal_ennreal).1 hc
      have hl : ∫⁻ ξ in W, φ ξ * (birthDeathAcceptance μ W φ p h x (insert ξ x) *
          F (insert ξ x)) ∂μ = 0 :=
        lintegral_eq_zero_of_ae_eq_zero (h0.mono fun ξ hξ ↦ by simp_all)
      have hr : ∫⁻ ξ in W, birthDeathFlow μ W φ p h ξ x * F (insert ξ x) ∂μ = 0 :=
        lintegral_eq_zero_of_ae_eq_zero (h0.mono fun ξ hξ ↦ by simp_all [birthDeathFlow])
      rw [hl, hr, mul_zero, mul_zero, mul_zero]
    have hci := ENNReal.inv_ne_top.2 hc
    rw [← mul_assoc, ← mul_assoc, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr_ae ?_
    filter_upwards [x.countable_toSet.ae_notMem (μ.restrict W)] with ξ hξ
    rw [← birth_mul_acceptance hc (by simpa using hξ)]
    ring
  · split_ifs with hx
    · simp only [hx, birthDeathAcceptance_self, one_mul]
      ring
    · simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η hη ↦ ?_
      rw [← death_mul_acceptance hη, div_eq_mul_inv]
      ring

/-- The flow is jointly measurable in the point and the configuration. -/
private theorem measurable_birthDeathFlow [MeasurableSpace.CountablySeparated S]
    (hφ : Measurable φ) (hh : Measurable h) :
    Measurable (uncurry (birthDeathFlow μ W φ p h)) := by
  have hn : Measurable fun z : S × Finset S ↦ (z.2.card : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_card.comp measurable_snd)
  unfold birthDeathFlow
  fun_prop

/-- The weight with which a birth `x → x ∪ {ξ}` from `A` to `B` is accepted. -/
private noncomputable def birthDeathFlowOn (μ : Measure S) (W : Set S) (φ : S → ℝ≥0) (p : ℝ≥0)
    (h : Finset S → ℝ≥0) (A B : Set (Finset S)) (ξ : S) (x : Finset S) : ℝ≥0∞ :=
  A.indicator 1 x * B.indicator 1 (insert ξ x) * birthDeathFlow μ W φ p h ξ x

/-- The flow between two measurable sets of configurations is jointly measurable. -/
private theorem measurable_birthDeathFlowOn [MeasurableSpace.CountablySeparated S]
    (hφ : Measurable φ) (hh : Measurable h) {A B : Set (Finset S)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) : Measurable (uncurry (birthDeathFlowOn μ W φ p h A B)) := by
  have hiA : Measurable (A.indicator (1 : Finset S → ℝ≥0∞)) := measurable_one.indicator hA
  have hiB : Measurable (B.indicator (1 : Finset S → ℝ≥0∞)) := measurable_one.indicator hB
  exact ((hiA.comp measurable_snd).mul (hiB.comp measurable_insert_config)).mul
    (measurable_birthDeathFlow hφ hh)

/-- The accepted flow from `x ∈ A` to `B`: births from `A` to `B`, deaths, which are reversed
births from `B` to `A`, and the mass that stays at `∅`. -/
private theorem indicator_mul_accepted [MeasurableSpace.CountablySeparated S]
    [NullSingletonClass (μ.restrict W)] [IsSFiniteKernel Q] (hφ : Measurable φ)
    (hh : Measurable h) (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x)
    (A : Set (Finset S)) {B : Set (Finset S)} (hB : MeasurableSet B) (x : Finset S) :
    A.indicator (fun x ↦ h x * Q.withDensity (birthDeathAcceptance μ W φ p h) x B) x =
      ∫⁻ ξ in W, birthDeathFlowOn μ W φ p h A B ξ x ∂μ +
        (∑ ξ ∈ x, birthDeathFlowOn μ W φ p h B A ξ (x.erase ξ) +
          if x = ∅ then ((1 - p : ℝ≥0) : ℝ≥0∞) * h ∅ * (A.indicator 1 ∅ * B.indicator 1 ∅)
          else 0) := by
  have hiB : Measurable (B.indicator (1 : Finset S → ℝ≥0∞)) := measurable_one.indicator hB
  have hx : Q.withDensity (birthDeathAcceptance μ W φ p h) x B =
      ∫⁻ y, birthDeathAcceptance μ W φ p h x y * B.indicator 1 y ∂Q x := by
    rw [← lintegral_indicator_one hB,
      Kernel.lintegral_withDensity _ (measurable_birthDeathAcceptance μ W hφ p hh) _ hiB]
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, hx, mul_lintegral_acceptance hφ hh hQ x hiB]
    congr 1
    · simp [birthDeathFlowOn, hxA, mul_comm]
    · split_ifs with h0
      · subst h0
        simp [hxA, mul_assoc]
      · rw [add_zero]
        refine Finset.sum_congr rfl fun η hη ↦ ?_
        simp [birthDeathFlowOn, Finset.insert_erase hη, hxA, mul_comm]
  · have hsum : ∑ ξ ∈ x, birthDeathFlowOn μ W φ p h B A ξ (x.erase ξ) = 0 :=
      Finset.sum_eq_zero fun η hη ↦ by simp [birthDeathFlowOn, Finset.insert_erase hη, hxA]
    rw [indicator_of_notMem hxA, hsum]
    split_ifs with h0
    · subst h0
      simp [birthDeathFlowOn, hxA]
    · simp [birthDeathFlowOn, hxA]

/-- The accepted flow from `A` to `B` is the flow of births from `A` to `B`, the flow of births
from `B` to `A`, and the mass that stays at `∅`. -/
private theorem setLIntegral_accepted [MeasurableSpace.CountablySeparated S]
    [NullSingletonClass (μ.restrict W)] [IsSFiniteKernel Q] (hφ : Measurable φ) (hW : μ W ≠ ∞)
    (hh : Measurable h) (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x)
    {A B : Set (Finset S)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, Q.withDensity (birthDeathAcceptance μ W φ p h) x B
        ∂(poissonConfigLaw μ W).withDensity (fun x ↦ (h x : ℝ≥0∞)) =
      ∫⁻ x, ∫⁻ ξ in W, birthDeathFlowOn μ W φ p h A B ξ x ∂μ ∂poissonConfigLaw μ W +
        (∫⁻ x, ∫⁻ ξ in W, birthDeathFlowOn μ W φ p h B A ξ x ∂μ ∂poissonConfigLaw μ W +
        ∫⁻ x, (if x = ∅ then ((1 - p : ℝ≥0) : ℝ≥0∞) * h ∅ * (A.indicator 1 ∅ * B.indicator 1 ∅)
          else 0) ∂poissonConfigLaw μ W) := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  have hAB := measurable_birthDeathFlowOn (μ := μ) (W := W) (p := p) hφ hh hA hB
  have hBA := measurable_birthDeathFlowOn (μ := μ) (W := W) (p := p) hφ hh hB hA
  -- The deaths from `A` to `B`, by the Mecke equation, are the births from `B` to `A`.
  have hmecke := lintegral_sum_erase_poissonConfigLaw μ (W := W) hBA.comp_toConfig_snd
  rw [lintegral_lintegral_swap hBA.aemeasurable] at hmecke
  have hbirth : Measurable fun x ↦ ∫⁻ ξ in W, birthDeathFlowOn μ W φ p h A B ξ x ∂μ :=
    hAB.lintegral_prod_left'
  rw [← hmecke, ← lintegral_add_left (measurable_sum_erase hBA),
    ← lintegral_add_left hbirth,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hh.coe_nnreal_ennreal
      (Kernel.measurable_coe _ hB) hA, ← lintegral_indicator hA]
  exact lintegral_congr (indicator_mul_accepted hφ hh hQ A hB)

variable [MeasurableSpace.CountablySeparated S] [NullSingletonClass (μ.restrict W)]

/-- **Reversibility of the birth–death algorithm.** If `μ` has no atoms in `W`, the
birth–death Metropolis–Hastings kernel for a measurable birth density `φ` and a measurable
unnormalised density `h` is reversible with respect to `h · poissonConfigLaw μ W`. -/
theorem isReversible_birthDeathKernel [IsSFiniteKernel Q] (hφ : Measurable φ)
    (hh : Measurable h) (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) :
    (birthDeathKernel μ W φ p h Q).IsReversible
      ((poissonConfigLaw μ W).withDensity fun x ↦ (h x : ℝ≥0∞)) := by
  rcases eq_or_ne (μ W) ∞ with hW | hW
  · intro A B _ _
    simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hW]
  rw [birthDeathKernel_def, Kernel.isReversible_metropolisHastings_iff]
  intro A B hA hB
  rw [setLIntegral_accepted hφ hW hh hQ hA hB,
    setLIntegral_accepted hφ hW hh hQ hB hA, add_left_comm]
  simp_rw [mul_comm (A.indicator (1 : Finset S → ℝ≥0∞) ∅)]

/-- **Invariance of the target.** If `μ` has no atoms in `W` and `p ≤ 1`, the normalised target
`configLaw μ W h` is invariant under the birth–death Metropolis–Hastings kernel. As for
reversibility, there is no condition on `∫_W φ dμ`. -/
theorem invariant_birthDeathKernel [IsSFiniteKernel Q] (hp : p ≤ 1) (hφ : Measurable φ)
    (hh : Measurable h) (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) :
    (birthDeathKernel μ W φ p h Q).Invariant (configLaw μ W h) := by
  have := isMarkovKernel_birthDeathKernel_of_apply_eq (h := h) hp hQ
  rw [configLaw_eq_weighted hh.aemeasurable, Measure.weighted_def]
  exact ((isReversible_birthDeathKernel hφ hh hQ).smul _).invariant

/-- Under the standing hypotheses of the birth–death algorithm, for a window without atoms, the
kernel is Markov, reversible with respect to `h · poissonConfigLaw μ W`, and leaves the normalised
target `configLaw μ W h` invariant. -/
theorem birthDeathKernel_isReversible [IsSFiniteKernel Q] (hs : IsBirthDeathSetting μ W φ p h)
    (hQ : ∀ x, Q x = birthDeathProposal μ W φ p x) :
    IsMarkovKernel (birthDeathKernel μ W φ p h Q) ∧
      (birthDeathKernel μ W φ p h Q).IsReversible
        ((poissonConfigLaw μ W).withDensity fun x ↦ (h x : ℝ≥0∞)) ∧
      (birthDeathKernel μ W φ p h Q).Invariant (configLaw μ W h) := by
  exact ⟨isMarkovKernel_birthDeathKernel_of_apply_eq hs.lt_one.le hQ,
    isReversible_birthDeathKernel hs.measurable_φ hs.measurable_h hQ,
    invariant_birthDeathKernel hs.lt_one.le hs.measurable_φ hs.measurable_h hQ⟩

end TauCeti
