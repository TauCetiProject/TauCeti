/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.WeakLumpability
import TauCeti.MeasureTheory.Function.AEEqOfLIntegral.Mul
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Probability.MarkovChain.Stationary

/-!
# The Burke–Rosenblatt theorem for fibres of finite mass

If a measurable observation of a reversible chain is Markov from the reversible law, its
transition probabilities agree with those of the original chain into the observed sets,
almost everywhere on each finite-mass fibre over a measurable singleton.
If singletons are measurable in the observation space, every fibre has finite mass and
every state has positive mass, the agreement holds pointwise and the same kernel works
for every initial law.

The fibrewise argument allows infinite reversible measures. For finite measures,
`IsReversible.ae_apply_preimage_eq_of_map_markovChainLaw_eq` gives almost everywhere
agreement on the whole space without requiring measurable singletons.

The key is to condition on the middle observation of a word of length three. By reversibility,
a test on the previous state weights the middle state by the probability of passing that
test on the next step. Repeating the test thus gives a second moment. The Markov property
of the observations identifies it with the mixed moment and the square of the predicted
probability, so `TauCeti.ae_eq_of_lintegral_mul_eq` gives the agreement.

## References

* C. J. Burke and M. Rosenblatt, *A Markovian function of a Markov chain*,
  Ann. Math. Statist. 29 (1958), 1112–1122, as stated in E. Crane, Á. Gutiérrez,
  E. Russell and M. Wildon, *Weak lumping of left-invariant random walks on left cosets
  of finite groups*, arXiv:2412.19742v1, Theorem 2.23.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}

variable {η : Kernel T T} [IsMarkovKernel η] {f : S → T}

-- Test the past against A, observe b at time one and test the future against C.
private theorem block_moment (hrev : κ.IsReversible π) (hf : Measurable f)
    (hlaw : (markovChainLaw π κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (π.map f) η)
    {A C : Set T} (hA : MeasurableSet A) {b : T} (hmb : MeasurableSet {b})
    (hC : MeasurableSet C) :
    ∫⁻ x in f ⁻¹' {b}, κ x (f ⁻¹' A) * κ x (f ⁻¹' C) ∂π =
      (∫⁻ x in f ⁻¹' {b}, κ x (f ⁻¹' A) ∂π) * η b C := by
  let H := (fun ω : ℕ → T ↦ ω 0) ⁻¹' A ∩ (fun ω ↦ ω 1) ⁻¹' {b}
  have hH : MeasurableSet[Filtration.piLE 1] H :=
    (hA.preimage (Filtration.adapted_piLE.measurable_le (Nat.zero_le 1))).inter
      (hmb.preimage (Filtration.adapted_piLE 1))
  have hH' := Filtration.piLE.le 1 _ hH
  have heq := Measure.markovChainLaw_inter_preimage_eval_add_of_const (π.map f) η
    (k := 1) (a := b) hH (fun _ h ↦ h.2) hC
  have hm : Measurable (fun (ω : ℕ → S) n ↦ f (ω n)) := by fun_prop
  rw [pow_one, ← hlaw, Measure.map_apply hm (hH'.inter (hC.preimage (measurable_pi_apply _))),
    Measure.map_apply hm hH', Set.preimage_inter] at heq
  have hb := hf hmb
  have hhist : MeasurableSet[Filtration.piLE 1] ((fun (ω : ℕ → S) n ↦ f (ω n)) ⁻¹' H) :=
    ((hf hA).preimage (Filtration.adapted_piLE.measurable_le (Nat.zero_le 1))).inter
      (hb.preimage (Filtration.adapted_piLE 1))
  -- Pulling back the test at time two gives the test against the preimage of C.
  have hstep :=
    (Measure.markovChainLaw_inter_preimage_eval_add π κ 1 1 hhist (hf hC)).symm.trans heq
  rw [pow_one] at hstep
  have hmid : ((markovChainLaw π κ).restrict ((fun ω n ↦ f (ω n)) ⁻¹' H)).map (fun ω ↦ ω 1) =
      (π.restrict (f ⁻¹' {b})).withDensity (fun x ↦ κ x (f ⁻¹' A)) := by
    rw [← restrict_withDensity hb, ← hrev.markovChainLaw_restrict_map_eval_one (hf hA),
      Measure.restrict_map (measurable_pi_apply 1) hb,
      Measure.restrict_restrict (hb.preimage (measurable_pi_apply 1)), Set.inter_comm]
    -- Both restrictions now test the observed states at times zero and one.
    rfl
  have hmass := congrArg (fun μ : Measure S ↦ μ Set.univ) hmid
  simp only [Measure.map_apply (measurable_pi_apply 1) .univ, Set.preimage_univ,
    Measure.restrict_apply_univ, withDensity_apply _ .univ, Measure.restrict_univ] at hmass
  rw [← MeasureTheory.lintegral_map (κ.measurable_coe (hf hC)) (measurable_pi_apply 1), hmid, hmass,
    lintegral_withDensity_eq_lintegral_mul _ (κ.measurable_coe (hf hA))
      (κ.measurable_coe (hf hC))] at hstep
  exact hstep

/-- In a reversible chain with Markov observations, the probability of stepping into
an observed event agrees with the observed transition almost everywhere on each
finite-mass fibre over a measurable singleton. -/
theorem IsReversible.ae_eq_on_fiber_of_map_markovChainLaw (hrev : κ.IsReversible π)
    (hf : Measurable f)
    (hlaw : (markovChainLaw π κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (π.map f) η)
    {b : T} (hmb : MeasurableSet {b}) (hb : π (f ⁻¹' {b}) ≠ ∞)
    {C : Set T} (hC : MeasurableSet C) :
    (fun x ↦ κ x (f ⁻¹' C)) =ᵐ[π.restrict (f ⁻¹' {b})] fun _ ↦ η b C := by
  have h₁ := block_moment hrev hf hlaw MeasurableSet.univ hmb hC
  simp only [Set.preimage_univ, measure_univ, one_mul, setLIntegral_one] at h₁
  have h₂ := block_moment hrev hf hlaw hC hmb hC
  refine TauCeti.ae_eq_of_lintegral_mul_eq (κ.measurable_coe (hf hC)).aemeasurable
    aemeasurable_const ?_ h₂ ?_ ?_
  · rw [h₁]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hb (measure_ne_top _ _)) (measure_ne_top _ _)
  · rw [lintegral_mul_const _ (κ.measurable_coe (hf hC))]
  · rw [MeasureTheory.setLIntegral_const, h₁]
    ac_rfl

/-- At a state of positive mass in a finite-mass fibre over a measurable singleton,
the observed transition law is the image of the original law under the observation map. -/
theorem IsReversible.map_apply_of_map_markovChainLaw (hrev : κ.IsReversible π)
    (hf : Measurable f)
    (hlaw : (markovChainLaw π κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (π.map f) η)
    (x : S) (hx : 0 < π {x}) (hfx : MeasurableSet {f x}) (hfin : π (f ⁻¹' {f x}) ≠ ∞) :
    (κ x).map f = η (f x) := by
  ext C hC
  rw [Measure.map_apply hf hC]
  have h := hrev.ae_eq_on_fiber_of_map_markovChainLaw hf hlaw hfx hfin hC
  have hmem := (ae_restrict_iff' (hf hfx)).mp h
  exact hmem.self_of_ae_of_measure_singleton_ne_zero hx.ne' rfl

variable [MeasurableSingletonClass T]

/-- For a reversible measure charging every state and finite on each fibre, any kernel
realizing the observed path law already gives a lumping. -/
theorem IsReversible.isLumping_of_map_markovChainLaw (hrev : κ.IsReversible π)
    (hpos : ∀ x, 0 < π {x}) (hf : Measurable f) (hfin : ∀ t, π (f ⁻¹' {t}) ≠ ∞)
    (hlaw : (markovChainLaw π κ).map (fun ω n ↦ f (ω n)) = markovChainLaw (π.map f) η) :
    κ.IsLumping f η := by
  rw [isLumping_def]
  intro x t
  rw [← Measure.map_apply hf (measurableSet_singleton t),
    hrev.map_apply_of_map_markovChainLaw hf hlaw x (hpos x)
      (measurableSet_singleton _) (hfin (f x))]

/-- Lumping from a reversible measure charging each state and finite on each fibre forces
the Kemeny–Snell block condition, even without countability of the space of blocks. -/
theorem IsLumpableFrom.lumping_condition (h : κ.IsLumpableFrom f π)
    (hrev : κ.IsReversible π) (hpos : ∀ x, 0 < π {x}) (hf : Measurable f)
    (hfin : ∀ t, π (f ⁻¹' {t}) ≠ ∞) :
    ∀ x y, f x = f y → ∀ t, κ x (f ⁻¹' {t}) = κ y (f ⁻¹' {t}) := by
  obtain ⟨η, hη, hlaw⟩ := isLumpableFrom_def.mp h
  have hrow := isLumping_def.mp (hrev.isLumping_of_map_markovChainLaw hpos hf hfin hlaw)
  intro x y hxy t
  rw [hrow, hxy, hrow]

/-- **Burke–Rosenblatt.** Lumping from a reversible measure charging every state
and finite on each fibre implies strong lumpability. -/
theorem IsLumpableFrom.isStronglyLumpable (h : κ.IsLumpableFrom f π)
    (hrev : κ.IsReversible π) (hpos : ∀ x, 0 < π {x}) (hf : Measurable f)
    (hfin : ∀ t, π (f ⁻¹' {t}) ≠ ∞) :
    κ.IsStronglyLumpable f := by
  obtain ⟨η, hη, hlaw⟩ := isLumpableFrom_def.mp h
  rw [isStronglyLumpable_def]
  refine ⟨η, hη, fun ν _ ↦ ν.markovChainLaw_map_comp κ η hf ?_⟩
  exact fun x ↦ hrev.map_apply_of_map_markovChainLaw hf hlaw x (hpos x)
    (measurableSet_singleton _) (hfin (f x))

end ProbabilityTheory.Kernel
