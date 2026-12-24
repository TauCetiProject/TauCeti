/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
public import TauCeti.Probability.Distributions.Gibbs.Potential

import TauCeti.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Function.LowerBound
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Relative entropy with respect to Gibbs laws

Finite relative entropy forces a finite Gibbs normalizer and, for positive strong convexity,
a finite second moment. With a second moment, either sign of the curvature bound suffices
for integrability of the potential. The change of reference formulas relate relative entropy
to Boltzmann entropy, potential energy and the log normalizer.
-/

public section

open MeasureTheory InformationTheory Set TauCeti
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {V : E → ℝ} {κ : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]

/-- Finite relative entropy for a nonzero law forces the Gibbs normalizer to be finite. -/
theorem TauCeti.integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top
    {X : Type*} [MeasureSpace X] {V : X → ℝ} {ν : Measure X} [NeZero ν]
    (hν : klDiv ν (gibbsMeasure V) ≠ ∞) : Integrable fun x ↦ Real.exp (-V x) := by
  by_contra hZ
  exact hν (by rw [gibbsMeasure_of_not_integrable hZ, klDiv_zero_right])

/-- Finite entropy and a second moment control the potential itself for either sign of the
convexity modulus, even when the potential grows faster than any polynomial. -/
theorem StrongConvexOn.integrable_of_hasFiniteMoment_of_klDiv_gibbsMeasure_ne_top
    (hV : StrongConvexOn univ κ V) (h₂ : HasFiniteMoment 2 ν)
    (hν : klDiv ν (gibbsMeasure V) ≠ ∞) : Integrable V ν := by
  have hZ := integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top hν
  have := TauCeti.isProbabilityMeasure_gibbsMeasure hZ
  -- Subtract a radial function whose negative exponential is integrable against Haar measure.
  have he : Integrable (fun x ↦ Real.exp (V x - ‖x‖)) (gibbsMeasure V) := by
    rw [integrable_gibbsMeasure_iff hZ]
    refine (integrable_exp_neg_mul_norm volume one_pos).congr (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, ← Real.exp_add, one_mul]
    congr 1
    ring
  have hp : Integrable (fun x ↦ max (V x - ‖x‖) 0) ν := by
    apply integrable_of_integrable_exp_of_klDiv_ne_top (.of_forall fun x ↦ le_max_right _ _) _ hν
    exact (he.sup (integrable_const (Real.exp 0))).congr (.of_forall fun x ↦
      Real.exp_monotone.map_max.symm)
  obtain ⟨a, ha⟩ := hV.exists_add_mul_sq_norm_le (c := κ / 2 - 1) (by linarith)
  have hs := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 h₂.memLp_id
  have hn : Integrable (fun x ↦ ‖x‖) ν := (h₂.memLp_id.integrable (by norm_num)).norm
  refine integrable_of_le_of_le (continuousOn_univ.1
    (hV.continuousOn isOpen_univ)).aestronglyMeasurable (.of_forall ha) (.of_forall fun x ↦ ?_)
    ((integrable_const a).add (hs.const_mul (κ / 2 - 1))) (hp.add hn)
  simp only [Pi.add_apply]
  exact sub_le_iff_le_add.mp (le_max_left _ _)

/-- Finite entropy relative to a strongly convex Gibbs law implies a finite second moment. -/
theorem StrongConvexOn.hasFiniteMoment_two_of_klDiv_gibbsMeasure_ne_top
    (hV : StrongConvexOn univ κ V) (hκ : 0 < κ) (hν : klDiv ν (gibbsMeasure V) ≠ ∞) :
    HasFiniteMoment 2 ν := by
  have := hV.isProbabilityMeasure_gibbsMeasure hκ
  have hc : 0 < κ / 4 := by positivity
  have hi := integrable_of_integrable_exp_of_klDiv_ne_top
    (.of_forall fun x ↦ mul_nonneg hc.le (sq_nonneg ‖x‖))
    (hV.integrable_exp_mul_sq_norm_gibbsMeasure (by linarith)) hν
  exact hasFiniteMoment_iff_memLp_id.2 ((memLp_two_iff_integrable_sq_norm
    aestronglyMeasurable_id).2 ((integrable_smul_iff hc.ne' (fun x : E ↦ ‖x‖ ^ 2)).1 hi))

namespace MeasureTheory.Integrable

variable {X : Type*} [MeasureSpace X] {W : X → ℝ} {ρ : Measure X} [IsProbabilityMeasure ρ]

/-- Relative entropy against a Gibbs law splits into Boltzmann entropy, potential energy and
the log normalizer. This holds also for infinite relative entropy. -/
theorem klDiv_gibbsMeasure_eq_boltzmannEntropy_add [NeZero (volume : Measure X)]
    (hZ : Integrable fun x ↦ Real.exp (-W x)) (hi : Integrable W ρ) :
    (klDiv ρ (gibbsMeasure W) : EReal) =
      boltzmannEntropy volume ρ +
        (((∫ x, W x ∂ρ) + Real.log (∫ x, Real.exp (-W x)) : ℝ) : EReal) := by
  rw [gibbsMeasure_def, klDiv_tilted_eq_boltzmannEntropy hZ hi.neg, probReal_univ, one_mul]
  rw [← EReal.coe_one, EReal.add_sub_cancel_right, integral_neg, EReal.coe_neg,
    sub_eq_add_neg, neg_neg,
    add_assoc, EReal.coe_add]

/-- Recover the Boltzmann entropy from the real relative entropy at a finite-entropy law. -/
theorem boltzmannEntropy_eq_toReal_klDiv_gibbsMeasure_sub (hi : Integrable W ρ)
    (hk : klDiv ρ (gibbsMeasure W) ≠ ∞) :
    boltzmannEntropy volume ρ =
      ((klDiv ρ (gibbsMeasure W)).toReal - ((∫ x, W x ∂ρ) + Real.log (∫ x, Real.exp (-W x))) :
        ℝ) := by
  have hac := (klDiv_ne_top_iff.1 hk).1.trans (gibbsMeasure_absolutelyContinuous W)
  have : NeZero (volume : Measure X) := ⟨fun h ↦
    NeZero.ne ρ (Measure.absolutelyContinuous_zero_iff.mp (h ▸ hac))⟩
  have he : (((klDiv ρ (gibbsMeasure W)).toReal : ℝ) : EReal) =
      (klDiv ρ (gibbsMeasure W) : EReal) := by
    rw [← EReal.toReal_coe_ennreal]
    exact EReal.coe_toReal (by simpa) (EReal.coe_ennreal_ne_bot _)
  rw [EReal.coe_sub, he,
    klDiv_gibbsMeasure_eq_boltzmannEntropy_add
      (integrable_exp_neg_of_klDiv_gibbsMeasure_ne_top hk) hi,
    EReal.add_sub_cancel_right]

end MeasureTheory.Integrable
