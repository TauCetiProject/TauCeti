/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.Hoeffding
import TauCeti.Probability.Moments.Covariance.Quadrant
import TauCeti.Probability.Moments.Variance.Hoeffding

/-!
# The hypotheses of Hoeffding's covariance identity and of the independence criterion

Write `H` for the joint distribution function of `X` and `Y`, and `F`, `G` for the marginal ones.
Hoeffding's covariance identity `TauCeti.hoeffding_covariance` says that `H(x, y) - F(x) G(y)` is
integrable on the plane with integral `cov[X, Y; P]`, if `X`, `Y` and `X * Y` are integrable. Under
the same hypotheses, a positively quadrant dependent pair, that is one with `F(x) G(y) ≤ H(x, y)`
everywhere, is independent as soon as its covariance is `0`
(`MeasureTheory.Integrable.indepFun_of_pqd_of_covariance_eq_zero`). We show that none of these
hypotheses can be dropped.

* **The product.** For `X = Y` the integrand is integrable exactly when `X` is square integrable
  (`AEMeasurable.integrable_measureReal_le_and_le_sub_mul_self_iff`). Otherwise the pair is
  positively quadrant dependent and not independent, while its covariance is `0` by convention. An
  integrable example is `u ↦ u ^ (-1 / 2)` under the uniform law on `(0, 1)`.
* **One of the variables.** Let `Z ≥ 1` have infinite mean and take `X = Z`, `Y = -Z⁻¹`. Then `Y`
  and `X * Y = -1` are integrable but the integrand is not. The pair is positively quadrant
  dependent and not independent, and its covariance is `0` by convention. An example is
  `u ↦ max 1 u⁻¹` under the uniform law on `(0, 1)`.
* **Quadrant dependence.** For `X` uniform on `{-1, 0, 1}`, the variables `X` and `X ^ 2` are
  uncorrelated and not independent.
* **Zero covariance.** The indicator of an event of probability `p`, paired with itself, is
  positively quadrant dependent with covariance `p (1 - p)`. Here `H - F G` is `p (1 - p)` on
  `[0, 1) × [0, 1)` and `0` elsewhere.

## References

* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, November 1998, (17), p. 16, for the identity.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Examples.HoeffdingCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsZeroOrProbabilityMeasure P]
  {X Z : Ω → ℝ}

/-! ### The product must be integrable -/

/-- Without integrability of the product the independence criterion fails: a variable without a
second moment, for instance an integrable one, paired with itself is positively quadrant dependent
and has covariance `0` by convention, but it is not independent of itself. -/
theorem pqd_and_covariance_eq_zero_and_not_indepFun_self (hX : AEMeasurable X P)
    (hX2 : ¬ MemLp X 2 P) :
    (∀ x y, P.real {ω | X ω ≤ x} * P.real {ω | X ω ≤ y} ≤ P.real {ω | X ω ≤ x ∧ X ω ≤ y}) ∧
      cov[X, X; P] = 0 ∧ ¬ IndepFun X X P := by
  refine ⟨(monovary_self X).measureReal_le_mul_measureReal_le_le, ?_, fun h ↦ hX2 ?_⟩
  · rw [covariance_self hX, variance_of_not_memLp hX.aestronglyMeasurable hX2]
  · obtain ⟨c, hc⟩ := h.exists_ae_eq_const
    exact (memLp_congr_ae hc).2 (memLp_const c)

/-- Under the uniform law on `(0, 1)` the variable `u ↦ u ^ (-1 / 2)` is integrable. -/
theorem integrable_rpow_neg_half :
    Integrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) (volume.restrict (Ioo 0 1)) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)

/-- Under the uniform law on `(0, 1)` the variable `u ↦ u ^ (-1 / 2)` has no finite second
moment. -/
theorem not_memLp_two_rpow_neg_half :
    ¬ MemLp (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) 2 (volume.restrict (Ioo 0 1)) := by
  intro h
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioo 0 1) := by
    refine ((memLp_two_iff_integrable_sq integrable_rpow_neg_half.1).1 h).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
    norm_num
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h2)

/-- Without integrability of the product Hoeffding's identity fails: for `X = Y` the integrable
variable `u ↦ u ^ (-1 / 2)` on `(0, 1)`, the integrand is not integrable. -/
theorem not_integrable_rpow_neg_half :
    ¬ Integrable (fun p : ℝ × ℝ ↦
      (volume.restrict (Ioo 0 1)).real {u : ℝ | u ^ (-1 / 2 : ℝ) ≤ p.1 ∧ u ^ (-1 / 2 : ℝ) ≤ p.2} -
        (volume.restrict (Ioo 0 1)).real {u : ℝ | u ^ (-1 / 2 : ℝ) ≤ p.1} *
          (volume.restrict (Ioo 0 1)).real {u : ℝ | u ^ (-1 / 2 : ℝ) ≤ p.2}) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [integrable_rpow_neg_half.aemeasurable.integrable_measureReal_le_and_le_sub_mul_self_iff]
  exact not_memLp_two_rpow_neg_half

/-! ### Both variables must be integrable -/

omit [IsZeroOrProbabilityMeasure P] in
/-- The negative reciprocal of a variable `Z ≥ 1` is integrable. -/
theorem integrable_neg_inv [IsFiniteMeasure P] (hZ : AEMeasurable Z P) (h1 : ∀ ω, 1 ≤ Z ω) :
    Integrable (fun ω ↦ -(Z ω)⁻¹) P := by
  refine .of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ ?_)
  rw [norm_neg, norm_inv, Real.norm_of_nonneg (zero_le_one.trans (h1 ω))]
  exact inv_le_one_of_one_le₀ (h1 ω)

omit [IsZeroOrProbabilityMeasure P] in
/-- The mean of `-Z⁻¹` is negative for `Z ≥ 1`. -/
private theorem integral_neg_inv_neg [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (h1 : ∀ ω, 1 ≤ Z ω) : ∫ ω, -(Z ω)⁻¹ ∂P < 0 := by
  have hpos (ω : Ω) : 0 < (Z ω)⁻¹ := inv_pos.2 (zero_lt_one.trans_le (h1 ω))
  have hint : Integrable (fun ω ↦ (Z ω)⁻¹) P := by simpa using (integrable_neg_inv hZ h1).neg
  rw [integral_neg, neg_lt_zero, integral_pos_iff_support_of_nonneg (fun ω ↦ (hpos ω).le) hint,
    Function.support_eq_univ fun ω ↦ (hpos ω).ne', measure_univ]
  exact one_pos

omit [IsZeroOrProbabilityMeasure P] in
/-- The product of `Z ≥ 1` and `-Z⁻¹` is the constant `-1`, so it is integrable even if `Z` is
not. -/
theorem integrable_mul_neg_inv [IsFiniteMeasure P] (h1 : ∀ ω, 1 ≤ Z ω) :
    Integrable (Z * fun ω ↦ -(Z ω)⁻¹) P := by
  refine (integrable_const (-1 : ℝ)).congr (ae_of_all _ fun ω ↦ ?_)
  simp [(zero_lt_one.trans_le (h1 ω)).ne']

/-- Without integrability of one variable Hoeffding's identity fails: for `Z ≥ 1` with infinite
mean, the integrand for the pair `Z`, `-Z⁻¹` is not integrable, although `-Z⁻¹` and the product are
integrable. -/
theorem not_integrable_neg_inv (hZ : AEMeasurable Z P) (h1 : ∀ ω, 1 ≤ Z ω)
    (hZi : ¬ Integrable Z P) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ P.real {ω | Z ω ≤ p.1 ∧ -(Z ω)⁻¹ ≤ p.2} -
      P.real {ω | Z ω ≤ p.1} * P.real {ω | -(Z ω)⁻¹ ≤ p.2}) := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · exact absurd (by simp) hZi
  rwa [hZ.integrable_measureReal_le_and_le_sub_mul_iff_of_integral_ne_zero
    (integrable_mul_neg_inv h1) (integral_neg_inv_neg hZ h1).ne]

/-- Without integrability of one variable the independence criterion fails: for `Z ≥ 1` with
infinite mean, the pair `Z`, `-Z⁻¹` is positively quadrant dependent and has covariance `0` by
convention, but it is not independent. -/
theorem pqd_and_covariance_eq_zero_and_not_indepFun_neg_inv (hZ : AEMeasurable Z P)
    (h1 : ∀ ω, 1 ≤ Z ω) (hZi : ¬ Integrable Z P) :
    (∀ x y, P.real {ω | Z ω ≤ x} * P.real {ω | -(Z ω)⁻¹ ≤ y} ≤
      P.real {ω | Z ω ≤ x ∧ -(Z ω)⁻¹ ≤ y}) ∧
      cov[Z, fun ω ↦ -(Z ω)⁻¹; P] = 0 ∧ ¬ IndepFun Z (fun ω ↦ -(Z ω)⁻¹) P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · exact absurd (by simp) hZi
  have hZ0 (ω : Ω) : 0 < Z ω := zero_lt_one.trans_le (h1 ω)
  refine ⟨Monovary.measureReal_le_mul_measureReal_le_le fun ω η h ↦ ?_, ?_, fun h ↦ hZi ?_⟩
  · exact ((inv_lt_inv₀ (hZ0 η) (hZ0 ω)).1 (neg_lt_neg_iff.1 h)).le
  · -- The covariance integrand is a constant plus a nonzero multiple of `Z`.
    have hq := integral_neg_inv_neg hZ h1
    rw [covariance, integral_undef hZi]
    generalize ∫ ω, -(Z ω)⁻¹ ∂P = q at hq ⊢
    refine integral_undef fun h ↦ hZi ?_
    refine ((h.add (integrable_const 1)).div_const (-q)).congr (ae_of_all _ fun ω ↦ ?_)
    have := (hZ0 ω).ne'
    have := hq.ne
    simp only [Pi.add_apply]
    field_simp
    ring
  · have hself : IndepFun Z Z P := by
      have := h.comp measurable_id (ψ := fun y ↦ -y⁻¹) (by fun_prop)
      simpa [Function.comp_def, inv_neg] using this
    obtain ⟨c, hc⟩ := hself.exists_ae_eq_const
    exact (integrable_const c).congr hc.symm

/-- Under the uniform law on `(0, 1)` the variable `u ↦ max 1 u⁻¹` has infinite mean. -/
theorem not_integrable_max_one_inv :
    ¬ Integrable (fun u : ℝ ↦ max 1 u⁻¹) (volume.restrict (Ioo 0 1)) := by
  intro h
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Ioo 0 1) := by
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.rpow_neg_one, max_eq_right ((one_le_inv₀ hu.1).2 hu.2.le)]
  exact lt_irrefl _ ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h2)

/-! ### Positive quadrant dependence is needed -/

/-- The uniform law on `{-1, 0, 1}`. -/
noncomputable def threePoint : Measure ℝ :=
  (3⁻¹ : ENNReal) • (Measure.dirac (-1) + Measure.dirac 0 + Measure.dirac 1)

/-- Unfolding lemma for `TauCeti.Examples.HoeffdingCovariance.threePoint`. -/
theorem threePoint_def :
    threePoint = (3⁻¹ : ENNReal) • (Measure.dirac (-1) + Measure.dirac 0 + Measure.dirac 1) :=
  (rfl)

instance : IsProbabilityMeasure threePoint := by
  refine ⟨?_⟩
  rw [threePoint_def]
  simp only [smul_apply, add_apply, measure_univ, smul_eq_mul, one_add_one_eq_two,
    two_add_one_eq_three]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Every real function is integrable under the uniform law on `{-1, 0, 1}`. -/
theorem integrable_threePoint (f : ℝ → ℝ) : Integrable f threePoint := by
  rw [threePoint_def]
  exact (((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
    (integrable_dirac (by simp))).smul_measure (by simp)

/-- The mean of a function under the uniform law on `{-1, 0, 1}`. -/
theorem integral_threePoint (f : ℝ → ℝ) :
    ∫ x, f x ∂threePoint = (f (-1) + f 0 + f 1) / 3 := by
  have h (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  rw [threePoint_def, integral_smul_measure, integral_add_measure ((h _).add_measure (h _)) (h _),
    integral_add_measure (h _) (h _)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Without quadrant dependence the independence criterion fails: for `X` uniform on `{-1, 0, 1}`
the variables `X` and `X ^ 2` have covariance `0`, but quadrant dependence fails at `(-1, 0)` and
they are not independent. -/
theorem covariance_eq_zero_and_not_indepFun_threePoint :
    cov[id, fun x ↦ x ^ 2; threePoint] = 0 ∧
      threePoint.real {x | id x ≤ -1 ∧ x ^ 2 ≤ 0} <
        threePoint.real {x | id x ≤ -1} * threePoint.real {x | x ^ 2 ≤ 0} ∧
      ¬ IndepFun id (fun x ↦ x ^ 2) threePoint := by
  have hlt : threePoint.real {x | id x ≤ -1 ∧ x ^ 2 ≤ 0} <
      threePoint.real {x | id x ≤ -1} * threePoint.real {x | x ^ 2 ≤ 0} := by
    have hreal {s : Set ℝ} (hs : MeasurableSet s) : threePoint.real s =
        (s.indicator 1 (-1) + s.indicator 1 0 + s.indicator 1 1) / 3 := by
      rw [← integral_indicator_one hs, integral_threePoint]
    rw [hreal (by measurability), hreal (by measurability), hreal (by measurability)]
    norm_num [indicator_apply]
  refine ⟨?_, hlt, fun h ↦ hlt.ne ?_⟩
  · rw [covariance, integral_threePoint, integral_threePoint, integral_threePoint]
    norm_num
  · have := h.measure_inter_preimage_eq_mul (Iic (-1)) (Iic 0) measurableSet_Iic measurableSet_Iic
    simpa [Measure.real, preimage, ofPred_and] using congrArg ENNReal.toReal this

/-! ### Zero covariance is needed -/

/-- For the indicator of an event of probability `p`, paired with itself, the integrand of
Hoeffding's identity is `p (1 - p)` on `[0, 1) × [0, 1)` and `0` elsewhere. -/
theorem measureReal_indicator_le_and_le_sub_mul {A : Set Ω} (hA : NullMeasurableSet A P)
    (p : ℝ × ℝ) :
    P.real {ω | A.indicator (1 : Ω → ℝ) ω ≤ p.1 ∧ A.indicator (1 : Ω → ℝ) ω ≤ p.2} -
        P.real {ω | A.indicator (1 : Ω → ℝ) ω ≤ p.1} *
          P.real {ω | A.indicator (1 : Ω → ℝ) ω ≤ p.2} =
      (Ico 0 1 ×ˢ Ico 0 1).indicator (fun _ ↦ P.real A * (1 - P.real A)) p := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · simp [indicator_apply]
  have key (x : ℝ) : {ω | A.indicator (1 : Ω → ℝ) ω ≤ x} =
      if x < 0 then ∅ else if x < 1 then Aᶜ else univ := by
    ext ω
    by_cases hω : ω ∈ A <;> split_ifs <;> simp [hω] <;> linarith
  rw [ofPred_and, key, key]
  have hc := probReal_compl_eq_one_sub₀ hA
  by_cases h₁ : p.1 < 0 <;> by_cases h₂ : p.1 < 1 <;> by_cases h₃ : p.2 < 0 <;>
    by_cases h₄ : p.2 < 1 <;> simp [h₁, h₂, h₃, h₄, hc, not_le.2, not_lt.1]
  linarith

/-- Without zero covariance the independence criterion fails: the indicator of an event of
probability `p` strictly between `0` and `1`, paired with itself, is positively quadrant dependent
with covariance `p (1 - p)`, and it is not independent of itself. -/
theorem pqd_and_covariance_and_not_indepFun_indicator {A : Set Ω} (hA : NullMeasurableSet A P)
    (h0 : P.real A ≠ 0) (h1 : P.real A ≠ 1) :
    (∀ x y, P.real {ω | A.indicator (1 : Ω → ℝ) ω ≤ x} *
        P.real {ω | A.indicator (1 : Ω → ℝ) ω ≤ y} ≤
      P.real {ω | A.indicator (1 : Ω → ℝ) ω ≤ x ∧ A.indicator (1 : Ω → ℝ) ω ≤ y}) ∧
      cov[A.indicator (1 : Ω → ℝ), A.indicator (1 : Ω → ℝ); P] = P.real A * (1 - P.real A) ∧
      ¬ IndepFun (A.indicator (1 : Ω → ℝ)) (A.indicator (1 : Ω → ℝ)) P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · exact absurd (measureReal_zero_apply A) h0
  have hcov : cov[A.indicator (1 : Ω → ℝ), A.indicator (1 : Ω → ℝ); P] =
      P.real A * (1 - P.real A) := by
    rw [covariance_indicator_one hA hA, inter_self]
    ring
  have hL : MemLp (A.indicator (1 : Ω → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator hA
  refine ⟨(monovary_self _).measureReal_le_mul_measureReal_le_le, hcov, fun h ↦ ?_⟩
  exact mul_ne_zero h0 (sub_ne_zero.2 h1.symm) (hcov ▸ h.covariance_eq_zero hL hL)

end TauCeti.Examples.HoeffdingCovariance
