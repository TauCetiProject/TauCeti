/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Independence.Basic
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
* **One of the variables.** Let `Z ≥ 1` almost surely have infinite mean and take `X = Z`,
  `Y = -Z⁻¹`. Then `Y` and `X * Y = -1` are integrable but the integrand is not. The pair is
  positively quadrant dependent and not independent, and its covariance is `0` by convention. An
  example is `u ↦ u⁻¹` under the uniform law on `(0, 1)`.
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
theorem _root_.AEMeasurable.pqd_and_covariance_eq_zero_and_not_indepFun_self
    (hX : AEMeasurable X P) (hX2 : ¬ MemLp X 2 P) :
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
  rw [memLp_rpow_restrict_Ioo_iff one_pos ENNReal.ofNat_ne_top]
  norm_num

/-- Without integrability of the product Hoeffding's identity fails: for `X = Y` the integrable
variable `u ↦ u ^ (-1 / 2)` on `(0, 1)`, the integrand is not integrable. -/
theorem not_integrable_measureReal_le_and_le_sub_mul_rpow_neg_half :
    ¬ Integrable (fun p : ℝ × ℝ ↦
      (volume.restrict (Ioo 0 1)).real {u : ℝ | u ^ (-1 / 2 : ℝ) ≤ p.1 ∧ u ^ (-1 / 2 : ℝ) ≤ p.2} -
        (volume.restrict (Ioo 0 1)).real {u : ℝ | u ^ (-1 / 2 : ℝ) ≤ p.1} *
          (volume.restrict (Ioo 0 1)).real {u : ℝ | u ^ (-1 / 2 : ℝ) ≤ p.2}) := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [integrable_rpow_neg_half.aemeasurable.integrable_measureReal_le_and_le_sub_mul_self_iff]
  exact not_memLp_two_rpow_neg_half

/-! ### Both variables must be integrable -/

omit [IsZeroOrProbabilityMeasure P] in
/-- The product of `Z` and `-Z⁻¹` is bounded, so it is integrable even if `Z` is not. It is the
constant `-1` if `Z` has no zeros. -/
theorem _root_.AEMeasurable.integrable_mul_neg_inv [IsFiniteMeasure P] (hZ : AEMeasurable Z P) :
    Integrable (Z * fun ω ↦ -(Z ω)⁻¹) P := by
  refine .of_bound (hZ.mul hZ.inv.neg).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  by_cases h : Z ω = 0 <;> simp [h]

omit [IsZeroOrProbabilityMeasure P] in
/-- Without integrability of one variable Hoeffding's identity fails: if `Z` has no finite mean, the
integrand for the pair `Z`, `-Z⁻¹` is not integrable. The product of the pair is integrable
(`AEMeasurable.integrable_mul_neg_inv`), and so is `-Z⁻¹` if `Z ≥ 1` almost surely
(`MeasureTheory.memLp_top_inv_of_ae_le_norm`). -/
theorem _root_.AEMeasurable.not_integrable_measureReal_le_and_le_sub_mul_neg_inv
    [IsFiniteMeasure P] (hZ : AEMeasurable Z P) (hZi : ¬ Integrable Z P) :
    ¬ Integrable (fun p : ℝ × ℝ ↦ P.real {ω | Z ω ≤ p.1 ∧ -(Z ω)⁻¹ ≤ p.2} -
      P.real {ω | Z ω ≤ p.1} * P.real {ω | -(Z ω)⁻¹ ≤ p.2}) := by
  refine fun h ↦ hZi (hZ.integrable_of_integrable_measureReal_le_and_le_sub_mul hZ.inv.neg
    hZ.integrable_mul_neg_inv (fun h0 ↦ hZi ?_) h)
  exact (integrable_zero Ω ℝ P).congr (h0.mono fun ω hω ↦ by simpa [eq_comm] using hω)

/-- Without integrability of one variable the independence criterion fails: if `Z ≥ 1` almost surely
and `Z` has infinite mean, the pair `Z`, `-Z⁻¹` is positively quadrant dependent and has covariance
`0` by convention, but it is not independent. -/
theorem _root_.AEMeasurable.pqd_and_covariance_eq_zero_and_not_indepFun_neg_inv
    (hZ : AEMeasurable Z P) (h1 : ∀ᵐ ω ∂P, 1 ≤ Z ω) (hZi : ¬ Integrable Z P) :
    (∀ x y, P.real {ω | Z ω ≤ x} * P.real {ω | -(Z ω)⁻¹ ≤ y} ≤
      P.real {ω | Z ω ≤ x ∧ -(Z ω)⁻¹ ≤ y}) ∧
      cov[Z, fun ω ↦ -(Z ω)⁻¹; P] = 0 ∧ ¬ IndepFun Z (fun ω ↦ -(Z ω)⁻¹) P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | _
  · exact absurd (by simp) hZi
  have hZ0 : ∀ᵐ ω ∂P, 0 < Z ω := h1.mono fun ω hω ↦ zero_lt_one.trans_le hω
  refine ⟨fun x y ↦ ?_, ?_, fun h ↦ hZi ?_⟩
  · -- Replace `Z` by `max 1 Z`, which is at least `1` everywhere.
    have hcongr (q : ℝ → Prop) : P.real {ω | q (Z ω)} = P.real {ω | q (max 1 (Z ω))} :=
      measureReal_congr (h1.mono fun ω hω ↦ iff_of_eq (congrArg q (max_eq_right hω).symm))
    have hpos (ω : Ω) : 0 < max 1 (Z ω) := zero_lt_one.trans_le (le_max_left _ _)
    have hmono : Monovary (fun ω ↦ max 1 (Z ω)) fun ω ↦ -(max 1 (Z ω))⁻¹ := fun ω η h ↦
      ((inv_lt_inv₀ (hpos η) (hpos ω)).1 (neg_lt_neg_iff.1 h)).le
    rw [hcongr (· ≤ x), hcongr (-·⁻¹ ≤ y), hcongr fun z ↦ z ≤ x ∧ -z⁻¹ ≤ y]
    exact hmono.measureReal_le_mul_measureReal_le_le x y
  · -- The covariance integrand is a constant plus a nonzero multiple of `Z`.
    have hinv : Integrable (fun ω ↦ (Z ω)⁻¹) P :=
      (memLp_top_inv_of_ae_le_norm hZ.aestronglyMeasurable one_pos
        (h1.mono fun ω hω ↦ hω.trans (le_abs_self _))).integrable le_top
    have hq : 0 < ∫ ω, (Z ω)⁻¹ ∂P := by
      simpa using setIntegral_pos_of_ae_pos (s := univ) (by simp) hinv.integrableOn
        (by simpa using hZ0)
    rw [covariance, integral_undef hZi, integral_neg]
    generalize ∫ ω, (Z ω)⁻¹ ∂P = q at hq ⊢
    refine integral_undef fun h ↦ hZi ?_
    refine ((h.add (integrable_const 1)).div_const q).congr (hZ0.mono fun ω hω ↦ ?_)
    have := hω.ne'
    have := hq.ne'
    simp only [Pi.add_apply]
    field_simp
    ring
  · have hself : IndepFun Z Z P := by
      have := h.comp measurable_id (ψ := fun y ↦ -y⁻¹) (by fun_prop)
      simpa [Function.comp_def, inv_neg] using this
    obtain ⟨c, hc⟩ := hself.exists_ae_eq_const
    exact (integrable_const c).congr hc.symm

/-- Under the uniform law on `(0, 1)` the variable `u ↦ u⁻¹`, which is almost surely at least `1`,
has infinite mean. -/
theorem not_integrable_inv_restrict_Ioo :
    ¬ Integrable (fun u : ℝ ↦ u⁻¹) (volume.restrict (Ioo 0 1)) := by
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -1) one_pos).not.2 (lt_irrefl _)
  simpa only [IntegrableOn, Real.rpow_neg_one] using h

/-! ### Positive quadrant dependence is needed -/

/-- The uniform law on `{-1, 0, 1}`. -/
noncomputable def threePoint : Measure ℝ :=
  (Probability.empiricalFiniteMeasure ![-1, 0, 1] : FiniteMeasure ℝ)

/-- Unfolding lemma for `TauCeti.Examples.HoeffdingCovariance.threePoint`. -/
theorem threePoint_def :
    threePoint = (Probability.empiricalFiniteMeasure ![-1, 0, 1] : FiniteMeasure ℝ) :=
  (rfl)

instance : IsProbabilityMeasure threePoint := by
  rw [threePoint_def]
  infer_instance

/-- Every real function is integrable under the uniform law on `{-1, 0, 1}`. -/
@[simp]
theorem integrable_threePoint (f : ℝ → ℝ) : Integrable f threePoint := by
  rw [threePoint_def]
  exact Probability.integrable_empiricalFiniteMeasure f

/-- The mean of a function under the uniform law on `{-1, 0, 1}`. -/
theorem integral_threePoint (f : ℝ → ℝ) :
    ∫ x, f x ∂threePoint = (f (-1) + f 0 + f 1) / 3 := by
  rw [threePoint_def, Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
  simp [Fin.sum_univ_three, div_eq_inv_mul]

/-- The probability of an event under the uniform law on `{-1, 0, 1}` is a third of the number of
these points that it contains. The event need not be measurable. -/
theorem threePoint_real_apply (s : Set ℝ) :
    threePoint.real s =
      (s.indicator (1 : ℝ → ℝ) (-1) + s.indicator 1 0 + s.indicator 1 1) / 3 := by
  have hs : NullMeasurableSet s threePoint :=
    (aemeasurable_indicator_const_iff (1 : ℝ)).1 (integrable_threePoint _).aemeasurable
  rw [← integral_threePoint, integral_indicator₀ hs]
  simp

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
    rw [threePoint_real_apply, threePoint_real_apply, threePoint_real_apply]
    norm_num [indicator_apply]
  refine ⟨?_, hlt, fun h ↦ hlt.ne ?_⟩
  · rw [covariance, integral_threePoint, integral_threePoint, integral_threePoint]
    norm_num
  · have := h.measure_inter_preimage_eq_mul (Iic (-1)) (Iic 0) measurableSet_Iic measurableSet_Iic
    simpa [Measure.real, preimage, ofPred_and] using congrArg ENNReal.toReal this

/-! ### Zero covariance is needed -/

/-- For the indicator of an event of probability `p`, paired with itself, the integrand of
Hoeffding's identity is `p (1 - p)` on `[0, 1) × [0, 1)` and `0` elsewhere. -/
theorem _root_.MeasureTheory.NullMeasurableSet.measureReal_indicator_le_and_le_sub_mul
    {A : Set Ω} (hA : NullMeasurableSet A P)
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
theorem _root_.MeasureTheory.NullMeasurableSet.pqd_and_covariance_and_not_indepFun_indicator
    {A : Set Ω} (hA : NullMeasurableSet A P)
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
