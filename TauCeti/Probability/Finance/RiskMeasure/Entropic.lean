/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.RiskMeasure.MinimalPenalty
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The entropic risk measure

For a probability measure `P` on a set `Ω` of scenarios and a parameter `β > 0`, the
*entropic risk measure* of a position `X : Ω → ℝ` is

`entropicRisk P β X = β⁻¹ log E_P[exp (-β X)]`,

the capital requirement of an agent with exponential utility `x ↦ -exp (-β x)` and risk aversion
`β`. On a finite set of scenarios with the discrete σ-algebra it is a convex risk measure, and its
minimal penalty is the relative entropy divided by `β`:
`β · minimalPenalty (entropicRisk P β) Q = klDiv Q P` for every probability measure `Q`.
Together with the dual representation of convex risk measures
(`TauCeti.Finance.isGreatest_sub_minimalPenalty`), this writes the entropic risk measure as
`max_Q (E_Q[-X] - klDiv Q P / β)`.

Both facts come from the Donsker–Varadhan variational formula for the relative entropy. With
`f = -β X`, the quantity `β (E_Q[-X] - entropicRisk P β X)` is the Donsker–Varadhan objective
`∫ f dQ - log ∫ exp f dP`, whose supremum over all positions is `klDiv Q P`. Its value at the
Gibbs measure `P.tilted (-β X)` is exactly `klDiv (P.tilted (-β X)) P`, so `entropicRisk P β` is a
pointwise maximum of the affine functions `X ↦ E_Q[-X] - klDiv Q P / β` and hence convex.

## Main definitions

* `TauCeti.Finance.entropicRisk P β X`: the entropic risk measure `β⁻¹ log E_P[exp (-β X)]`.

## Main results

* `TauCeti.Finance.entropicRisk_add_const`: cash invariance, for a nonzero measure `P` and a
  position with integrable `exp (-β X)`.
* `TauCeti.Finance.isMonetaryRiskMeasure_entropicRisk`: on a finite set with the discrete
  σ-algebra and for a nonzero finite measure `P`, the entropic risk measure with `β ≠ 0` is a
  monetary risk measure.
* `TauCeti.Finance.isConvexRiskMeasure_entropicRisk`: for `β > 0` it is moreover convex.
* `TauCeti.Finance.mul_minimalPenalty_entropicRisk`: for a probability measure `P` and `β > 0`,
  `β · minimalPenalty (entropicRisk P β) Q = klDiv Q P`, in `EReal`, for every probability
  measure `Q`.
* `TauCeti.Finance.isConvex_entropicRisk_and_minimalPenalty_eq`: the last two results together.

## References

* H. Föllmer, A. Schied, *Convex and coherent risk measures*, in Encyclopedia of Quantitative
  Finance, Wiley, 2010, equation (5.1) and the identification of its minimal penalty with
  `H(Q|P)/θ`.
* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time. IV*, Comm. Pure Appl. Math. 36 (1983), 183–212.
-/

public section

open MeasureTheory Real InformationTheory
open scoped ENNReal

namespace TauCeti.Finance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℝ} {X : Ω → ℝ}

/-- The **entropic risk measure** with parameter `β` of a position `X` under a measure `P`:
`β⁻¹ log E_P[exp (-β X)]`. On a finite set with the discrete σ-algebra it is a convex risk
measure for every nonzero finite measure `P` and `β > 0`. -/
noncomputable def entropicRisk (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) : ℝ :=
  β⁻¹ * log (∫ ω, exp (-(β * X ω)) ∂P)

/-- The defining formula of the entropic risk measure. -/
theorem entropicRisk_def (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) :
    entropicRisk P β X = β⁻¹ * log (∫ ω, exp (-(β * X ω)) ∂P) :=
  (rfl)

/-- The entropic risk measure of a constant position `m` under a probability measure is `-m`. -/
@[simp]
theorem entropicRisk_const [IsProbabilityMeasure P] (hβ : β ≠ 0) (m : ℝ) :
    entropicRisk P β (Function.const Ω m) = -m := by
  simp [entropicRisk_def, hβ]

/-- **Cash invariance** of the entropic risk measure: for a nonzero measure `P`, `β ≠ 0` and a
position with `exp (-β X)` integrable, `entropicRisk P β (X + m) = entropicRisk P β X - m`. -/
theorem entropicRisk_add_const [NeZero P] (hβ : β ≠ 0)
    (hX : Integrable (fun ω ↦ exp (-(β * X ω))) P) (m : ℝ) :
    entropicRisk P β (X + Function.const Ω m) = entropicRisk P β X - m := by
  have h : ∫ ω, exp (-(β * (X + Function.const Ω m) ω)) ∂P =
      exp (-(β * m)) * ∫ ω, exp (-(β * X ω)) ∂P := by
    rw [← integral_const_mul]
    congr 1 with ω
    rw [← exp_add, Pi.add_apply, Function.const_apply]
    ring_nf
  rw [entropicRisk_def, entropicRisk_def, h, log_mul (exp_pos _).ne' (integral_exp_pos hX).ne',
    log_exp]
  field_simp
  ring

/-- Scaling the reference measure by `c` shifts the entropic risk measure by `β⁻¹ log c`, provided
`exp (-β X)` has a nonzero integral. -/
theorem entropicRisk_smul_measure {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (hX : ∫ ω, exp (-(β * X ω)) ∂P ≠ 0) :
    entropicRisk (c • P) β X = entropicRisk P β X + β⁻¹ * log c.toReal := by
  rw [entropicRisk_def, entropicRisk_def, integral_smul_measure, smul_eq_mul,
    log_mul (ENNReal.toReal_ne_zero.2 ⟨hc₀, hc⟩) hX]
  ring

/-- `β` times the gap `E_Q[-X] - entropicRisk P β X` is the Donsker–Varadhan objective of
`f = -β X`. -/
private theorem mul_integral_neg_sub_entropicRisk (hβ : β ≠ 0) (Q : Measure Ω) (X : Ω → ℝ) :
    β * (∫ ω, -X ω ∂Q - entropicRisk P β X) =
      ∫ ω, -(β * X ω) ∂Q - log (∫ ω, exp (-(β * X ω)) ∂P) := by
  rw [entropicRisk_def, integral_neg, integral_neg, integral_const_mul]
  field_simp

section Finite

variable [Finite Ω] [DiscreteMeasurableSpace Ω]

/-- On a finite set with the discrete σ-algebra and for a nonzero finite measure `P`, the
entropic risk measure with `β ≠ 0` is a **monetary risk measure**. -/
theorem isMonetaryRiskMeasure_entropicRisk [IsFiniteMeasure P] [NeZero P] (hβ : β ≠ 0) :
    IsMonetaryRiskMeasure (entropicRisk P β) := by
  refine isMonetaryRiskMeasure_iff.2 ⟨fun X Y hXY => ?_, fun X m =>
    entropicRisk_add_const hβ .of_finite m⟩
  have hpos (Z : Ω → ℝ) : 0 < ∫ ω, exp (-(β * Z ω)) ∂P := integral_exp_pos .of_finite
  rw [entropicRisk_def, entropicRisk_def]
  rcases hβ.lt_or_gt with hβ | hβ
  · -- for `β < 0` the integral increases with the position, and `β⁻¹ < 0`
    refine mul_le_mul_of_nonpos_left (log_le_log (hpos X) ?_) (inv_nonpos.2 hβ.le)
    exact integral_mono .of_finite .of_finite fun ω => exp_le_exp.2 (by nlinarith [hXY ω])
  · -- for `β > 0` the integral decreases with the position, and `β⁻¹ > 0`
    refine mul_le_mul_of_nonneg_left (log_le_log (hpos Y) ?_) (inv_nonneg.2 hβ.le)
    exact integral_mono .of_finite .of_finite fun ω => exp_le_exp.2 (by nlinarith [hXY ω])

section Probability

variable [IsProbabilityMeasure P]

/-- **Gibbs lower bound.** For a probability measure `Q` of finite relative entropy to `P` and
`β > 0`, `E_Q[-X] - klDiv Q P / β ≤ entropicRisk P β X`. -/
private theorem integral_neg_sub_klDiv_le_entropicRisk (hβ : 0 < β) {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hQ : klDiv Q P ≠ ∞) (X : Ω → ℝ) :
    ∫ ω, -X ω ∂Q - (klDiv Q P).toReal / β ≤ entropicRisk P β X := by
  have h := (ENNReal.ofReal_le_iff_le_toReal hQ).1
    (ofReal_integral_sub_log_integral_exp_le_klDiv (μ := Q) (ν := P)
      (f := fun ω => -(β * X ω)) .of_finite .of_finite)
  rw [← mul_integral_neg_sub_entropicRisk hβ.ne'] at h
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', div_eq_inv_mul, le_inv_mul_iff₀ hβ]
  exact h

/-- **Gibbs equality.** At the Gibbs measure `G = P.tilted (-β X)`, which has finite relative
entropy to `P`, the lower bound is attained: `E_G[-X] - klDiv G P / β = entropicRisk P β X`. -/
private theorem integral_neg_sub_klDiv_tilted_eq_entropicRisk (hβ : β ≠ 0) (X : Ω → ℝ) :
    klDiv (P.tilted fun ω => -(β * X ω)) P ≠ ∞ ∧
      ∫ ω, -X ω ∂(P.tilted fun ω => -(β * X ω)) -
          (klDiv (P.tilted fun ω => -(β * X ω)) P).toReal / β = entropicRisk P β X := by
  set f : Ω → ℝ := fun ω => -(β * X ω)
  have hexp : Integrable (fun ω => exp (f ω)) P := .of_finite
  have := isProbabilityMeasure_tilted hexp
  have hfin : klDiv (P.tilted f) P ≠ ∞ := klDiv_tilted_left_ne_top .of_finite
  refine ⟨hfin, ?_⟩
  -- the relative entropy of the Gibbs measure to itself vanishes
  have h := toReal_klDiv_tilted_right (μ := P.tilted f) (ν := P) .of_finite hexp hfin
  rw [klDiv_self, ENNReal.toReal_zero] at h
  have h' := mul_integral_neg_sub_entropicRisk (P := P) hβ (P.tilted f) X
  field_simp
  linarith

/-- For a probability measure `P` and `β > 0` on a finite set with the discrete σ-algebra,
`β · minimalPenalty (entropicRisk P β) Q` is at most the relative entropy `klDiv Q P`. -/
private theorem mul_minimalPenalty_entropicRisk_le (hβ : 0 < β) (Q : ProbabilityMeasure Ω) :
    (β : EReal) * minimalPenalty (entropicRisk P β) Q ≤ (klDiv (Q : Measure Ω) P : EReal) := by
  by_cases hQ : klDiv (Q : Measure Ω) P = ∞
  · simp [hQ]
  have hle : minimalPenalty (entropicRisk P β) Q ≤
      ((klDiv (Q : Measure Ω) P).toReal / β : ℝ) := by
    rw [(isMonetaryRiskMeasure_entropicRisk hβ.ne').minimalPenalty_eq_iSup]
    refine iSup_le fun X => EReal.coe_le_coe_iff.2 ?_
    linarith [integral_neg_sub_klDiv_le_entropicRisk hβ hQ X]
  calc (β : EReal) * minimalPenalty (entropicRisk P β) Q
      ≤ (β : EReal) * (((klDiv (Q : Measure Ω) P).toReal / β : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 hβ.le)
    _ = (klDiv (Q : Measure Ω) P : EReal) := by
        rw [← EReal.coe_mul, mul_div_cancel₀ _ hβ.ne', ← EReal.coe_ennreal_toReal hQ]

/-- For a probability measure `P` and `β > 0` on a finite set with the discrete σ-algebra, the
relative entropy `klDiv Q P` is at most `β · minimalPenalty (entropicRisk P β) Q`: this is the
Donsker–Varadhan formula, since every function on `Ω` is `-β X` for some position `X`. -/
private theorem klDiv_le_mul_minimalPenalty_entropicRisk (hβ : 0 < β)
    (Q : ProbabilityMeasure Ω) :
    (klDiv (Q : Measure Ω) P : EReal) ≤ (β : EReal) * minimalPenalty (entropicRisk P β) Q := by
  have hm := isMonetaryRiskMeasure_entropicRisk (P := P) hβ.ne'
  set M := (β : EReal) * minimalPenalty (entropicRisk P β) Q
  -- each Donsker–Varadhan objective is at most `M`
  have hobj (f : Ω → ℝ) : ((∫ ω, f ω ∂(Q : Measure Ω) - log (∫ ω, exp (f ω) ∂P) : ℝ) : EReal) ≤
      M := by
    have h := mul_le_mul_of_nonneg_left
      (hm.integral_neg_sub_le_minimalPenalty Q fun ω => -(f ω / β)) (EReal.coe_nonneg.2 hβ.le)
    rw [← EReal.coe_mul, mul_integral_neg_sub_entropicRisk hβ.ne'] at h
    simp only [mul_neg, neg_neg, mul_div_cancel₀ _ hβ.ne'] at h
    exact h
  have hM : 0 ≤ M := by simpa using hobj 0
  rw [← EReal.coe_toENNReal hM, EReal.coe_ennreal_le_coe_ennreal_iff,
    klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup₂_le fun f _ => iSup_le fun _ => ?_
  rw [← EReal.real_coe_toENNReal]
  exact EReal.toENNReal_le_toENNReal (hobj f)

/-- **The minimal penalty of the entropic risk measure** is the relative entropy divided by `β`:
for a probability measure `P` and `β > 0` on a finite set with the discrete σ-algebra,
`β · minimalPenalty (entropicRisk P β) Q = klDiv Q P`, in `EReal`, for every probability measure
`Q`. Both sides are `⊤` unless `Q ≪ P`. -/
theorem mul_minimalPenalty_entropicRisk (hβ : 0 < β) (Q : ProbabilityMeasure Ω) :
    (β : EReal) * minimalPenalty (entropicRisk P β) Q = (klDiv (Q : Measure Ω) P : EReal) :=
  le_antisymm (mul_minimalPenalty_entropicRisk_le hβ Q)
    (klDiv_le_mul_minimalPenalty_entropicRisk hβ Q)

end Probability

/-- For a nonzero finite measure `P` on a finite set with the discrete σ-algebra and `β > 0`, the
entropic risk measure is a **convex risk measure**. -/
theorem isConvexRiskMeasure_entropicRisk [IsFiniteMeasure P] [NeZero P] (hβ : 0 < β) :
    IsConvexRiskMeasure (entropicRisk P β) := by
  refine isConvexRiskMeasure_iff.2 ⟨isMonetaryRiskMeasure_entropicRisk hβ.ne', ?_⟩
  -- reduce to the normalised probability measure `P'`
  set P' : Measure Ω := (P Set.univ)⁻¹ • P
  have hP : P = P Set.univ • P' := by
    rw [smul_smul, ENNReal.mul_inv_cancel (NeZero.ne' (P Set.univ)).symm (measure_ne_top P _),
      one_smul]
  have hshift : entropicRisk P β = fun X =>
      entropicRisk P' β X + β⁻¹ * log (P Set.univ).toReal := by
    ext X
    conv_lhs => rw [hP]
    exact entropicRisk_smul_measure (NeZero.ne' (P Set.univ)).symm (measure_ne_top P _)
      (integral_exp_pos .of_finite).ne'
  rw [hshift]
  refine ConvexOn.add_const ⟨convex_univ, fun X _ Y _ a b ha hb hab => ?_⟩ _
  -- the Gibbs measure of `a • X + b • Y` attains the value; the lower bounds give the rest
  obtain ⟨hfin, heq⟩ :=
    integral_neg_sub_klDiv_tilted_eq_entropicRisk (P := P') hβ.ne' (a • X + b • Y)
  set G := P'.tilted fun ω => -(β * (a • X + b • Y) ω)
  have : IsProbabilityMeasure G := isProbabilityMeasure_tilted .of_finite
  have hX := integral_neg_sub_klDiv_le_entropicRisk (P := P') hβ hfin X
  have hY := integral_neg_sub_klDiv_le_entropicRisk (P := P') hβ hfin Y
  have hlin : ∫ ω, -(a • X + b • Y) ω ∂G = a * ∫ ω, -X ω ∂G + b * ∫ ω, -Y ω ∂G := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_add, ← mul_neg]
    rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul]
  rw [← heq, hlin, smul_eq_mul, smul_eq_mul]
  have hk : (klDiv G P').toReal / β = a * ((klDiv G P').toReal / β) +
      b * ((klDiv G P').toReal / β) := by
    rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hX ha, mul_le_mul_of_nonneg_left hY hb]

/-- **The entropic risk measure.** For a probability measure `P` on a finite set with the discrete
σ-algebra and `β > 0`, the entropic risk measure `β⁻¹ log E_P[exp (-β X)]` is a convex risk
measure, and `β` times its minimal penalty at every probability measure `Q` is the relative
entropy `klDiv Q P`, in `EReal`. -/
theorem isConvex_entropicRisk_and_minimalPenalty_eq [IsProbabilityMeasure P] (hβ : 0 < β) :
    IsConvexRiskMeasure (entropicRisk P β) ∧ ∀ Q : ProbabilityMeasure Ω,
      (β : EReal) * minimalPenalty (entropicRisk P β) Q = (klDiv (Q : Measure Ω) P : EReal) :=
  ⟨isConvexRiskMeasure_entropicRisk hβ, mul_minimalPenalty_entropicRisk hβ⟩

end Finite

end TauCeti.Finance
