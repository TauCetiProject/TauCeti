/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Finance.RiskMeasure.MinimalPenalty
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Moments.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Statistics.ExponentialFamily.Basic

/-!
# The entropic risk measure

For a probability measure `P` on a set `Ω` of scenarios and a parameter `β > 0`, the
*entropic risk measure* of a position `X : Ω → ℝ` is

`entropicRisk P β X = β⁻¹ log E_P[exp (-β X)]`,

the capital requirement of an agent with exponential utility `x ↦ -exp (-β x)` and risk aversion
`β`, that is, `β⁻¹` times the cumulant generating function `ProbabilityTheory.cgf X P` at `-β`.
On a finite set of scenarios with the discrete σ-algebra it is a convex risk measure, and its
minimal penalty is the relative entropy divided by `β`:
`β · minimalPenalty (entropicRisk P β) Q = klDiv Q P` for every probability measure `Q`.
Together with the dual representation of convex risk measures
(`TauCeti.Finance.isGreatest_sub_minimalPenalty`), this writes the entropic risk measure as
`max_Q (E_Q[-X] - klDiv Q P / β)`.

Convexity is that of the log partition function (`TauCeti.convexOn_logPartition`): on a finite
set, `entropicRisk P β X` is `β⁻¹` times the log partition function of `P`, with the coordinate
vectors as statistic, at the natural parameter `-β X`. The penalty identity comes from the
Donsker–Varadhan variational formula for the relative entropy. With `f = -β X`, the quantity
`β (E_Q[-X] - entropicRisk P β X)` is the Donsker–Varadhan objective `∫ f dQ - log ∫ exp f dP`,
whose supremum over all positions is `klDiv Q P`.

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
`β⁻¹ log E_P[exp (-β X)]`, that is, `β⁻¹` times the cumulant generating function of `X` at `-β`.
On a finite set with the discrete σ-algebra it is a convex risk measure for every nonzero finite
measure `P` and `β > 0`. -/
noncomputable def entropicRisk (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) : ℝ :=
  β⁻¹ * ProbabilityTheory.cgf X P (-β)

/-- The defining formula of the entropic risk measure. -/
theorem entropicRisk_def (P : Measure Ω) (β : ℝ) (X : Ω → ℝ) :
    entropicRisk P β X = β⁻¹ * log (∫ ω, exp (-(β * X ω)) ∂P) := by
  simp only [entropicRisk, ProbabilityTheory.cgf, ProbabilityTheory.mgf, neg_mul]

/-- The entropic risk measure of a constant position `m` under a probability measure is `-m`. -/
@[simp]
theorem entropicRisk_const [IsProbabilityMeasure P] (hβ : β ≠ 0) (m : ℝ) :
    entropicRisk P β (Function.const Ω m) = -m := by
  rw [entropicRisk, ← Function.const_def, ProbabilityTheory.cgf_const]
  field_simp

/-- **Cash invariance** of the entropic risk measure: for a nonzero measure `P`, `β ≠ 0` and a
position with `exp (-β X)` integrable, `entropicRisk P β (X + m) = entropicRisk P β X - m`. -/
theorem entropicRisk_add_const [NeZero P] (hβ : β ≠ 0)
    (hX : Integrable (fun ω ↦ exp (-(β * X ω))) P) (m : ℝ) :
    entropicRisk P β (X + Function.const Ω m) = entropicRisk P β X - m := by
  have hpos : 0 < ProbabilityTheory.mgf X P (-β) :=
    ProbabilityTheory.mgf_pos_iff.2 (by simpa only [neg_mul] using hX)
  rw [entropicRisk, entropicRisk, ProbabilityTheory.cgf, ProbabilityTheory.cgf,
    show X + Function.const Ω m = fun ω ↦ X ω + m from rfl, ProbabilityTheory.mgf_add_const,
    log_mul hpos.ne' (exp_pos _).ne', log_exp]
  field_simp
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
  -- `entropicRisk P β` is `β⁻¹` times the log partition function of `P` with the coordinate
  -- vectors as statistic, evaluated at `-β X`
  classical
  have := Fintype.ofFinite Ω
  let T : Ω → EuclideanSpace ℝ Ω := fun ω ↦ EuclideanSpace.single ω 1
  have hspace : TauCeti.naturalParameterSpace P T = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ TauCeti.mem_naturalParameterSpace.2 .of_finite
  have h := ((TauCeti.convexOn_logPartition P T).comp_linearMap
    ((WithLp.linearEquiv 2 ℝ (Ω → ℝ)).symm.toLinearMap ∘ₗ ((-β) • LinearMap.id))).smul
    (inv_nonneg.2 hβ.le)
  rw [hspace, Set.preimage_univ] at h
  refine h.congr fun X _ ↦ ?_
  simp [entropicRisk_def, TauCeti.logPartition_def, T, EuclideanSpace.inner_single_right]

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
