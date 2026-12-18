/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype
public import TauCeti.MeasureTheory.Function.Lp.PiLp
public import TauCeti.Probability.Independence.Sign
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
import TauCeti.Probability.Distributions.Rademacher.Moment
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Type and cotype estimates for independent symmetric summands

Deterministic Rademacher estimates at a prescribed moment extend, with the same
constant, to independent symmetric random vectors. The summands need not have
the same distribution. The sequence norm of their individual seminorms is an
`eLpNorm` for counting measure, so the results also cover infinite moments.

The two transfer theorems use the deterministic test at the matching exponent.
For the second-moment predicates `TauCeti.HasType` and `TauCeti.HasCotype`, moment
monotonicity gives the type estimate for `1 ≤ p ≤ 2` and the cotype estimate for
`2 ≤ q ≤ ∞`. No completeness or real scalar structure is needed. In particular,
real signs suffice also for complex-valued summands.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 66–68.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {Z : ι → Ω → E}

/-- Randomizing independent symmetric summands by fresh signs preserves the
extended seminorm of their sum, including at the essential supremum. -/
theorem rademacherELpNorm_eq_eLpNorm_sum (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, (μ.map (Z i)).IsNegInvariant) (p : ℝ≥0∞) :
    TauCeti.rademacherELpNorm Z p μ = eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  classical
  by_cases hp : p = 0
  · have hsum := Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ ↦ hZ i)
    simp [hp, eLpNorm_exponent_zero hsum]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · obtain ⟨j⟩ := hι
    rw [TauCeti.rademacherELpNorm_def]
    simp_rw [hi.eLpNorm_sum_units_smul_eq_of_isNegInvariant_of_ne hZ j
      _ (fun i _ ↦ hs i) p]
    simp [eLpNorm_const, hp]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- A deterministic type test at the matching moment transfers to independent
symmetric summands with the same constant. This includes infinite seminorms and
the exponent `∞`. -/
theorem eLpNorm_sum_le_of_rademacher_bound (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, (μ.map (Z i)).IsNegInvariant)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0∞}
    (hC : ∀ x : ι → E,
      eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ) ≤
        C * ‖WithLp.toLp p x‖ₑ) :
    eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ ≤
      C * eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count := by
  classical
  have := hi.isProbabilityMeasure
  have hpi : AEStronglyMeasurable (fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)) μ :=
    (PiLp.continuous_toLp p _).comp_aestronglyMeasurable (.of_eval hZ)
  rw [← hi.rademacherELpNorm_eq_eLpNorm_sum hZ hs p,
    TauCeti.rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hZ]
  have hm := TauCeti.aestronglyMeasurable_sum_units_smul_prod Z μ hZ
  have hinner := hm.eLpNorm_prod_left (p := p)
  have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hinner
    (.of_forall fun ω ↦ by simpa only [eNorm_eq_self] using hC (fun i ↦ Z i ω))
  simpa only [eLpNorm_count_eLpNorm_eval_piLp
    (fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)), eLpNorm_eNorm _ hpi] using hle

/-- A deterministic cotype test at the matching moment transfers to independent
symmetric summands with the same constant, also at the essential supremum. -/
theorem eLpNorm_count_eLpNorm_le_of_rademacher_bound (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, (μ.map (Z i)).IsNegInvariant)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0∞}
    (hC : ∀ x : ι → E,
      ‖WithLp.toLp p x‖ₑ ≤
        C * eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) p (uniformOn Set.univ)) :
    eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count ≤
      C * eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ := by
  classical
  have := hi.isProbabilityMeasure
  have hpi : AEStronglyMeasurable (fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)) μ :=
    (PiLp.continuous_toLp p _).comp_aestronglyMeasurable (.of_eval hZ)
  rw [eLpNorm_count_eLpNorm_eval_piLp
    (fun ω ↦ WithLp.toLp p (fun i ↦ Z i ω)),
    ← hi.rademacherELpNorm_eq_eLpNorm_sum hZ hs p,
    TauCeti.rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hZ]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hpi
    (.of_forall fun ω ↦ by simpa only [eNorm_eq_self] using hC (fun i ↦ Z i ω))

end ProbabilityTheory.iIndepFun

namespace TauCeti

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {Z : ι → Ω → E} {C : ℝ≥0}
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Rademacher type `p`, for `1 ≤ p ≤ 2`, controls the `p`-moment of a sum of
independent symmetric vectors by the `ℓᵖ` norm of their individual `p`-moments,
without a change of constant. -/
theorem HasType.eLpNorm_sum_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : HasType E p C) (hp : p ≤ 2) (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, (μ.map (Z i)).IsNegInvariant) :
    eLpNorm (fun ω ↦ ∑ i, Z i ω) p μ ≤
      C * eLpNorm (fun i ↦ eLpNorm (Z i) p μ) p Measure.count := by
  classical
  apply hi.eLpNorm_sum_le_of_rademacher_bound hZ hs
  intro x
  calc
    _ ≤ eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 2 (uniformOn Set.univ) :=
      eLpNorm_le_eLpNorm_of_exponent_le hp
    _ = ENNReal.ofReal (rademacherSecondMoment x) := by
      simpa only [ENNReal.ofReal_ofNat, rademacherMoment_two] using
        eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment two_pos x
    _ ≤ _ := by
      simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ofReal_norm] using ENNReal.ofReal_le_ofReal (h.rademacherSecondMoment_le x)

/-- Rademacher cotype `q`, for `2 ≤ q ≤ ∞`, controls the `ℓ^q` norm of the
individual `q`-moments of independent symmetric vectors by the `q`-moment of their
sum, without a change of constant. No moment finiteness is assumed. -/
theorem HasCotype.eLpNorm_count_eLpNorm_le {q : ℝ≥0∞}
    (h : HasCotype E q C) (hq : 2 ≤ q) (hi : iIndepFun Z μ)
    (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, (μ.map (Z i)).IsNegInvariant) :
    eLpNorm (fun i ↦ eLpNorm (Z i) q μ) q Measure.count ≤
      C * eLpNorm (fun ω ↦ ∑ i, Z i ω) q μ := by
  classical
  have : Fact (1 ≤ q) := ⟨one_le_two.trans hq⟩
  apply hi.eLpNorm_count_eLpNorm_le_of_rademacher_bound hZ hs
  intro x
  calc
    _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (rademacherSecondMoment x) := by
      simpa only [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ofReal_norm] using ENNReal.ofReal_le_ofReal (h.norm_toLp_le x)
    _ = (C : ℝ≥0∞) *
        eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 2 (uniformOn Set.univ) := by
      congr 1
      simpa only [ENNReal.ofReal_ofNat, rademacherMoment_two] using
        (eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment two_pos x).symm
    _ ≤ _ := mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le hq) _

end TauCeti
