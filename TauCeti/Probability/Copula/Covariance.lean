/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Copula.Basic
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.Covariance.Concordance

/-!
# The Hoeffding-Fréchet covariance bounds

Let `μ` and `ν` be laws on `ℝ` with finite second moments. Among all pairs `(X, Y)` with `X` of law
`μ` and `Y` of law `ν`, the covariance is largest for the comonotone pair and smallest for the
countermonotone pair, and each extreme value is attained by one joint law only. With `U` uniform on
`(0, 1)`, the two extreme values are the covariances of `μ.quantile U` with `ν.quantile U` and with
`ν.quantile (1 - U)`.

The bounds follow from the Fréchet-Hoeffding bounds on the joint distribution function, since
covariance is monotone in the concordance order; the uniqueness is the equality case of that
comparison. Atoms are allowed in both laws.

## Main statements

* `ProbabilityTheory.HasLaw.covariance_le_covariance_comonotoneLaw` and
  `ProbabilityTheory.HasLaw.covariance_countermonotoneLaw_le_covariance`: the upper and the lower
  bound;
* `ProbabilityTheory.HasLaw.covariance_eq_covariance_comonotoneLaw_iff` and
  `ProbabilityTheory.HasLaw.covariance_countermonotoneLaw_eq_covariance_iff`: the bounds are
  attained only by the comonotone and the countermonotone law;
* `TauCeti.covariance_comonotoneLaw` and
  `MeasureTheory.Measure.covariance_countermonotoneLaw`: the extreme values as covariances of
  quantile functions.

## References

* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls*, preprint, ETH Zürich, November 1998
  (people.math.ethz.ch/~embrecht/ftp/pitfalls.pdf), Thm 4, p. 24, part 2.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

/-! ### The extreme values -/

/-- The covariance of two coordinates under the comonotone law of a family `μ` is the covariance of
the two quantile functions at one uniform level. -/
theorem covariance_comonotoneLaw {ι : Type*} (μ : ι → Measure ℝ) (i j : ι) :
    cov[fun y ↦ y i, fun y ↦ y j; comonotoneLaw μ] =
      cov[(μ i).quantile, (μ j).quantile; volume.restrict (Ioo 0 1)] := by
  rw [comonotoneLaw_def, covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable (Measurable.aemeasurable (by fun_prop))]

/-- The covariance of the two coordinates under the countermonotone law of `μ` and `ν` is the
covariance of the quantile function of `μ` at a uniform level `t` and that of `ν` at `1 - t`. -/
theorem _root_.MeasureTheory.Measure.covariance_countermonotoneLaw (μ ν : Measure ℝ) :
    cov[fun y ↦ y 0, fun y ↦ y 1; μ.countermonotoneLaw ν] =
      cov[μ.quantile, fun t ↦ ν.quantile (1 - t); volume.restrict (Ioo 0 1)] := by
  rw [Measure.countermonotoneLaw_def,
    covariance_map_fun (measurable_pi_apply 0).aestronglyMeasurable
      (measurable_pi_apply 1).aestronglyMeasurable
      (μ.measurable_countermonotoneLaw_map ν).aemeasurable]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ### The bounds -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {μ ν : Measure ℝ}

private theorem hasLaw_eval_comonotoneLaw [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    HasLaw (fun y ↦ y 0) μ (comonotoneLaw ![μ, ν]) ∧
      HasLaw (fun y ↦ y 1) ν (comonotoneLaw ![μ, ν]) :=
  have : IsProbabilityMeasure (![μ, ν] 0) := ‹IsProbabilityMeasure μ›
  have : IsProbabilityMeasure (![μ, ν] 1) := ‹IsProbabilityMeasure ν›
  ⟨⟨(measurable_pi_apply 0).aemeasurable, map_eval_comonotoneLaw ![μ, ν] 0⟩,
    ⟨(measurable_pi_apply 1).aemeasurable, map_eval_comonotoneLaw ![μ, ν] 1⟩⟩

private theorem hasLaw_eval_countermonotoneLaw [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    HasLaw (fun y ↦ y 0) μ (μ.countermonotoneLaw ν) ∧
      HasLaw (fun y ↦ y 1) ν (μ.countermonotoneLaw ν) :=
  ⟨⟨(measurable_pi_apply 0).aemeasurable, μ.map_eval_zero_countermonotoneLaw ν⟩,
    ⟨(measurable_pi_apply 1).aemeasurable, μ.map_eval_one_countermonotoneLaw ν⟩⟩

/-- Two pairs whose coordinates have the same square-integrable laws `μ` and `ν` and whose joint
distribution functions are comparable: their covariances compare the same way, with equality only
for equal joint laws. -/
private theorem covariance_le_and_eq_iff {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {U V : Ω' → ℝ} [IsProbabilityMeasure P] (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    (hU : HasLaw U μ Q) (hV : HasLaw V ν Q) (iμ : MemLp id 2 μ) (iν : MemLp id 2 ν)
    (h : ∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} ≤ Q.real {ω | U ω ≤ x ∧ V ω ≤ y}) :
    cov[X, Y; P] ≤ cov[U, V; Q] ∧ (cov[X, Y; P] = cov[U, V; Q] ↔
      IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω ↦ (U ω, V ω)) P Q) := by
  have iX := hX.memLp iμ
  have iY := hY.memLp iν
  have iXY := iX.integrable_mul iY
  have iUV := (hU.memLp iμ).integrable_mul (hV.memLp iν)
  have hXU := hX.identDistrib hU
  have hYV := hY.identDistrib hV
  exact ⟨hXU.covariance_le_covariance hYV (iX.integrable one_le_two) (iY.integrable one_le_two)
      iXY iUV h,
    hXU.covariance_eq_covariance_iff hYV (iX.integrable one_le_two) (iY.integrable one_le_two)
      iXY iUV h⟩

variable [IsProbabilityMeasure P]

/-- The comparison of a pair with laws `μ` and `ν` with the comonotone law. -/
private theorem covariance_comonotoneLaw_compare
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (iX : MemLp X 2 P) (iY : MemLp Y 2 P) :
    cov[X, Y; P] ≤ cov[fun y ↦ y 0, fun y ↦ y 1; comonotoneLaw ![μ, ν]] ∧
      (cov[X, Y; P] = cov[fun y ↦ y 0, fun y ↦ y 1; comonotoneLaw ![μ, ν]] ↔
        IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun y ↦ (y 0, y 1)) P (comonotoneLaw ![μ, ν])) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.1 ‹_›
  have : IsProbabilityMeasure ν := hY.isProbabilityMeasure_iff.1 ‹_›
  exact covariance_le_and_eq_iff hX hY hasLaw_eval_comonotoneLaw.1 hasLaw_eval_comonotoneLaw.2
    ((hX.identDistrib .id).memLp_snd iX) ((hY.identDistrib .id).memLp_snd iY)
    (hX.measureReal_le_and_le_le_comonotoneLaw hY)

/-- The comparison of the countermonotone law with a pair with laws `μ` and `ν`. -/
private theorem covariance_countermonotoneLaw_compare
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (iX : MemLp X 2 P) (iY : MemLp Y 2 P) :
    cov[fun y ↦ y 0, fun y ↦ y 1; μ.countermonotoneLaw ν] ≤ cov[X, Y; P] ∧
      (cov[fun y ↦ y 0, fun y ↦ y 1; μ.countermonotoneLaw ν] = cov[X, Y; P] ↔
        IdentDistrib (fun y ↦ (y 0, y 1)) (fun ω ↦ (X ω, Y ω)) (μ.countermonotoneLaw ν) P) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure_iff.1 ‹_›
  have : IsProbabilityMeasure ν := hY.isProbabilityMeasure_iff.1 ‹_›
  exact covariance_le_and_eq_iff hasLaw_eval_countermonotoneLaw.1
    hasLaw_eval_countermonotoneLaw.2 hX hY
    ((hX.identDistrib .id).memLp_snd iX) ((hY.identDistrib .id).memLp_snd iY)
    (hX.measureReal_countermonotoneLaw_le_and_le_le hY)

/-- **The Hoeffding-Fréchet covariance bound, upper half.** Among all pairs of square-integrable
variables with laws `μ` and `ν`, the covariance is largest under the comonotone law. -/
theorem _root_.ProbabilityTheory.HasLaw.covariance_le_covariance_comonotoneLaw
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (iX : MemLp X 2 P) (iY : MemLp Y 2 P) :
    cov[X, Y; P] ≤ cov[fun y ↦ y 0, fun y ↦ y 1; comonotoneLaw ![μ, ν]] :=
  (covariance_comonotoneLaw_compare hX hY iX iY).1

/-- **The Hoeffding-Fréchet covariance bound, lower half.** Among all pairs of square-integrable
variables with laws `μ` and `ν`, the covariance is smallest under the countermonotone law. -/
theorem _root_.ProbabilityTheory.HasLaw.covariance_countermonotoneLaw_le_covariance
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (iX : MemLp X 2 P) (iY : MemLp Y 2 P) :
    cov[fun y ↦ y 0, fun y ↦ y 1; μ.countermonotoneLaw ν] ≤ cov[X, Y; P] :=
  (covariance_countermonotoneLaw_compare hX hY iX iY).1

/-- **Equality in the upper covariance bound.** A pair of square-integrable variables with laws `μ`
and `ν` has the largest possible covariance exactly when its joint law is the comonotone law. -/
theorem _root_.ProbabilityTheory.HasLaw.covariance_eq_covariance_comonotoneLaw_iff
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (iX : MemLp X 2 P) (iY : MemLp Y 2 P) :
    cov[X, Y; P] = cov[fun y ↦ y 0, fun y ↦ y 1; comonotoneLaw ![μ, ν]] ↔
      HasLaw (fun ω ↦ ![X ω, Y ω]) (comonotoneLaw ![μ, ν]) P :=
  (covariance_comonotoneLaw_compare hX hY iX iY).2.trans
    Probability.identDistrib_prodMk_iff_hasLaw_fin_two

/-- **Equality in the lower covariance bound.** A pair of square-integrable variables with laws `μ`
and `ν` has the smallest possible covariance exactly when its joint law is the countermonotone
law. -/
theorem _root_.ProbabilityTheory.HasLaw.covariance_countermonotoneLaw_eq_covariance_iff
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (iX : MemLp X 2 P) (iY : MemLp Y 2 P) :
    cov[fun y ↦ y 0, fun y ↦ y 1; μ.countermonotoneLaw ν] = cov[X, Y; P] ↔
      HasLaw (fun ω ↦ ![X ω, Y ω]) (μ.countermonotoneLaw ν) P :=
  (covariance_countermonotoneLaw_compare hX hY iX iY).2.trans
    ((⟨.symm, .symm⟩ : _ ↔ _).trans Probability.identDistrib_prodMk_iff_hasLaw_fin_two)

end TauCeti
