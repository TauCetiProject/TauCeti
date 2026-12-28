/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.DarmoisSkitovich
import TauCeti.Probability.Independence.FinTwo

/-!
# The Kac–Bernstein theorem

Let `X` and `Y` be independent real random variables. Then `X + Y` and `X - Y` are independent if
and only if `X` and `Y` are normal with equal variances. No moment is assumed, and point masses
count as normal.

The sum and the difference are the linear forms in `X` and `Y` with coefficients `(1, 1)` and
`(1, -1)`, so this is the two-variable case of the characterization of independent linear forms,
`ProbabilityTheory.iIndepFun.indepFun_sum_mul_iff`, which contains the Darmois–Skitovich theorem.
For square-integrable `X` and `Y` the covariance of `X + Y` and `X - Y` is `Var[X] - Var[Y]`.

## Main results

* `ProbabilityTheory.IndepFun.indepFun_add_sub_iff`: the Kac–Bernstein theorem.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Page numbers are those of the revised version. Thm 5.1.1, p. 61,
  attributed there to S. N. Bernstein (1941); the statement is attributed to M. Kac (1939) on p. 2.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The Kac–Bernstein theorem.** For independent real random variables `X` and `Y`, the sum
`X + Y` and the difference `X - Y` are independent if and only if `X` and `Y` are normal with equal
variances. No moment is assumed, and a point mass counts as normal. -/
theorem _root_.ProbabilityTheory.IndepFun.indepFun_add_sub_iff [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ((fun ω ↦ X ω + Y ω) ⟂ᵢ[P] fun ω ↦ X ω - Y ω) ↔
      HasGaussianLaw X P ∧ HasGaussianLaw Y P ∧ Var[X; P] = Var[Y; P] := by
  have hind : iIndepFun (![X, Y] : Fin 2 → Ω → ℝ) P := Probability.iIndepFun_fin_two_iff.2 hXY
  have hm : ∀ i, AEMeasurable ((![X, Y] : Fin 2 → Ω → ℝ) i) P := by
    simpa [Fin.forall_fin_two] using ⟨hX, hY⟩
  have h := hind.indepFun_sum_mul_iff hm (a := ![1, 1]) (b := ![1, -1])
    (by simp [Fin.forall_fin_two]) (by simp [Fin.forall_fin_two])
  simpa [Fin.forall_fin_two, Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero, and_assoc] using h

end TauCeti
