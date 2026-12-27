/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Representation
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

/-!
# Uniqueness of the Levy--Khintchine representation

This file completes the Levy--Khintchine representation of Bernstein functions by proving that
its killing coefficient, drift coefficient, and Levy measure are unique. The killing coefficient
is the value of the exponent at zero, which agreement on the positive half-line already fixes
because the exponent is continuous at that endpoint. The drift coefficient is the limit of the
exponent divided by its parameter at infinity, so it is determined whatever its sign.

Once the drifts agree, differentiating on the positive half-line and cancelling the drift gives the
Laplace transform of `x mu(dx)`. Uniqueness of open-half-line Laplace representations identifies
these weighted measures; multiplication by `x` is invertible away from zero, and the Levy condition
`mu {0} = 0` recovers `mu`.

## Main declarations

* `TauCeti.eq_of_eqOn_bernsteinLevyKhintchineExponent`: two Levy--Khintchine triplets defining
  the same function on `(0, infinity)` are equal.
* `TauCeti.IsBernsteinFunction.existsUnique_eqOn_bernsteinLevyKhintchineExponent`: every
  Bernstein function has a unique Levy--Khintchine triplet.

## References

* R. Schilling, R. Song, Z. Vondracek, *Bernstein Functions: Theory and Applications*
  (de Gruyter, 2nd ed. 2012), Theorem 3.2.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The Levy--Khintchine exponent is continuous on the nonnegative half-line. -/
private lemma continuousOn_bernsteinLevyKhintchineExponent (a b : ℝ) (μ : Measure ℝ≥0) :
    ContinuousOn (bernsteinLevyKhintchineExponent a b μ) (Ici 0) := by
  rw [funext (bernsteinLevyKhintchineExponent_apply a b μ)]
  exact (Continuous.continuousOn (by fun_prop)).add
    (continuousOn_bernsteinLevyJumpExponent μ)

/-- **Uniqueness of Levy--Khintchine triplets.** If two triplets give the same function on the
positive half-line, then their killing coefficients, drift coefficients, and Levy measures
are respectively equal. The coefficients may be arbitrary real numbers. -/
theorem eq_of_eqOn_bernsteinLevyKhintchineExponent
    {a b a' b' : ℝ} {μ ν : Measure ℝ≥0}
    (hμ : IsBernsteinLevyMeasure μ) (hν : IsBernsteinLevyMeasure ν)
    (heq : Set.EqOn (bernsteinLevyKhintchineExponent a b μ)
      (bernsteinLevyKhintchineExponent a' b' ν) (Ioi 0)) :
    a = a' ∧ b = b' ∧ μ = ν := by
  have ha : a = a' := by
    have heqIci := heq.of_subset_closure
      (continuousOn_bernsteinLevyKhintchineExponent a b μ)
      (continuousOn_bernsteinLevyKhintchineExponent a' b' ν)
      Ioi_subset_Ici_self (by rw [closure_Ioi])
    simpa only [bernsteinLevyKhintchineExponent_zero] using heqIci (mem_Ici.mpr le_rfl)
  have hb : b = b' :=
    tendsto_nhds_unique (tendsto_bernsteinLevyKhintchineExponent_div_atTop a b μ) <|
      (tendsto_bernsteinLevyKhintchineExponent_div_atTop a' b' ν).congr' <| by
        filter_upwards [Filter.eventually_gt_atTop 0] with t ht
        rw [heq ht]
  have hlaplace : Set.EqOn
      (fun t => ∫ x : ℝ≥0, (x : ℝ) * Real.exp (-(t * (x : ℝ))) ∂μ)
      (fun t => ∫ x : ℝ≥0, (x : ℝ) * Real.exp (-(t * (x : ℝ))) ∂ν)
      (Ioi 0) := by
    intro t ht
    have hderiv := heq.deriv isOpen_Ioi ht
    rwa [deriv_bernsteinLevyKhintchineExponent hμ.integrable_min_one a b ht,
      deriv_bernsteinLevyKhintchineExponent hν.integrable_min_one a' b' ht, hb,
      add_right_inj] at hderiv
  have hweighted : bernsteinLevyDerivativeMeasure μ = bernsteinLevyDerivativeMeasure ν :=
    (representsLaplaceOnIoi_bernsteinLevyDerivativeMeasure hμ.integrable_min_one).unique
      ((representsLaplaceOnIoi_bernsteinLevyDerivativeMeasure
        hν.integrable_min_one).congr hlaplace)
  have hmeasure : μ = ν := by
    calc
      μ = (bernsteinLevyDerivativeMeasure μ).withDensity
          (fun x => (x : ℝ≥0∞)⁻¹) :=
        (withDensity_inv_bernsteinLevyDerivativeMeasure hμ.measure_singleton_zero).symm
      _ = (bernsteinLevyDerivativeMeasure ν).withDensity
          (fun x => (x : ℝ≥0∞)⁻¹) := by rw [hweighted]
      _ = ν := withDensity_inv_bernsteinLevyDerivativeMeasure hν.measure_singleton_zero
  exact ⟨ha, hb, hmeasure⟩

/-- **Every Bernstein function has a unique Levy--Khintchine triplet.** The components of the
triple are respectively the killing coefficient, drift coefficient, and Levy measure. -/
theorem IsBernsteinFunction.existsUnique_eqOn_bernsteinLevyKhintchineExponent
    {f : ℝ → ℝ} (hf : IsBernsteinFunction f) :
    ∃! p : ℝ × ℝ × Measure ℝ≥0,
      0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ IsBernsteinLevyMeasure p.2.2 ∧
        Set.EqOn f (bernsteinLevyKhintchineExponent p.1 p.2.1 p.2.2) (Ici 0) := by
  obtain ⟨a, b, μ, ha, hb, hμ, heq⟩ := hf.exists_eqOn_bernsteinLevyKhintchineExponent
  refine ⟨(a, b, μ), ⟨ha, hb, hμ, heq⟩, ?_⟩
  rintro ⟨a', b', ν⟩ ⟨-, -, hν, heq'⟩
  have htriplet := eq_of_eqOn_bernsteinLevyKhintchineExponent hμ hν fun t ht =>
    (heq (Ioi_subset_Ici_self ht)).symm.trans (heq' (Ioi_subset_Ici_self ht))
  rcases htriplet with ⟨rfl, rfl, rfl⟩
  rfl

end TauCeti

end
