/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Probability mass functions from the standard simplex

A point `p : Convexity.StdSimplex ℝ ι` of the standard simplex over a finite type is a finite
probability distribution. `Convexity.StdSimplex.toPMF` is the probability mass function with the
weights of `p`, which turns `p` into a measure through `PMF.toMeasure`.

## Main results

* `Convexity.StdSimplex.toPMF_apply`, `Convexity.StdSimplex.toReal_toPMF_apply`: the masses of
  `p.toPMF` are the weights of `p`.
* `Convexity.StdSimplex.support_toPMF`: the support of `p.toPMF` is the support of the weights.
* `Convexity.StdSimplex.integral_toMeasure_toPMF`: integration against `p.toPMF.toMeasure` is
  the dot product with the weights.
* `Convexity.StdSimplex.ae_toMeasure_toPMF_iff`: a property holds almost surely for
  `p.toPMF.toMeasure` exactly when it holds on the support of the weights.
-/

public section

open MeasureTheory Matrix

namespace Convexity.StdSimplex

variable {ι : Type*} [Fintype ι]

/-- The probability mass function with the weights of `p`. -/
noncomputable def toPMF (p : StdSimplex ℝ ι) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i), p.total_of_fintype,
      ENNReal.ofReal_one])

/-- The mass of `p.toPMF` at `i` is the weight of `i`, as an extended nonnegative real. -/
@[simp]
theorem toPMF_apply (p : StdSimplex ℝ ι) (i : ι) :
    p.toPMF i = ENNReal.ofReal (p.weights i) :=
  PMF.ofFintype_apply _ i

/-- The real mass of `p.toPMF` at `i` is the weight of `i`. -/
theorem toReal_toPMF_apply (p : StdSimplex ℝ ι) (i : ι) :
    (p.toPMF i).toReal = p.weights i := by
  rw [toPMF_apply, ENNReal.toReal_ofReal (p.weights_nonneg i)]

/-- The support of `p.toPMF` is the support of the weights of `p`. -/
@[simp]
theorem support_toPMF (p : StdSimplex ℝ ι) : p.toPMF.support = ↑p.weights.support := by
  ext i
  simp [PMF.mem_support_iff, (p.weights_nonneg i).ge_iff_eq']

/-- Integration against the measure of `p.toPMF` is the dot product with the weights of `p`. -/
theorem integral_toMeasure_toPMF [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ ι) (g : ι → ℝ) :
    ∫ i, g i ∂p.toPMF.toMeasure = ⇑p.weights ⬝ᵥ g := by
  rw [PMF.integral_eq_sum, dotProduct]
  simp only [toReal_toPMF_apply, smul_eq_mul]

/-- A property holds almost surely for the measure of `p.toPMF` if and only if it holds on the
support of the weights of `p`. -/
theorem ae_toMeasure_toPMF_iff [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p : StdSimplex ℝ ι) {P : ι → Prop} :
    (∀ᵐ i ∂p.toPMF.toMeasure, P i) ↔ ∀ i ∈ p.weights.support, P i := by
  rw [ae_iff, p.toPMF.toMeasure_apply_eq_zero_iff (Set.toFinite _).measurableSet,
    support_toPMF, Set.disjoint_left]
  simp only [Finset.mem_coe, Set.mem_ofPred_eq, not_not]

end Convexity.StdSimplex
