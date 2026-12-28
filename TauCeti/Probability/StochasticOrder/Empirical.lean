/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Majorization
public import TauCeti.Probability.Process.Empirical.Measure
public import TauCeti.Probability.StochasticOrder.Convex
import TauCeti.Analysis.Convex.HardyLittlewoodPolya

/-!
# The convex order of empirical laws and majorization

The empirical law of a finite family `x : κ → ℝ` is the measure `(card κ)⁻¹ ∑ᵢ δ_{x i}`
(`TauCeti.Probability.empiricalFiniteMeasure`). For nonempty `κ` it is the uniform probability
measure on the values of `x`, counted with multiplicity; for an empty family it is the zero
measure. Every function is integrable against it and integrates to the average
`(card κ)⁻¹ ∑ᵢ φ (x i)`, so the convex order between two empirical laws compares averages of convex
functions over the two families (`TauCeti.convexOrderLE_empiricalFiniteMeasure_iff`). The families
may have different index types, and so different sizes.

On a common index type the averages carry the same factor, and the comparison of sums of convex
functions is majorization by the Hardy–Littlewood–Pólya theorem in Karamata's form
(`TauCeti.majorizes_iff_forall_convexOn`). So `x ≺ y` exactly when the empirical law of `x` is
below that of `y` in the convex order (`TauCeti.majorizes_iff_convexOrderLE`). This places finite
majorization inside the convex order of laws on `ℝ`, so results about the convex order apply to
real vectors through their empirical laws. For instance its stop-loss characterisation
`TauCeti.convexOrderLE_iff_stopLoss`, which is stated for probability measures, applies to vectors
indexed by a nonempty type.

## Main results

* `TauCeti.convexOrderLE_empiricalFiniteMeasure_iff`: the convex order between empirical laws
  compares averages of convex functions.
* `TauCeti.majorizes_iff_convexOrderLE`: majorization is the convex order of the empirical laws.

## References

* A. W. Marshall, I. Olkin and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2011, 4.B.1, p. 156, and 4.B.3–4.B.4, p. 158.
* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (3.A.1), p. 109.
-/

public section

open MeasureTheory Finset
open TauCeti.Probability

namespace TauCeti

variable {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ']

/-- **The convex order of empirical laws.** The empirical law of `x : κ → ℝ` is below that of
`y : κ' → ℝ` in the convex order exactly when every convex `φ` has a smaller average over `x`
than over `y`: `(card κ)⁻¹ ∑ᵢ φ (x i) ≤ (card κ')⁻¹ ∑ⱼ φ (y j)`. -/
theorem convexOrderLE_empiricalFiniteMeasure_iff (x : κ → ℝ) (y : κ' → ℝ) :
    ConvexOrderLE (empiricalFiniteMeasure x : Measure ℝ) (empiricalFiniteMeasure y : Measure ℝ) ↔
      ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
        (Fintype.card κ : ℝ)⁻¹ * ∑ i, φ (x i) ≤ (Fintype.card κ' : ℝ)⁻¹ * ∑ j, φ (y j) := by
  simp only [convexOrderLE_def, integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    integrable_empiricalFiniteMeasure, smul_eq_mul, true_and, forall_const]

/-- **Majorization is the convex order of the empirical laws.** A real vector `x` is majorized
by `y` exactly when the empirical law of `x` is below that of `y` in the convex order. -/
theorem majorizes_iff_convexOrderLE (x y : ι → ℝ) :
    Majorizes x y ↔
      ConvexOrderLE (empiricalFiniteMeasure x : Measure ℝ)
        (empiricalFiniteMeasure y : Measure ℝ) := by
  rw [convexOrderLE_empiricalFiniteMeasure_iff, majorizes_iff_forall_convexOn]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hcard : 0 < (Fintype.card ι : ℝ)⁻¹ := by positivity
    exact forall₂_congr fun φ _ ↦ (mul_le_mul_iff_of_pos_left hcard).symm

end TauCeti
