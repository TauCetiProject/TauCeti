/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.BochnerMatrix
public import TauCeti.Probability.Martingale.TypeCotype.Matrix

/-!
# Martingale cotype and conditional differences on Bochner couples

On a finite discrete probability space, the conditional-difference operator
`u ↦ (E₀ u, E₁ u - E₀ u, …, Eₙ u - E_{n-1} u)` acts compatibly on the two endpoints of a Bochner
couple, even when their exponents and Banach fibres differ: it is the matrix operator
`TauCeti.CompatibleCouple.complexMethodMatrixMap` with the difference matrices
`TauCeti.diffCoeff`, and its endpoint operators are `TauCeti.finiteCondDiffLp`. Its output
includes the initial conditional expectation and uses counting measure on the time index.

Martingale cotype bounds at finite exponents control the endpoint operators
(`TauCeti.MartingaleCotypeBound.norm_finiteCondDiffLp_le`), so their geometric mean controls the
induced operator between complex interpolation spaces of Bochner couples. This is the difference
map used in interpolation of martingale cotype.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.5, pp. 238–244, and Proposition 2.4.17.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorem 4.1.2.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

namespace CompatibleCouple

-- Cotype bounds are tested on finite spaces in `Type`, as in `TypeCotype.Matrix`.
variable {K : Type} [MeasurableSpace K] [DiscreteMeasurableSpace K] [Fintype K]
  {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ ‹MeasurableSpace K›}
  {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ ℂ X₀]
  [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ ℂ X₁]
  [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V) (p₀ p₁ : ℝ≥0∞) [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

/-- Endpoint martingale cotype bounds give the geometric-mean bound for the
conditional-difference operator between the complex interpolation spaces of Bochner couples.
Both endpoint exponents are finite. -/
theorem norm_complexMethodMatrixMap_diffCoeff_le {D₀ D₁ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal D₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal D₁)
    (hp₀ : p₀ ≠ ∞) (hp₁ : p₁ ≠ ∞) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (u : (C.bochnerCouple p₀ p₁ ν).ComplexMethodSpace θ) :
    ‖C.complexMethodMatrixMap p₀ p₁ ν (ν.prod (Measure.count : Measure (Fin (n + 1))))
        (fun z y ↦ diffCoeff ν F z.2 z.1 y) θ u‖ ≤
      (D₀ : ℝ) ^ (1 - θ) * (D₁ : ℝ) ^ θ * ‖u‖ :=
  C.norm_complexMethodMatrixMap_le p₀ p₁ D₀.coe_nonneg D₁.coe_nonneg
    (h₀.norm_finiteCondDiffLp_le hp₀ n) (h₁.norm_finiteCondDiffLp_le hp₁ n) hθ u

end CompatibleCouple

end TauCeti
