/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Difference.Matrix
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Finite conditional-difference synthesis on Lᵖ

For a finite discrete sample space, synthesis sends a sequence of functions to the sum of
its diagonal conditional differences, including the initial conditional expectation.
The input uses the product of the sample measure with counting measure on the time index.
The map is constructed from singleton averages and singleton indicators, so it is defined
on equivalence classes even when some atoms have measure zero. This description also makes
it compatible with the endpoint embeddings of Bochner couples.
-/

public noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {𝕜 E K : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [CompleteSpace E] [Fintype K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  (ν : Measure K) [IsFiniteMeasure ν] (F : Filtration ℕ mK) (n : ℕ)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Synthesis of the diagonal conditional differences up to time `n`, as an operator
`Lᵖ(ν ⊗ count; E) → Lᵖ(ν; E)`. The term at time zero is the initial conditional expectation. -/
def finiteSynthesisLp : Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1)))) →L[𝕜] Lp E p ν :=
  ∑ x, (indicatorConstLpL 𝕜 p (measurableSet_singleton x) (measure_ne_top ν _)).comp
    (∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 •
      Set.setAverageLp (𝕜 := 𝕜) (F := E) (p := p)
        (μ := ν.prod (Measure.count : Measure (Fin (n + 1)))) {z} (measure_lt_top _ _))

/-- The singleton-average formula for finite synthesis, as an equality of Lᵖ classes. -/
theorem finiteSynthesisLp_apply (u : Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    finiteSynthesisLp (𝕜 := 𝕜) ν F n p u =
      ∑ x, indicatorConstLp p (measurableSet_singleton x) (measure_ne_top ν _)
        (∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 •
          ⨍ a in {z}, u a ∂(ν.prod (Measure.count : Measure (Fin (n + 1))))) := by
  simp only [finiteSynthesisLp, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, indicatorConstLpL_apply, Set.setAverageLp_apply]

/-- A representative of finite synthesis is the difference matrix acting on the
singleton averages of the input. Null atoms contribute zero. -/
theorem coeFn_finiteSynthesisLp (u : Lp E p (ν.prod (Measure.count : Measure (Fin (n + 1))))) :
    finiteSynthesisLp (𝕜 := 𝕜) ν F n p u =ᵐ[ν] fun x ↦
      ∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 •
        ⨍ a in {z}, u a ∂(ν.prod (Measure.count : Measure (Fin (n + 1)))) := by
  classical
  rw [finiteSynthesisLp_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.2 fun x ↦
    (indicatorConstLp_coeFn (p := p) (hs := measurableSet_singleton x)
      (hμs := measure_ne_top ν _) (c := ∑ z : K × Fin (n + 1),
        diffCoeff ν F z.2 x z.1 •
          ⨍ a in {z}, u a ∂(ν.prod (Measure.count : Measure (Fin (n + 1))))))] with y hy
  simp only [Finset.sum_apply, hy]
  simp

end TauCeti
