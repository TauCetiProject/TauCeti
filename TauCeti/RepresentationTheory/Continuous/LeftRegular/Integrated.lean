/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.RepresentationTheory.Continuous.Integrated.Basic
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

/-!
# Integrated left translations

For every finite exponent `p ≥ 1`, `Measure.leftRegular` integrates to `Lp.convolutionL`.
Both use the orbit `x ↦ Lₓv` where `Lₓv(y) = v(x⁻¹y)` almost everywhere. The comparison
identifies the Banach space representation with its action by convolution and in particular
applies to the unitary representation on L².
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The operators of the left regular representation are the linear isometries of left
translation viewed as operators on Lᵖ. -/
theorem leftRegular_apply_eq_leftTranslation {G 𝕜 E : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (μ : Measure G) [μ.IsMulLeftInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : G) (v : Lp E p μ) :
    μ.leftRegular 𝕜 E p x v = Lp.leftTranslation μ p 𝕜 x v :=
  Lp.ext ((μ.coeFn_leftRegular (𝕜 := 𝕜) p x v).trans
    (Lp.coeFn_leftTranslation (𝕜 := 𝕜) x v).symm)

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

-- Following `TauCeti.Analysis.CStarAlgebra.Action.Covariant.Integrated`,
-- use the original σ-algebra on the additive tag so that both forms act on the same L¹ classes.
/-- Keep the original measurable space when tagging the group for the integrated operator. -/
@[reducible] local instance leftRegularMeasurableSpaceAdditive : MeasurableSpace (Additive G) :=
  ‹MeasurableSpace G›

/-- The original measurable space is Borel for the unchanged topology. -/
local instance leftRegularBorelSpaceAdditive : BorelSpace (Additive G) := ‹BorelSpace G›

/-- The original measure keeps its inner regularity on finite-measure sets. -/
local instance leftRegularInnerRegularCompactLTTopAdditive :
    InnerRegularCompactLTTop (X := Additive G) μ :=
  inferInstanceAs (InnerRegularCompactLTTop (X := G) μ)

variable (μ) in
/-- Integrating the left regular representation against an L¹ weight gives precisely
the operator of left convolution by this weight. The additive tag only renames the
group operation for the interface of `ContRepresentation.integratedOperatorL1`. -/
theorem integratedOperatorL1_leftRegular (hp : p ≠ ∞) (f : Lp 𝕜 1 μ) :
    ContRepresentation.integratedOperatorL1 (G := Additive G) ((μ.leftRegular 𝕜 E p).restrict
      (MulEquiv.multiplicativeAdditive G).toMonoidHom)
      (fun v ↦ μ.continuous_leftRegular_apply (𝕜 := 𝕜) p hp v)
      ⟨1, fun g ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x ↦ by simp [ContRepresentation.restrict_apply])⟩ (μ : Measure (Additive G)) f =
      Lp.convolutionL (𝕜 := 𝕜) (E := E) μ p hp f := by
  ext v : 1
  have hi : ∫ g, f g • μ.leftRegular 𝕜 E p g v ∂μ = Lp.convolutionL μ p hp f v := by
    simp_rw [leftRegular_apply_eq_leftTranslation, Lp.convolutionL_apply]
  refine Eq.trans ?_ hi
  exact ContRepresentation.integratedOperatorL1_apply (G := Additive G)
    (μ := (μ : Measure (Additive G))) f v

end MeasureTheory.Measure
