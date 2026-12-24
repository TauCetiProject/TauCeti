/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.IsometricAction
public import TauCeti.MeasureTheory.Function.LpSection.Action

/-!
# Strong continuity of the `Lᵖ`-section representation of a smooth action

Let a Lie group `G` act on a compact manifold `M`, preserving a finite measure `μ`, and on a vector
bundle `E → M` by an isometric action `Φ` that is `C^n` in trivializations
(`TauCeti.IsometricBundleAction.IsContMDiff`), for instance `C^0`. Then `G` moves continuous
sections continuously, so the representation of `G` on the `Lᵖ` sections of `E` is strongly
continuous for `p < ∞`
(`TauCeti.IsometricBundleAction.IsContMDiff.continuous_lpSectionRepresentation_apply`). For
`p = 2` this is the hypothesis under which the equivariant index of an operator between `L²`
sections is defined.

## Main results

* `TauCeti.IsometricBundleAction.IsContMDiff.continuous_lpSectionRepresentation_apply`: the orbits
  `g ↦ π g f` of the representation on `Lᵖ` sections are continuous.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff ENNReal Manifold

namespace TauCeti.IsometricBundleAction

variable {𝕜 : Type*} [RCLike 𝕜]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [MulAction G M] {n : ℕ∞ω}
  [LieGroup IG n G] [ContMDiffSMul IG I n G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F] {E : M → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [∀ x, Module ℝ (E x)] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E I]
  [ContinuousFiberNorm F E] {μ : Measure M} [IsFiniteMeasure μ]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : IsometricBundleAction 𝕜 F E G}

/-- **Strong continuity of the `Lᵖ`-section representation of a smooth action.** If a Lie group
`G` acts `C^n` on a compact manifold `M`, preserving a finite measure `μ`, and by an isometric
action `Φ` on `E → M` that is `C^n` in trivializations, then for `p < ∞` every orbit `g ↦ π g f` in
`Lᵖ(E, μ)` is continuous. -/
theorem IsContMDiff.continuous_lpSectionRepresentation_apply (h : Φ.IsContMDiff IG I n)
    (hμ : ∀ g : G, MeasurePreserving (g • ·) μ μ) (hp : p ≠ ⊤) (f : LpSection 𝕜 F E p μ) :
    Continuous fun g ↦ Φ.lpSectionRepresentation hμ p g f :=
  Φ.continuous_lpSectionRepresentation_apply I hμ hp
    (fun u ↦ h.continuous_apply_section (contMDiff_inv_smul IG I n).continuous
      u.contMDiff.continuous) f

end TauCeti.IsometricBundleAction
