/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Pullback
public import TauCeti.MeasureTheory.Measure.Trim

/-!
# The inclusion `Lᵖ(m) → Lᵖ` of a sub-σ-algebra

For a sub-σ-algebra `m ≤ mα`, a class of `Lᵖ(μ.trim hm)` is a class of `Lᵖ(μ)`. This inclusion is
the linear isometry `MeasureTheory.Lp.trimInclusion`, with range the subspace
`MeasureTheory.lpMeas` of `m`-measurable classes. At `p = 2`, for this inclusion `V` and its adjoint
`V†`, the projection `V V†` onto the range is the `L²` conditional expectation given `m`
(`MeasureTheory.Lp.trimInclusion_apply_adjoint_apply`).

The inclusion is precomposition with the identity, which is measure preserving from `μ` to
`μ.trim hm` (`MeasureTheory.Lp.trimInclusion_eq_compMeasurePreservingₗᵢ`). The formula for `V V†`
is a case of the one for precomposition with any measure-preserving map
(`MeasureTheory.Lp.compMeasurePreservingₗᵢ_apply_adjoint_apply`).
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} (𝕜 : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
  {m mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Inclusion

variable [NormedSpace 𝕜 E]

/-- **The inclusion of a sub-σ-algebra**, the linear isometry `Lᵖ(μ.trim hm) → Lᵖ(μ)` sending the
class of an `m`-measurable function to its class. -/
def trimInclusion (hm : m ≤ mα) : Lp E p (μ.trim hm) →ₗᵢ[𝕜] Lp E p μ :=
  (lpMeas E 𝕜 m p μ).subtypeₗᵢ.comp (lpMeasToLpTrimLie E 𝕜 p μ hm).symm.toLinearIsometry

/-- The inclusion does not change the function. -/
theorem coeFn_trimInclusion (hm : m ≤ mα) (f : Lp E p (μ.trim hm)) :
    trimInclusion 𝕜 hm f =ᵐ[μ] f :=
  lpTrimToLpMeas_ae_eq (𝕜 := 𝕜) hm f

/-- The inclusion is precomposition with the identity, as a measure-preserving map from `μ` to
its restriction. The σ-algebra of the codomain is given explicitly, since it differs from the one
on the domain. -/
theorem trimInclusion_eq_compMeasurePreservingₗᵢ (hm : m ≤ mα) :
    trimInclusion (E := E) (p := p) (μ := μ) 𝕜 hm =
      letI := m
      compMeasurePreservingₗᵢ (μb := μ.trim hm) 𝕜 id (measurePreserving_id_trim hm μ) := by
  letI := m
  exact LinearIsometry.ext fun f ↦ Lp.ext <| (coeFn_trimInclusion 𝕜 hm f).trans
    (coeFn_compMeasurePreserving (μb := μ.trim hm) f (measurePreserving_id_trim hm μ)).symm

/-- The range of the inclusion is the subspace of `m`-measurable classes. -/
theorem range_trimInclusion (hm : m ≤ mα) :
    LinearMap.range (trimInclusion (E := E) (p := p) (μ := μ) 𝕜 hm).toLinearMap =
      lpMeas E 𝕜 m p μ := by
  ext f
  refine ⟨?_, fun hf ↦ ⟨lpMeasToLpTrimLie E 𝕜 p μ hm ⟨f, hf⟩, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    exact ((lpMeasToLpTrimLie E 𝕜 p μ hm).symm g).property
  · exact congrArg Subtype.val ((lpMeasToLpTrimLie E 𝕜 p μ hm).symm_apply_apply ⟨f, hf⟩)

end Inclusion

/-- **The inclusion after its adjoint is the conditional expectation.** For the inclusion
`V : L²(μ.trim hm) → L²(μ)`, the projection `V V†` is the `L²` conditional expectation given
`m`. -/
theorem trimInclusion_apply_adjoint_apply [InnerProductSpace 𝕜 E] [CompleteSpace E] (hm : m ≤ mα)
    (g : Lp E 2 μ) :
    trimInclusion 𝕜 hm
        (ContinuousLinearMap.adjoint (trimInclusion 𝕜 hm).toContinuousLinearMap g) =
      condExpL2 E 𝕜 hm g := by
  rw [trimInclusion_eq_compMeasurePreservingₗᵢ]
  exact compMeasurePreservingₗᵢ_apply_adjoint_apply _ MeasurableSpace.comap_id.symm hm g

end MeasureTheory.Lp
