/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.InducedMetric.Basic
public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.InducedMetric

/-!
# Classes of smooth sections for a Hermitian metric induced by a bundle isomorphism

Let `E`, `E'` be smooth complex vector bundles over a compact manifold `B`, the fibres of `E'`
being complex inner product spaces, and `G x : E x ≃L[ℂ] E' x` a bundle isomorphism continuous on
total spaces, as is its inverse. The isometry `Lᵖ(E, h_G, μ) ≃ₗᵢ Lᵖ(E', μ)` induced by `G`
(`TauCeti.LpSection.withInducedMetricEquiv`) sends the class of a smooth section `s` of `E`,
transported to the copy `TauCeti.WithInducedMetric G` carrying the induced metric
(`TauCeti.WithInducedMetric.contMDiffSectionEquiv`), to the class of the smooth section
`x ↦ G x (s x)` of `E'`.

For `E = E'` with Hermitian metric `h`, this identifies the class of a smooth section in
`L²(E, h(G ·, G ·), μ)` with the class of its image under `G` in `L²(E, h, μ)`, on which
`G P G⁻¹` acts when an operator `P` acts on the former.

The file is the `Lᵖ` companion of
`TauCeti.Geometry.Manifold.VectorBundle.Riemannian.InducedMetric.Basic`, kept apart as
`TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric.Lp.Basic` is for
`TauCeti.WithFiberMetric`.

## Main results

* `TauCeti.LpSection.withInducedMetricEquiv_toLp`: the isometry of `Lᵖ` sections on classes
  of smooth sections.
* `TauCeti.LpSection.withInducedMetricEquiv_toLp_eq_toLp_symm_trans`: the same, for an operator
  `T : Γ(E) ≃ Γ(E')` acting on smooth sections by `G`, read on the sections of the copy.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti.LpSection

open WithInducedMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {E E' : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [TopologicalSpace (TotalSpace V E)] [TopologicalSpace (TotalSpace V' E')]
  [FiberBundle V E] [FiberBundle V' E'] [VectorBundle ℝ V E] [VectorBundle ℝ V' E']
  [VectorBundle ℂ V E] [VectorBundle ℂ V' E'] [T2Space B] [CompactSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (μ : Measure B) [IsFiniteMeasure μ] {G : ∀ x, E x ≃L[ℂ] E' x} [ContinuousFiberNorm V' E']
  [ContinuousFiberNorm V (WithInducedMetric G)]

/-- **Classes of smooth sections.** The isometry `Lᵖ(E, h_G, μ) ≃ₗᵢ Lᵖ(E', μ)` induced by `G` sends
the class of a smooth section `s` of `E`, for the induced metric, to the class of the smooth section
`t = G s` of `E'`. -/
theorem withInducedMetricEquiv_toLp
    (hG : Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V' z.proj (G z.proj z.snd))
    (hG' : Continuous fun z : TotalSpace V' E' ↦ TotalSpace.mk' V z.proj ((G z.proj).symm z.snd))
    (s : Cₛ^∞⟮IB; V, E⟯) (t : Cₛ^∞⟮IB; V', E'⟯) (hst : ∀ x, t x = G x (s x)) :
    withInducedMetricEquiv p μ hG hG'
        (ContMDiffSection.toLp p μ (contMDiffSectionEquiv IB G ∞ s)) =
      ContMDiffSection.toLp p μ t := by
  refine ext _ _ ?_
  filter_upwards [coeFn_withInducedMetricEquiv hG hG'
      (ContMDiffSection.toLp p μ (contMDiffSectionEquiv IB G ∞ s)),
    ContMDiffSection.coeFn_toLp p μ (contMDiffSectionEquiv IB G ∞ s),
    ContMDiffSection.coeFn_toLp p μ t] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, hst, contMDiffSectionEquiv_apply, linearIsometryEquiv_toWithInducedMetric]

/-- **Operators acting by `G` on smooth sections.** If `T : Γ(E) ≃ Γ(E')` acts on smooth sections
by `G`, the isometry `Lᵖ(E, h_G, μ) ≃ₗᵢ Lᵖ(E', μ)` induced by `G` acts on classes of smooth
sections as `T`, read on the sections of the copy carrying the induced metric. -/
theorem withInducedMetricEquiv_toLp_eq_toLp_symm_trans
    (hG : Continuous fun z : TotalSpace V E ↦ TotalSpace.mk' V' z.proj (G z.proj z.snd))
    (hG' : Continuous fun z : TotalSpace V' E' ↦ TotalSpace.mk' V z.proj ((G z.proj).symm z.snd))
    {T : Cₛ^∞⟮IB; V, E⟯ ≃ₗ[ℂ] Cₛ^∞⟮IB; V', E'⟯} (hT : ∀ s x, T s x = G x (s x))
    (u : Cₛ^∞⟮IB; V, WithInducedMetric G⟯) :
    withInducedMetricEquiv p μ hG hG' (ContMDiffSection.toLp p μ u) =
      ContMDiffSection.toLp p μ ((contMDiffSectionEquiv IB G ∞).symm.trans T u) := by
  have := withInducedMetricEquiv_toLp p μ hG hG' ((contMDiffSectionEquiv IB G ∞).symm u)
    ((contMDiffSectionEquiv IB G ∞).symm.trans T u) fun x ↦ hT _ x
  rwa [LinearEquiv.apply_symm_apply] at this

end TauCeti.LpSection
