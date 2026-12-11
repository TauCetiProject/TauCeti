/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
public import TauCeti.MeasureTheory.Function.LpSection.Dense

/-!
# `Lᵖ` sections of a bundle carrying a chosen metric

Let `E` be a real vector bundle and `G` a continuous Riemannian metric on it. The real `Lᵖ` space
of `E` with the metric `G` is the space of `Lᵖ` sections of `TauCeti.WithFiberMetric G`, the copy
of `E` whose fibres carry the inner product `G`; for `p = 2` its inner product is
`⟪u, v⟫ = ∫ G(u x, v x) dμ`. This file supplies two pieces of API for these spaces.

* **Smooth sections.** Over a compact manifold, a smooth section `s` of `E` has a class in this
  space (`TauCeti.WithFiberMetric.toLp`), represented by `s`
  (`TauCeti.WithFiberMetric.coeFn_toLp`). This is the real counterpart of
  `ContMDiffSection.toLp`, which takes values in the `Lᵖ` sections of a complex bundle.
* **Equal metrics.** The space depends on the term `G`, and two terms of the same metric, such as a
  continuous metric and the continuous metric underlying a smooth one, give spaces with the same
  elements. Transport along an equality `G = G'` is a linear isometric equivalence
  (`TauCeti.WithFiberMetric.lpSectionCongr`) that does not change representatives
  (`TauCeti.WithFiberMetric.coeFn_lpSectionCongr`) and sends the class of a smooth section to its
  class (`TauCeti.WithFiberMetric.lpSectionCongr_toLp`); its inverse is the transport along
  `G' = G` (`TauCeti.WithFiberMetric.lpSectionCongr_symm`).

## Main definitions

* `TauCeti.WithFiberMetric.toLp`: the class in `Lᵖ` of a smooth section of `E`.
* `TauCeti.WithFiberMetric.lpSectionCongr`: transport of `Lᵖ` sections along `G = G'`.
-/

public noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]

namespace TauCeti.WithFiberMetric

variable [MeasurableSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B]
  (μ : Measure B) (p : ℝ≥0∞)

/-- **Equal metrics give the same `Lᵖ` sections.** The identity of sections, as a linear isometric
equivalence between the real `Lᵖ` spaces of `E` with two equal continuous metrics. It transports
statements about the `Lᵖ` sections of `E` with a metric `G` to the same metric presented as a
different term `G'`, for instance a continuous metric presented as a smooth one. -/
def lpSectionCongr [Fact (1 ≤ p)] {G G' : ContinuousRiemannianMetric F E} (h : G = G') :
    LpSection ℝ F (WithFiberMetric G) p μ ≃ₗᵢ[ℝ] LpSection ℝ F (WithFiberMetric G') p μ :=
  h ▸ LinearIsometryEquiv.refl ℝ _

/-- Transport along `G = G` is the identity. -/
@[simp]
theorem lpSectionCongr_refl [Fact (1 ≤ p)] {G : ContinuousRiemannianMetric F E} (h : G = G) :
    lpSectionCongr μ p h = LinearIsometryEquiv.refl ℝ _ :=
  (rfl)

/-- The inverse of the transport along `G = G'` is the transport along `G' = G`. -/
@[simp]
theorem lpSectionCongr_symm [Fact (1 ≤ p)] {G G' : ContinuousRiemannianMetric F E} (h : G = G') :
    (lpSectionCongr μ p h).symm = lpSectionCongr μ p h.symm := by
  subst h
  rfl

/-- Transport along equal metrics does not change representatives. -/
theorem coeFn_lpSectionCongr [Fact (1 ≤ p)] {G G' : ContinuousRiemannianMetric F E} (h : G = G')
    (u : LpSection ℝ F (WithFiberMetric G) p μ) :
    ∀ᵐ x ∂μ, lpSectionCongr μ p h u x = metricChange G G' x (u x) := by
  subst h
  exact .of_forall fun x ↦ (metricChange_apply G G x (u x)).symm

variable [CompactSpace B] [IsFiniteMeasure μ]
  (G : ContinuousRiemannianMetric F E)

/-- The **class in `Lᵖ`** of a smooth section `s` of a real vector bundle `E` over a compact
manifold, in the real `Lᵖ` space of `E` with a continuous metric `G` (the sections of
`TauCeti.WithFiberMetric G`). It is represented by `s` (`TauCeti.WithFiberMetric.coeFn_toLp`).
This is the real counterpart of `ContMDiffSection.toLp`. -/
def toLp :
    Cₛ^∞⟮IB; F, E⟯ →ₗ[ℝ] LpSection ℝ F (WithFiberMetric G) p μ where
  toFun s := LpSection.ofCompactlySupported ℝ IB p μ
    ⟨contMDiffSectionEquiv G s, by simp [ContMDiffSection.compactlySupported_eq_top]⟩
  map_add' s t := by
    rw [← map_add]
    congr 1
    exact Subtype.ext (map_add (contMDiffSectionEquiv G) s t)
  map_smul' c s := by
    have h := LpSection.ofCompactlySupported_smul (𝕜 := ℝ) (I := IB) (p := p) (μ := μ) c
      ⟨contMDiffSectionEquiv G s, by simp [ContMDiffSection.compactlySupported_eq_top]⟩
    rw [RCLike.ofReal_real_eq_id, id] at h
    rw [RingHom.id_apply, ← h]
    congr 1
    exact Subtype.ext (map_smul (contMDiffSectionEquiv G) c s)

/-- The class in `Lᵖ` of a smooth section is represented by the section. -/
theorem coeFn_toLp (s : Cₛ^∞⟮IB; F, E⟯) :
    ∀ᵐ x ∂μ, toLp μ p G s x = toWithFiberMetric G x (s x) := by
  filter_upwards [LpSection.coeFn_ofCompactlySupported (𝕜 := ℝ) (p := p) (μ := μ)
    ⟨contMDiffSectionEquiv G s, by simp [ContMDiffSection.compactlySupported_eq_top]⟩] with x hx
  rw [← contMDiffSectionEquiv_apply]
  exact hx

/-- Transport along equal metrics sends the class of a smooth section to its class. -/
@[simp]
theorem lpSectionCongr_toLp [Fact (1 ≤ p)]
    {G G' : ContinuousRiemannianMetric F E} (h : G = G')
    (s : Cₛ^∞⟮IB; F, E⟯) : lpSectionCongr μ p h (toLp μ p G s) = toLp μ p G' s := by
  subst h
  rfl

end TauCeti.WithFiberMetric
