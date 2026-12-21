/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.InducedMetric

/-!
# Smooth Hermitian metrics induced by bundle isomorphisms

Let `E`, `E'` be smooth complex vector bundles over a manifold `B`, the fibres of `E'` being complex
inner product spaces, and `G x : E x ≃L[ℂ] E' x` a bundle isomorphism. The copy
`TauCeti.WithInducedMetric G` of `E`, whose fibres carry the metric `⟪G x u, G x v⟫` induced by `G`
(`TauCeti.Topology.VectorBundle.Riemannian.Induced.Metric`), has the smooth vector-bundle structure
of `E`. This file records that structure and its consequences:

* the copy is a smooth Hermitian bundle as soon as the metric of `E'` is smooth and `G` sends smooth
  sections of `E` to smooth sections of `E'`
  (`TauCeti.WithInducedMetric.isContMDiffRiemannianBundle`);
* the smooth sections of `E` are those of the copy
  (`TauCeti.WithInducedMetric.contMDiffSectionEquiv`), by an identification that preserves
  supports and is a differential operator of order zero over the complex-valued functions, so that
  operators on the sections of `E` act on the sections of the copy;
* over a compact manifold, the isometry `Lᵖ(E, h_G, μ) ≃ₗᵢ Lᵖ(E', μ)` induced by `G`
  (`TauCeti.LpSection.withInducedMetricEquiv`) sends the class of a smooth section `s` of `E` to
  the class of the smooth section `x ↦ G x (s x)` of `E'`
  (`TauCeti.LpSection.withInducedMetricEquiv_toLp`).

For `E = E'` with Hermitian metric `h`, these let an operator `P` on the sections of `E` be realized
in `L²(E, h(G ·, G ·), μ)`, and identify the class of a smooth section there with the class of its
image under `G` in `L²(E, h, μ)`, on which `G P G⁻¹` acts.

The file follows the smooth companion of the Hermitian direct sum
(`TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum`), whose proof that the metric is
smooth, `TauCeti.WithInducedMetric.isContMDiffRiemannianBundle`, adapts. The transport of sections
and its lemmas follow those of `TauCeti.WithFiberMetric`
(`TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric`).

## Main definitions

* `TauCeti.WithInducedMetric.contMDiffSectionEquiv`: the identity of `C^n` sections, from `E` to the
  copy carrying the induced metric.

## Main results

* `TauCeti.WithInducedMetric.isContMDiffRiemannianBundle`: the induced metric is smooth.
* `TauCeti.WithInducedMetric.contMDiffSectionEquiv_mem_differentialOperators`,
  `TauCeti.WithInducedMetric.contMDiffSectionEquiv_symm_mem_differentialOperators`: the
  identification of sections and its inverse are differential operators of order zero.
* `TauCeti.LpSection.withInducedMetricEquiv_toLp`: the isometry of `Lᵖ` sections on classes
  of smooth sections.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace TauCeti

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {E E' : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℂ (E' x)]
  {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [TopologicalSpace (TotalSpace V E)] [TopologicalSpace (TotalSpace V' E')]
  [FiberBundle V E] [FiberBundle V' E'] [VectorBundle ℝ V E] [VectorBundle ℝ V' E']
  (G : ∀ x, E x ≃L[ℂ] E' x) {n : ℕ∞ω}

namespace WithInducedMetric

/-! ### The smooth bundle -/

instance [ContMDiffVectorBundle n V E IB] :
    ContMDiffVectorBundle n V (WithInducedMetric G) IB :=
  inferInstanceAs (ContMDiffVectorBundle n V E IB)

/-- **The induced metric is smooth.** If the real fibre metric `Re ⟪·, ·⟫` of `E'` is smooth and `G`
sends smooth sections of `E` to smooth sections of `E'`, the real fibre metric
`Re ⟪G x ·, G x ·⟫` of the copy carrying the metric induced by `G` is smooth. -/
theorem isContMDiffRiemannianBundle [T2Space B] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
    [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E IB]
    (h' : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E' x)
      IsContMDiffRiemannianBundle IB ∞ V' E')
    (hG : ∀ s : ∀ x, E x, ContMDiff IB (IB.prod 𝓘(ℝ, V)) ∞ (fun x ↦ TotalSpace.mk' V x (s x)) →
      ContMDiff IB (IB.prod 𝓘(ℝ, V')) ∞ fun x ↦ TotalSpace.mk' V' x (G x (s x))) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (WithInducedMetric G x)
    IsContMDiffRiemannianBundle IB ∞ V (WithInducedMetric G) := by
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E' x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (WithInducedMetric G x)
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  -- The metric is smooth once it sends every pair of smooth sections to a smooth function.
  refine ⟨⟨fun x ↦ innerSL ℝ, ?_, fun x v w ↦ rfl⟩⟩
  refine (Manifold.contMDiff_hom_iff _).2 fun s hs ↦
    (Manifold.contMDiff_hom_iff fun x ↦ innerSL ℝ (s x)).2 fun t ht ↦ ?_
  refine Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  have := h'
  refine (ContMDiff.inner_bundle (hG s hs) (hG t ht)).congr fun x ↦ ?_
  rw [innerSL_apply_apply, real_inner_eq_re_inner, real_inner_eq_re_inner, inner_apply,
    toWithInducedMetric_symm_apply, toWithInducedMetric_symm_apply]

/-! ### Sections -/

variable [VectorBundle ℂ V E]

variable (IB n) in
/-- The smooth sections of `E` are the smooth sections of the copy carrying the metric induced by
`G`: the identity of `C^n` sections. -/
def contMDiffSectionEquiv : Cₛ^n⟮IB; V, E⟯ ≃ₗ[ℂ] Cₛ^n⟮IB; V, WithInducedMetric G⟯ :=
  -- The copy has definitionally the same total space, charts and fibre operations as `E`.
  LinearEquiv.refl ℂ Cₛ^n⟮IB; V, E⟯

/-- The transport of a smooth section to the copy evaluates fibrewise by `toWithInducedMetric`. -/
@[simp]
theorem contMDiffSectionEquiv_apply (s : Cₛ^n⟮IB; V, E⟯) (x : B) :
    contMDiffSectionEquiv IB G n s x = toWithInducedMetric G x (s x) :=
  (toWithInducedMetric_apply G x (s x)).symm

/-- The transport of a smooth section back from the copy evaluates fibrewise by the inverse of
`toWithInducedMetric`. -/
@[simp]
theorem contMDiffSectionEquiv_symm_apply (s : Cₛ^n⟮IB; V, WithInducedMetric G⟯) (x : B) :
    (contMDiffSectionEquiv IB G n).symm s x = (toWithInducedMetric G x).symm (s x) :=
  (toWithInducedMetric_symm_apply G x (s x)).symm

/-- Transport of a section to the copy preserves its closed support. -/
@[simp]
theorem tsupport_contMDiffSectionEquiv (s : Cₛ^n⟮IB; V, E⟯) :
    (contMDiffSectionEquiv IB G n s).tsupport = s.tsupport := by
  simp only [ContMDiffSection.tsupport_def, contMDiffSectionEquiv_apply,
    EmbeddingLike.map_ne_zero_iff]

/-- Transport of a section back from the copy preserves its closed support. -/
@[simp]
theorem tsupport_contMDiffSectionEquiv_symm (s : Cₛ^n⟮IB; V, WithInducedMetric G⟯) :
    ((contMDiffSectionEquiv IB G n).symm s).tsupport = s.tsupport := by
  rw [← tsupport_contMDiffSectionEquiv G, LinearEquiv.apply_symm_apply]

-- Both directions are the identity on sections, and the two actions of complex functions coincide
-- definitionally because they use the same pointwise scalar multiplication.
/-- Transport to the copy carrying the metric induced by `G` is a differential operator of order
zero over the complex-valued functions. -/
theorem contMDiffSectionEquiv_mem_differentialOperators :
    (contMDiffSectionEquiv IB G n).toLinearMap ∈
      differentialOperators ℂ C^n⟮IB, B; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^n⟮IB; V, E⟯
        Cₛ^n⟮IB; V, WithInducedMetric G⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun _ _ ↦ rfl

/-- Transport back from the copy carrying the metric induced by `G` is a differential operator of
order zero over the complex-valued functions. -/
theorem contMDiffSectionEquiv_symm_mem_differentialOperators :
    (contMDiffSectionEquiv IB G n).symm.toLinearMap ∈
      differentialOperators ℂ C^n⟮IB, B; 𝓘(ℝ, ℂ), ℂ⟯ Cₛ^n⟮IB; V, WithInducedMetric G⟯
        Cₛ^n⟮IB; V, E⟯ 0 :=
  mem_differentialOperators_zero_iff.2 fun _ _ ↦ rfl

end WithInducedMetric

/-! ### Classes of smooth sections -/

namespace LpSection

open WithInducedMetric

variable [VectorBundle ℂ V E] [VectorBundle ℂ V' E'] [T2Space B] [CompactSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (μ : Measure B) [IsFiniteMeasure μ] [ContinuousFiberNorm V' E']
  [ContinuousFiberNorm V (WithInducedMetric G)] {G}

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

end LpSection

end TauCeti
