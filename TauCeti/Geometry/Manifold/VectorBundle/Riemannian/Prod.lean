/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# The orthogonal sum of two smooth Riemannian metrics

Let `E₁` and `E₂` be smooth real vector bundles of finite rank over a manifold `B`, with smooth
Riemannian metrics `g₁` and `g₂`. Their orthogonal sum

`(g₁ ⊕ g₂)((v₁, v₂), (w₁, w₂)) = g₁(v₁, w₁) + g₂(v₂, w₂)`

is a smooth Riemannian metric on the direct sum `E₁ ×ᵇ E₂`
(`Bundle.ContMDiffRiemannianMetric.prod`): it pairs two smooth sections of the sum to the sum of the
pairings of their components, which is smooth. This is the metric for which the two summands are
orthogonal, so that formal adjoints of operators into or out of `E₁ ×ᵇ E₂` are computed
componentwise.

The metric is recorded as data, like the metrics of `Bundle.ContMDiffRiemannianMetric`: the fibres
`E₁ x × E₂ x` keep their own norms, and `TauCeti.WithFiberMetric` installs the sum metric on a copy
of the bundle when an inner product instance is needed.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.prod`: the orthogonal sum of two smooth Riemannian metrics, a
  smooth Riemannian metric on the direct sum.

## Main results

* `Bundle.ContMDiffRiemannianMetric.prod_inner`: the sum metric is the sum of the metrics of the
  components.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B] [IsManifold IB ∞ B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₁ E₂ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℝ (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁] [ContMDiffVectorBundle ∞ F₁ E₁ IB]
  [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] [ContMDiffVectorBundle ∞ F₂ E₂ IB]
  (g₁ : ContMDiffRiemannianMetric IB ∞ F₁ E₁) (g₂ : ContMDiffRiemannianMetric IB ∞ F₂ E₂)

/-- The pointwise bilinear form of the orthogonal sum of `g₁` and `g₂`. -/
private def prodInner (x : B) : (E₁ ×ᵇ E₂) x →L[ℝ] (E₁ ×ᵇ E₂) x →L[ℝ] ℝ :=
  -- The fibres are normable, through the charts of the bundles.
  letI := (VectorBundle.continuousLinearEquivAt ℝ F₁ E₁ x).isNormableSpace
  letI := (VectorBundle.continuousLinearEquivAt ℝ F₂ E₂ x).isNormableSpace
  (g₁.inner x).bilinearComp (.fst ℝ (E₁ x) (E₂ x)) (.fst ℝ (E₁ x) (E₂ x)) +
    (g₂.inner x).bilinearComp (.snd ℝ (E₁ x) (E₂ x)) (.snd ℝ (E₁ x) (E₂ x))

omit [FiniteDimensional ℝ EB] [T2Space B] [IsManifold IB ∞ B] [FiniteDimensional ℝ F₁]
  [FiniteDimensional ℝ F₂] [ContMDiffVectorBundle ∞ F₁ E₁ IB] [ContMDiffVectorBundle ∞ F₂ E₂ IB] in
private theorem prodInner_apply (x : B) (v w : (E₁ ×ᵇ E₂) x) :
    prodInner g₁ g₂ x v w = g₁.inner x v.1 w.1 + g₂.inner x v.2 w.2 :=
  (rfl)

/-- The orthogonal sum of `g₁` and `g₂` pairs two smooth sections to a smooth function, so it is a
smooth bilinear section. -/
private theorem contMDiff_prodInner :
    ContMDiff IB (IB.prod 𝓘(ℝ, (F₁ × F₂) →L[ℝ] (F₁ × F₂) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((F₁ × F₂) →L[ℝ] (F₁ × F₂) →L[ℝ] ℝ)
        (E := fun y ↦ (E₁ ×ᵇ E₂) y →L[ℝ] (E₁ ×ᵇ E₂) y →L[ℝ] ℝ) x (prodInner g₁ g₂ x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦
    (TauCeti.Manifold.contMDiff_hom_iff fun x ↦ prodInner g₁ g₂ x (s x)).2 fun t ht ↦ ?_
  refine Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
  have hs' := fun x ↦ Bundle.contMDiffAt_section_prod_iff.1 (hs x)
  have ht' := fun x ↦ Bundle.contMDiffAt_section_prod_iff.1 (ht x)
  exact ((g₁.contMDiff_inner (fun x ↦ (hs' x).1) fun x ↦ (ht' x).1).add
    (g₂.contMDiff_inner (fun x ↦ (hs' x).2) fun x ↦ (ht' x).2)).congr fun x ↦
      prodInner_apply g₁ g₂ x _ _

/-- **The orthogonal sum of two smooth Riemannian metrics**, the smooth Riemannian metric
`((v₁, v₂), (w₁, w₂)) ↦ g₁(v₁, w₁) + g₂(v₂, w₂)` on the direct sum `E₁ ×ᵇ E₂`. -/
def prod : ContMDiffRiemannianMetric IB ∞ (F₁ × F₂) (E₁ ×ᵇ E₂) :=
  ofPositiveDefiniteSection ⟨prodInner g₁ g₂, contMDiff_prodInner g₁ g₂⟩
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x v w ↦ by
          simp only [ContMDiffSection.coeFn_mk, prodInner_apply, g₁.symm x v.1, g₂.symm x v.2],
        fun x v hv ↦ by
          simp only [ContMDiffSection.coeFn_mk, prodInner_apply]
          rcases eq_or_ne v.1 0 with h₁ | h₁
          · have h₂ : v.2 ≠ 0 := fun h₂ ↦ hv (Prod.ext h₁ h₂)
            simpa [h₁] using g₂.pos x v.2 h₂
          · refine add_pos_of_pos_of_nonneg (g₁.pos x v.1 h₁) ?_
            rcases eq_or_ne v.2 0 with h₂ | h₂
            · simp [h₂]
            · exact (g₂.pos x v.2 h₂).le⟩)

/-- The orthogonal sum of two metrics is the sum of the metrics of the components. -/
@[simp]
theorem prod_inner (x : B) (v w : (E₁ ×ᵇ E₂) x) :
    (g₁.prod g₂).inner x v w = g₁.inner x v.1 w.1 + g₂.inner x v.2 w.2 := by
  rw [prod, ofPositiveDefiniteSection_inner, ContMDiffSection.coeFn_mk, prodInner_apply]

end Bundle.ContMDiffRiemannianMetric
