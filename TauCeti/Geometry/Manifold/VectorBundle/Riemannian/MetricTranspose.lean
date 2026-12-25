/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.IsNormableSpace

/-!
# The metric transpose of a bundle map

Let `V₁` and `V₂` be vector bundles over `M` with `C^n` fibre metrics `g₁` and `g₂`, of finite rank.
The metric transpose of a linear map `A : V₁ x → V₂ x` is the linear map `Aᵗ : V₂ x → V₁ x` with

`g₁(Aᵗ w, v) = g₂(w, A v)`.

It depends linearly on `A` (`Bundle.ContMDiffRiemannianMetric.transpose`), and it is a `C^n` bundle
map `Hom(V₁, V₂) → Hom(V₂, V₁)` (`Bundle.ContMDiffRiemannianMetric.contMDiff_transpose`): it is the
composite of `A ↦ g₂(A ·, ·)`, the exchange of the two arguments and the inverse of the
identification `v ↦ g₁(v, ·)` of `V₁` with its dual.

The metrics are data, so the transpose applies to bundles whose fibres carry another norm, such as
the bundle `Hom(TM, V)` with its Hilbert–Schmidt metric. For the fibre metrics of Riemannian bundles
it is `ContinuousLinearMap.adjoint` on each fibre.

## Main definitions

* `Bundle.ContMDiffRiemannianMetric.transpose`: the metric transpose on a fibre, as a continuous
  linear map `Hom(V₁, V₂) → Hom(V₂, V₁)`.
* `Bundle.ContMDiffRiemannianMetric.transposeSection`: the metric transpose of a `C^n` fibrewise
  bilinear map `U × V₁ → V₂` in its second argument.

## Main results

* `Bundle.ContMDiffRiemannianMetric.inner_transpose_apply`,
  `Bundle.ContMDiffRiemannianMetric.eq_transpose_apply_iff`: its characterization.
* `Bundle.ContMDiffRiemannianMetric.contMDiff_transpose`: it is a `C^n` section of the bundle
  `Hom(Hom(V₁, V₂), Hom(V₂, V₁))`.
* `Bundle.ContMDiffRiemannianMetric.inner_transposeSection_apply`: the characterization of the
  transpose of a bilinear map.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace Bundle.ContMDiffRiemannianMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)]
  [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, AddCommGroup (V₂ x)]
  [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  (g₁ : ContMDiffRiemannianMetric I n F₁ V₁) (g₂ : ContMDiffRiemannianMetric I n F₂ V₂)

omit [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] in
/-- A fibre metric of a bundle of finite rank identifies each fibre with its dual, `v ↦ g(v, ·)`. -/
theorem isInvertible_inner (g : ContMDiffRiemannianMetric I n F₁ V₁) (x : M) :
    (g.inner x).IsInvertible := by
  have := VectorBundle.finiteDimensional ℝ F₁ V₁ x
  have := VectorBundle.isTopologicalAddGroup ℝ F₁ V₁ x
  have := VectorBundle.continuousSMul ℝ F₁ V₁ x
  exact ContinuousLinearMap.isInvertible_of_pos (g.pos x)

/-- The metric transpose of one linear map: the composite of `w ↦ g₂(w, A ·)` with the inverse of
the identification `v ↦ g₁(v, ·)` of the fibre with its dual. -/
private def transposeAux (x : M) (A : V₁ x →L[ℝ] V₂ x) : V₂ x →L[ℝ] V₁ x :=
  have := VectorBundle.isNormableSpace ℝ F₁ V₁ x
  have := VectorBundle.isNormableSpace ℝ F₂ V₂ x
  (g₁.inner x).inverse ∘L (g₂.inner x ∘L A).flip

omit [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] [FiniteDimensional ℝ F₂]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)] in
private theorem inner_transposeAux (x : M) (A : V₁ x →L[ℝ] V₂ x) (w : V₂ x) (v : V₁ x) :
    g₁.inner x (transposeAux g₁ g₂ x A w) v = g₂.inner x w (A v) := by
  have := VectorBundle.isNormableSpace ℝ F₁ V₁ x
  have := VectorBundle.isNormableSpace ℝ F₂ V₂ x
  rw [transposeAux, ContinuousLinearMap.comp_apply, (g₁.isInvertible_inner x).self_apply_inverse,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, g₂.symm]

omit [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)] in
/-- A vector is determined by its inner products. -/
private theorem ext_inner {x : M} {v w : V₁ x} (h : ∀ u, g₁.inner x v u = g₁.inner x w u) :
    v = w :=
  (g₁.isInvertible_inner x).injective (ContinuousLinearMap.ext h)

/-- **The metric transpose.** For fibre metrics `g₁` on `V₁` and `g₂` on `V₂`, the continuous linear
map sending `A : V₁ x → V₂ x` to the map `Aᵗ : V₂ x → V₁ x` with `g₁(Aᵗ w, v) = g₂(w, A v)`
(`Bundle.ContMDiffRiemannianMetric.inner_transpose_apply`). -/
def transpose (x : M) : (V₁ x →L[ℝ] V₂ x) →L[ℝ] V₂ x →L[ℝ] V₁ x :=
  have := VectorBundle.finiteDimensional ℝ F₁ V₁ x
  have := VectorBundle.finiteDimensional ℝ F₂ V₂ x
  have := FiberBundle.t2Space F₂ V₂ x
  LinearMap.toContinuousLinearMap
    { toFun := transposeAux g₁ g₂ x
      map_add' A B := ContinuousLinearMap.ext fun w ↦ ext_inner g₁ fun v ↦ by
        simp [inner_transposeAux]
      map_smul' c A := ContinuousLinearMap.ext fun w ↦ ext_inner g₁ fun v ↦ by
        simp [inner_transposeAux] }

private theorem transpose_apply (x : M) (A : V₁ x →L[ℝ] V₂ x) :
    g₁.transpose g₂ x A = transposeAux g₁ g₂ x A :=
  (rfl)

/-- The characterization of the metric transpose: `g₁(Aᵗ w, v) = g₂(w, A v)`. -/
@[simp]
theorem inner_transpose_apply (x : M) (A : V₁ x →L[ℝ] V₂ x) (w : V₂ x) (v : V₁ x) :
    g₁.inner x (g₁.transpose g₂ x A w) v = g₂.inner x w (A v) := by
  rw [transpose_apply, inner_transposeAux]

/-- The vector `Aᵗ w` is the only one whose inner products are those of `w` with `A v`. -/
theorem eq_transpose_apply_iff {x : M} {A : V₁ x →L[ℝ] V₂ x} {w : V₂ x} {u : V₁ x} :
    u = g₁.transpose g₂ x A w ↔ ∀ v, g₁.inner x u v = g₂.inner x w (A v) :=
  ⟨fun h v ↦ by rw [h, inner_transpose_apply], fun h ↦ ext_inner g₁ fun v ↦ by
    rw [h, inner_transpose_apply]⟩

omit [FiniteDimensional ℝ F₁] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul ℝ (V₁ x)] in
private theorem contMDiff_flip_inner_comp_proj [∀ x, IsNormableSpace ℝ (V₁ x)]
    [∀ x, IsNormableSpace ℝ (V₂ x)] :
    ContMDiff (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) (I.prod 𝓘(ℝ, F₂ →L[ℝ] F₁ →L[ℝ] ℝ)) n
      (fun p : TotalSpace (F₁ →L[ℝ] F₂) (fun x ↦ V₁ x →L[ℝ] V₂ x) ↦
        TotalSpace.mk' (F₂ →L[ℝ] F₁ →L[ℝ] ℝ) (E := fun x ↦ V₂ x →L[ℝ] V₁ x →L[ℝ] ℝ) p.proj
          (g₂.inner p.proj ∘L p.snd).flip) :=
  -- The composition `A ↦ g₂(A ·, ·)` is smooth on the total space, and so is the flip.
  (TauCeti.contMDiff_clm_bundle_postcomp (E₂ := fun x ↦ V₂ x →L[ℝ] ℝ) (W := V₁) g₂.inner
    ((TauCeti.contMDiff_hom_bundle_iff (E₂ := fun x ↦ V₂ x →L[ℝ] ℝ) g₂.inner).1
      g₂.contMDiff)).clm_bundle_flip (V₃ := Bundle.Trivial M ℝ)

private theorem contMDiff_transposeAux :
    ContMDiff (I.prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) (I.prod 𝓘(ℝ, F₂ →L[ℝ] F₁)) n
      (fun p : TotalSpace (F₁ →L[ℝ] F₂) (fun x ↦ V₁ x →L[ℝ] V₂ x) ↦
        TotalSpace.mk' (F₂ →L[ℝ] F₁) (E := fun x ↦ V₂ x →L[ℝ] V₁ x) p.proj
          (transposeAux g₁ g₂ p.proj p.snd)) := by
  have := VectorBundle.isNormableSpace ℝ F₁ V₁
  have := VectorBundle.isNormableSpace ℝ F₂ V₂
  have hproj := contMDiff_proj (n := n) (IB := I) (F := F₁ →L[ℝ] F₂) (fun x ↦ V₁ x →L[ℝ] V₂ x)
  have hinv := g₁.contMDiff.clm_bundle_inverse (F₂ := F₁ →L[ℝ] ℝ)
    (E₂ := fun x ↦ V₁ x →L[ℝ] ℝ) g₁.isInvertible_inner
  exact ContMDiff.clm_bundle_comp (F₁ := F₂) (F₂ := F₁ →L[ℝ] ℝ) (F₃ := F₁) (V₁ := V₂)
    (V₂ := fun x ↦ V₁ x →L[ℝ] ℝ) (V₃ := V₁) (hinv.comp hproj) (contMDiff_flip_inner_comp_proj g₂)

/-- **The metric transpose is a `C^n` bundle map** `Hom(V₁, V₂) → Hom(V₂, V₁)`, for `C^n` fibre
metrics. -/
theorem contMDiff_transpose :
    ContMDiff I (I.prod 𝓘(ℝ, (F₁ →L[ℝ] F₂) →L[ℝ] F₂ →L[ℝ] F₁)) n
      (fun x ↦ TotalSpace.mk' ((F₁ →L[ℝ] F₂) →L[ℝ] F₂ →L[ℝ] F₁)
        (E := fun x ↦ (V₁ x →L[ℝ] V₂ x) →L[ℝ] V₂ x →L[ℝ] V₁ x) x (g₁.transpose g₂ x)) := by
  refine (TauCeti.contMDiff_hom_bundle_iff (E₁ := fun x ↦ V₁ x →L[ℝ] V₂ x)
    (E₂ := fun x ↦ V₂ x →L[ℝ] V₁ x) (g₁.transpose g₂)).2 ?_
  simpa only [transpose_apply] using contMDiff_transposeAux g₁ g₂

section Bilinear

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
  [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [FiberBundle K U] [VectorBundle ℝ K U]

/-- The metric transpose of a `C^n` fibrewise bilinear map `Q : U × V₁ → V₂` in its second argument,
the `C^n` bilinear map `Qᵗ : U × V₂ → V₁` with `g₁(Qᵗ(a, w), v) = g₂(w, Q(a, v))`. -/
def transposeSection (Q : Cₛ^n⟮I; K →L[ℝ] F₁ →L[ℝ] F₂, fun x ↦ U x →L[ℝ] V₁ x →L[ℝ] V₂ x⟯) :
    Cₛ^n⟮I; K →L[ℝ] F₂ →L[ℝ] F₁, fun x ↦ U x →L[ℝ] V₂ x →L[ℝ] V₁ x⟯ :=
  ContMDiffSection.clmComp (V₂ := fun x ↦ V₁ x →L[ℝ] V₂ x) (V₃ := fun x ↦ V₂ x →L[ℝ] V₁ x)
    ⟨g₁.transpose g₂, g₁.contMDiff_transpose g₂⟩ Q

/-- The characterization of the metric transpose of a bilinear map. -/
@[simp]
theorem inner_transposeSection_apply
    (Q : Cₛ^n⟮I; K →L[ℝ] F₁ →L[ℝ] F₂, fun x ↦ U x →L[ℝ] V₁ x →L[ℝ] V₂ x⟯) (x : M) (a : U x)
    (w : V₂ x) (v : V₁ x) :
    g₁.inner x (g₁.transposeSection g₂ Q x a w) v = g₂.inner x w (Q x a v) := by
  rw [transposeSection, ContMDiffSection.clmComp_apply]
  exact g₁.inner_transpose_apply g₂ x (Q x a) w v

end Bilinear

end Bundle.ContMDiffRiemannianMetric
