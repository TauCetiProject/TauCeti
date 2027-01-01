/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
import TauCeti.Geometry.Manifold.Immersion.ModelChange
import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph

/-!
# Horizontal and vertical slices of a product

For boundaryless manifolds `B` and `M` and a point `c ∈ M`, the horizontal slice `b ↦ (b, c)` of
`B × M` is the graph of the constant map at `c`, so it is a `Cⁿ` embedding
(`TauCeti.isSmoothEmbedding_prodMkLeft`). By swapping the factors, for every point `b ∈ B`, the
vertical slice `x ↦ (b, x)` of `B × M` is also a `Cⁿ` embedding
(`TauCeti.isSmoothEmbedding_prodMkRight`). Bundled at infinite order the horizontal slice is
`TauCeti.SmoothEmbedding.prodMkLeft`. Its differential sends `w` to the horizontal vector `(w, 0)`
(`TauCeti.SmoothEmbedding.mfderiv_prodMkLeft_apply`), so an ambient tangent vector is tangent to
the slice exactly when its vertical component vanishes
(`TauCeti.SmoothEmbedding.mem_tangentRange_prodMkLeft_iff`), and two ambient tangent vectors have
the same normal class exactly when their vertical components agree
(`TauCeti.SmoothEmbedding.normalClass_prodMkLeft_eq_iff`). Read in the extended charts at `b` and
`(b, c)`, the slice is `e ↦ (e, φ c)` near the chart centre
(`TauCeti.SmoothEmbedding.writtenInExtChartAt_prodMkLeft_eventuallyEq`).

## Main definitions

* `TauCeti.SmoothEmbedding.prodMkLeft`: the horizontal slice `b ↦ (b, c)` as a smooth embedding.

## Main results

* `TauCeti.isSmoothEmbedding_prodMkLeft`: horizontal slices of a product are `Cⁿ` embeddings.
* `TauCeti.isSmoothEmbedding_prodMkRight`: vertical slices of a product are `Cⁿ` embeddings.
* `TauCeti.SmoothEmbedding.normalClass_prodMkLeft_eq_iff`: normal classes along a slice are
  determined by vertical components.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H H' B M : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 F H'} [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace M] [ChartedSpace H' M]

/-- **Horizontal slices of a product are `Cⁿ` embeddings.** For every point `c`, the slice
`b ↦ (b, c)` of `B × M` is a `Cⁿ` embedding: it is the graph of the constant map at `c`. -/
theorem isSmoothEmbedding_prodMkLeft {n : ℕ∞ω} [IsManifold I n B] [IsManifold I' n M] (c : M) :
    Manifold.IsSmoothEmbedding I (I.prod I') n (fun b : B ↦ (b, c)) :=
  (contMDiff_const (c := c)).isSmoothEmbedding_graph

/-- **Vertical slices of a product are `Cⁿ` embeddings.** For every point `b`, the slice
`x ↦ (b, x)` of `B × M` is a `Cⁿ` embedding: it is the horizontal slice `x ↦ (x, b)` composed
with the factor swap `Diffeomorph.prodComm`. -/
theorem isSmoothEmbedding_prodMkRight {n : ℕ∞ω} [IsManifold I n B] [IsManifold I' n M] (b : B) :
    Manifold.IsSmoothEmbedding I' (I.prod I') n (fun x : M ↦ (b, x)) :=
  isSmoothEmbedding_diffeomorph_comp_of_image_range_eq (ContinuousLinearEquiv.prodComm 𝕜 F E)
    (by
      rw [ModelWithCorners.range_eq_univ, ModelWithCorners.range_eq_univ, image_univ]
      exact (ContinuousLinearEquiv.prodComm 𝕜 F E).surjective.range_eq)
    (Diffeomorph.prodComm I' I M B n) le_rfl
    (isSmoothEmbedding_prodMkLeft (I := I') (I' := I) b)

variable [IsManifold I ∞ B] [IsManifold I' ∞ M]

namespace SmoothEmbedding

variable (I I') in
/-- The **horizontal slice** `b ↦ (b, c)` of `B × M` through `c`, as a smooth embedding. -/
def prodMkLeft (c : M) : SmoothEmbedding I (I.prod I') ∞ B (B × M) where
  toContMDiffMap := ⟨fun b ↦ (b, c), contMDiff_id.prodMk contMDiff_const⟩
  isSmoothEmbedding_toFun := isSmoothEmbedding_prodMkLeft c

/-- The slice through `c` is the map `b ↦ (b, c)`. -/
@[simp]
theorem coe_prodMkLeft (c : M) : ⇑(prodMkLeft I I' (B := B) c) = fun b ↦ (b, c) :=
  (rfl)

/-- The slice through `c` sends `b` to `(b, c)`. -/
theorem prodMkLeft_apply (c : M) (b : B) : prodMkLeft I I' c b = (b, c) :=
  (rfl)

/-- The differential of the slice through `c` sends `w` to the horizontal vector `(w, 0)`. -/
theorem mfderiv_prodMkLeft_apply (c : M) (b : B) (w : TangentSpace I b) :
    mfderiv I (I.prod I') (prodMkLeft I I' c) b w = ((w, 0) : E × F) := by
  rw [coe_prodMkLeft, mfderiv_prod_left]
  -- `rw [ContinuousLinearMap.inl_apply]` fails only because the product tangent space at `(b, c)`
  -- is `TangentSpace I b × TangentSpace I' c` by definition rather than syntactically.
  exact ContinuousLinearMap.inl_apply w

/-- Read in the extended charts at `b` and `(b, c)`, the slice through `c` is `e ↦ (e, φ c)` near
the chart centre, where `φ` is the extended chart of `M` at `c`. -/
theorem writtenInExtChartAt_prodMkLeft_eventuallyEq (c : M) (b : B) :
    writtenInExtChartAt I (I.prod I') b (prodMkLeft I I' c) =ᶠ[𝓝 (extChartAt I b b)]
      fun e ↦ (e, extChartAt I' c c) := by
  filter_upwards [extChartAt_target_mem_nhds (I := I) b] with e he
  simp only [writtenInExtChartAt, Function.comp_apply, coe_prodMkLeft, extChartAt_prod,
    PartialEquiv.prod_coe, (extChartAt I b).right_inv he]

variable (hn : (∞ : ℕ∞ω) ≠ 0)

/-- A tangent vector along the slice through `c` is tangent to the slice exactly when its vertical
component vanishes. -/
theorem mem_tangentRange_prodMkLeft_iff (c : M) (b : B)
    (v : TangentSpace (I.prod I') (prodMkLeft I I' c b)) :
    v ∈ (prodMkLeft I I' c).isImmersion.tangentRange b hn ↔ (v : E × F).2 = 0 := by
  rw [Manifold.IsImmersion.mem_tangentRange_iff]
  constructor
  · rintro ⟨w, rfl⟩
    rw [mfderiv_prodMkLeft_apply]
  · intro h
    exact ⟨(v : E × F).1, (mfderiv_prodMkLeft_apply c b _).trans (Prod.ext rfl h.symm)⟩

/-- Two tangent vectors along the slice through `c` have the same normal class exactly when their
vertical components agree. -/
theorem normalClass_prodMkLeft_eq_iff (c : M) (b : B)
    (v w : TangentSpace (I.prod I') (prodMkLeft I I' c b)) :
    (prodMkLeft I I' c).isImmersion.normalClass b hn v =
        (prodMkLeft I I' c).isImmersion.normalClass b hn w ↔ (v : E × F).2 = (w : E × F).2 := by
  rw [Manifold.IsImmersion.normalClass_eq_iff, mem_tangentRange_prodMkLeft_iff]
  exact sub_eq_zero

end SmoothEmbedding

end TauCeti
