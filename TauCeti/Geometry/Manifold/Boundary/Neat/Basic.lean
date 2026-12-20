/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Neat embeddings of manifolds with boundary

Let `S` and `W` be manifolds modelled on the half-spaces `𝓡∂ (k + 1)` and `𝓡∂ (n + 1)`. A map
`f : S → W` is a *neat embedding* (`TauCeti.IsNeatEmbedding k n f`) when it is a smooth embedding of
manifolds with boundary and meets the boundary of `W` exactly in the boundary of `S`:
`f ⁻¹' ∂W = ∂S`. Hirsch calls the images of such embeddings neat submanifolds. Examples are a
compact surface in a four-manifold meeting the boundary exactly along a link, or a tangle in a
three-manifold ending on boundary points; the smooth slice discs `TauCeti.IsSmoothSliceDisc` of
knot theory are defined by the same two conditions. The restriction of a linear isometry to the
closed unit balls, a flat ball in a ball, is a neat embedding
(`LinearIsometry.isNeatEmbedding_unitClosedBallMap`).

Mathlib's immersions are defined by the normal form `u ↦ (u, 0)` in charts of the maximal
atlases, which at a boundary point is a strong condition: a neat embedding is transverse to the
boundary. This is proved in `TauCeti/Geometry/Manifold/Boundary/Neat/Transversality.lean`; the
present file develops the elementary theory.

* A neat embedding sends interior points to interior points and boundary points to boundary
  points, and `f '' ∂S = range f ∩ ∂W`.
* For compact `S` and Hausdorff `W` its image is closed.
* Neat embeddings are stable under reparametrization by diffeomorphisms of the source and under
  transport by diffeomorphisms of the target; a diffeomorphism is a neat embedding.
* A smooth embedding of a manifold without boundary points into the interior of `W` is neat.
* A neat embedding restricts to a smooth embedding `∂S → ∂W` of the boundary manifolds, modelled
  on `ℝᵏ` and `ℝⁿ` (`TauCeti.IsNeatEmbedding.isSmoothEmbedding_restrict_boundary`): the
  restriction is a topological embedding because `f` is one, and its differential is injective
  because the differentials of `f` and of the boundary inclusion are.

## Main definitions

* `TauCeti.IsNeatEmbedding`: neat embeddings of manifolds modelled on half-spaces.

## Main results

* `TauCeti.IsNeatEmbedding.preimage_interior`, `TauCeti.IsNeatEmbedding.image_boundary`: a neat
  embedding preserves interior and boundary points.
* `TauCeti.IsNeatEmbedding.isClosedEmbedding`: a neat embedding of a compact manifold into a
  Hausdorff one is a closed embedding.
* `TauCeti.IsNeatEmbedding.comp_diffeomorph`, `TauCeti.IsNeatEmbedding.diffeomorph_comp`,
  `Diffeomorph.isNeatEmbedding`: closure under diffeomorphisms.
* `Manifold.IsSmoothEmbedding.isNeatEmbedding_of_range_subset_interior`: embeddings of manifolds
  without boundary points into the interior are neat.
* `TauCeti.IsNeatEmbedding.isSmoothEmbedding_restrict_boundary`: the restriction to the
  boundaries is a smooth embedding.
* `LinearIsometry.isNeatEmbedding_unitClosedBallMap`: flat balls are neat.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 1, §4 (neat submanifolds).
-/

public section

open Set Function Topology Manifold
open scoped Manifold ContDiff

namespace TauCeti

variable {k n : ℕ} {S S' W W' : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (k + 1)) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace (k + 1)) S']
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace (n + 1)) W']

variable (k n) in
/-- A **neat embedding** of a manifold `S` modelled on the half-space `𝓡∂ (k + 1)` into a manifold
`W` modelled on `𝓡∂ (n + 1)`: a smooth embedding of manifolds with boundary which meets the
boundary of `W` exactly in the boundary of `S`. -/
structure IsNeatEmbedding (f : S → W) : Prop where
  /-- A neat embedding is a smooth embedding of manifolds with boundary. -/
  isSmoothEmbedding : IsSmoothEmbedding (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) ∞ f
  /-- A neat embedding meets the boundary of the target exactly in the boundary of the source. -/
  preimage_boundary : f ⁻¹' (𝓡∂ (n + 1)).boundary W = (𝓡∂ (k + 1)).boundary S

namespace IsNeatEmbedding

variable {f : S → W}

/-- A neat embedding is a topological embedding. -/
theorem isEmbedding (hf : IsNeatEmbedding k n f) : IsEmbedding f :=
  hf.isSmoothEmbedding.isEmbedding

/-- A neat embedding is injective. -/
theorem injective (hf : IsNeatEmbedding k n f) : Injective f :=
  hf.isEmbedding.injective

/-- A neat embedding is continuous. -/
theorem continuous (hf : IsNeatEmbedding k n f) : Continuous f :=
  hf.isEmbedding.continuous

/-- A neat embedding is smooth. -/
theorem contMDiff (hf : IsNeatEmbedding k n f) : ContMDiff (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) ∞ f :=
  hf.isSmoothEmbedding.contMDiff

/-- A neat embedding is an immersion. -/
theorem isImmersion (hf : IsNeatEmbedding k n f) : IsImmersion (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) ∞ f :=
  hf.isSmoothEmbedding.isImmersion

/-- A neat embedding sends a point to the boundary exactly when the point is a boundary point. -/
theorem mem_boundary_iff (hf : IsNeatEmbedding k n f) {x : S} :
    f x ∈ (𝓡∂ (n + 1)).boundary W ↔ x ∈ (𝓡∂ (k + 1)).boundary S := by
  rw [← mem_preimage, hf.preimage_boundary]

/-- A neat embedding meets the interior of the target exactly in the interior of the source. -/
theorem preimage_interior (hf : IsNeatEmbedding k n f) :
    f ⁻¹' (𝓡∂ (n + 1)).interior W = (𝓡∂ (k + 1)).interior S := by
  rw [← ModelWithCorners.compl_boundary, preimage_compl, hf.preimage_boundary,
    ModelWithCorners.compl_boundary]

/-- A neat embedding sends a point to the interior exactly when the point is an interior point. -/
theorem mem_interior_iff (hf : IsNeatEmbedding k n f) {x : S} :
    f x ∈ (𝓡∂ (n + 1)).interior W ↔ x ∈ (𝓡∂ (k + 1)).interior S := by
  rw [← mem_preimage, hf.preimage_interior]

/-- A neat embedding maps the boundary into the boundary. -/
theorem mapsTo_boundary (hf : IsNeatEmbedding k n f) :
    MapsTo f ((𝓡∂ (k + 1)).boundary S) ((𝓡∂ (n + 1)).boundary W) :=
  fun _ hx ↦ hf.mem_boundary_iff.2 hx

/-- A neat embedding maps the interior into the interior. -/
theorem mapsTo_interior (hf : IsNeatEmbedding k n f) :
    MapsTo f ((𝓡∂ (k + 1)).interior S) ((𝓡∂ (n + 1)).interior W) :=
  fun _ hx ↦ hf.mem_interior_iff.2 hx

/-- The image of the boundary under a neat embedding is the part of its image in the boundary. -/
theorem image_boundary (hf : IsNeatEmbedding k n f) :
    f '' (𝓡∂ (k + 1)).boundary S = range f ∩ (𝓡∂ (n + 1)).boundary W := by
  rw [← hf.preimage_boundary, image_preimage_eq_range_inter]

/-- The image of the interior under a neat embedding is the part of its image in the interior. -/
theorem image_interior (hf : IsNeatEmbedding k n f) :
    f '' (𝓡∂ (k + 1)).interior S = range f ∩ (𝓡∂ (n + 1)).interior W := by
  rw [← hf.preimage_interior, image_preimage_eq_range_inter]

/-- A neat embedding of a compact manifold into a Hausdorff one is a closed embedding. -/
theorem isClosedEmbedding [CompactSpace S] [T2Space W] (hf : IsNeatEmbedding k n f) :
    IsClosedEmbedding f :=
  hf.continuous.isClosedEmbedding hf.injective

/-- A neat embedding of a compact manifold into a Hausdorff one has closed image. -/
theorem isClosed_range [CompactSpace S] [T2Space W] (hf : IsNeatEmbedding k n f) :
    IsClosed (range f) :=
  hf.isClosedEmbedding.isClosed_range

/-! ### Closure under diffeomorphisms -/

/-- Reparametrizing a neat embedding by a diffeomorphism of the source gives a neat embedding. -/
theorem comp_diffeomorph [IsManifold (𝓡∂ (k + 1)) ∞ S'] (hf : IsNeatEmbedding k n f)
    (Φ : S' ≃ₘ⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯ S) : IsNeatEmbedding k n (f ∘ Φ) where
  isSmoothEmbedding := isSmoothEmbedding_comp_diffeomorph Φ hf.isSmoothEmbedding
  preimage_boundary := by
    rw [preimage_comp, hf.preimage_boundary, Φ.preimage_boundary (by simp)]

/-- Transporting a neat embedding by a diffeomorphism of the target gives a neat embedding. -/
theorem diffeomorph_comp [IsManifold (𝓡∂ (n + 1)) ∞ W'] (hf : IsNeatEmbedding k n f)
    (Ψ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W') : IsNeatEmbedding k n (Ψ ∘ f) where
  isSmoothEmbedding := isSmoothEmbedding_diffeomorph_comp hf.isSmoothEmbedding Ψ
  preimage_boundary := by
    rw [preimage_comp, Ψ.preimage_boundary (by simp), hf.preimage_boundary]

end IsNeatEmbedding

/-- Reparametrization by a diffeomorphism of the source neither creates nor destroys a neat
embedding. -/
theorem _root_.Diffeomorph.isNeatEmbedding_comp_diffeomorph_iff
    [IsManifold (𝓡∂ (k + 1)) ∞ S] [IsManifold (𝓡∂ (k + 1)) ∞ S'] {f : S → W}
    (Φ : S' ≃ₘ⟮𝓡∂ (k + 1), 𝓡∂ (k + 1)⟯ S) :
    IsNeatEmbedding k n (f ∘ Φ) ↔ IsNeatEmbedding k n f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_diffeomorph Φ⟩
  convert h.comp_diffeomorph Φ.symm using 1
  funext x
  simp

/-- Transport by a diffeomorphism of the target neither creates nor destroys a neat embedding. -/
theorem _root_.Diffeomorph.isNeatEmbedding_diffeomorph_comp_iff
    [IsManifold (𝓡∂ (n + 1)) ∞ W] [IsManifold (𝓡∂ (n + 1)) ∞ W'] {f : S → W}
    (Ψ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W') :
    IsNeatEmbedding k n (Ψ ∘ f) ↔ IsNeatEmbedding k n f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.diffeomorph_comp Ψ⟩
  convert h.diffeomorph_comp Ψ.symm using 1
  funext x
  simp

/-- A diffeomorphism of manifolds modelled on the same half-space is a neat embedding. -/
theorem _root_.Diffeomorph.isNeatEmbedding [IsManifold (𝓡∂ (n + 1)) ∞ W]
    [IsManifold (𝓡∂ (n + 1)) ∞ W'] (Ψ : W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W') :
    IsNeatEmbedding n n Ψ where
  isSmoothEmbedding := isSmoothEmbedding_diffeomorph Ψ
  preimage_boundary := Ψ.preimage_boundary (by simp)

/-- The identity of a manifold modelled on a half-space is a neat embedding. -/
theorem isNeatEmbedding_id [IsManifold (𝓡∂ (n + 1)) ∞ W] : IsNeatEmbedding n n (id : W → W) where
  isSmoothEmbedding := .id
  preimage_boundary := preimage_id

/-- A smooth embedding of a manifold without boundary points into the interior of a manifold with
boundary is a neat embedding. -/
theorem _root_.Manifold.IsSmoothEmbedding.isNeatEmbedding_of_range_subset_interior
    [BoundarylessManifold (𝓡∂ (k + 1)) S] {f : S → W}
    (hf : IsSmoothEmbedding (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) ∞ f)
    (hrange : range f ⊆ (𝓡∂ (n + 1)).interior W) : IsNeatEmbedding k n f where
  isSmoothEmbedding := hf
  preimage_boundary := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ (k + 1)) (M := S),
      eq_empty_iff_forall_notMem]
    intro x hx
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ (n + 1))).ne_of_mem
      (hrange (mem_range_self x)) hx rfl

/-! ### Restriction to the boundary -/

namespace IsNeatEmbedding

variable {f : S → W}

/-- **The boundary of a neat embedding.** A neat embedding restricts to a smooth embedding of the
boundary manifolds `∂S → ∂W`, modelled on `ℝᵏ` and `ℝⁿ`. -/
theorem isSmoothEmbedding_restrict_boundary [IsManifold (𝓡∂ (k + 1)) ∞ S]
    [IsManifold (𝓡∂ (n + 1)) ∞ W] (hf : IsNeatEmbedding k n f) :
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (hf.mapsTo_boundary.restrict f _ _) := by
  let _ := isManifold_boundary (n := k) (k := ∞) S
  let _ := isManifold_boundary (n := n) (k := ∞) W
  set g := hf.mapsTo_boundary.restrict f _ _
  have hcomp : Subtype.val ∘ g = f ∘ Subtype.val := rfl
  have hg : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ g :=
    contMDiff_iff_comp_subtypeVal_boundary.2 (hcomp ▸ hf.contMDiff.comp_subtypeVal_boundary)
  refine ⟨hg.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_,
    (IsEmbedding.subtypeVal.of_comp_iff).1 (hcomp ▸ hf.isEmbedding.comp IsEmbedding.subtypeVal)⟩
  -- The differential of `val ∘ g = f ∘ val` is injective, as a composite of injective
  -- differentials, so the first factor `dg` is injective.
  have hd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1)) Subtype.val (g x) ∘L
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) g x =
      mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x ∘L
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡∂ (k + 1)) Subtype.val x := by
    rw [← mfderiv_comp x ((contMDiff_subtypeVal_boundary (k := ∞)).mdifferentiableAt
        (by simp)) (hg.mdifferentiableAt (by simp)),
      ← mfderiv_comp x (hf.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtypeVal_boundary (k := ∞)).mdifferentiableAt (by simp)), hcomp]
  have hinj : Injective (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (n + 1)) f x ∘L
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡∂ (k + 1)) Subtype.val x) :=
    (hf.isImmersion.isImmersionAt x |>.mfderiv_injective (by simp)).comp
      ((isImmersion_subtypeVal_boundary (k := ∞) S).isImmersionAt x |>.mfderiv_injective
        (by simp))
  intro v w hvw
  apply hinj
  have hv := congr($hd v)
  have hw := congr($hd w)
  simp only [ContinuousLinearMap.comp_apply] at hv hw ⊢
  exact hv.symm.trans (hvw ▸ hw)

end IsNeatEmbedding

/-! ### Flat balls -/

section ClosedBall

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fact (Module.finrank ℝ F = k + 1)]

/-- **Flat balls are neat.** The restriction of a linear isometry `ι : F → E` to the closed unit
balls is a neat embedding: a point of the smaller ball lies on its boundary sphere exactly when its
image lies on the boundary sphere of the larger ball. For `k = 1` and `n = 3` this is a flat disc
in `D⁴`, meeting `S³` along a great circle. -/
theorem _root_.LinearIsometry.isNeatEmbedding_unitClosedBallMap (ι : F →ₗᵢ[ℝ] E) :
    IsNeatEmbedding k n ι.unitClosedBallMap where
  isSmoothEmbedding := ι.isSmoothEmbedding_unitClosedBallMap
  preimage_boundary := by
    ext x
    simp [boundary_closedBall]

end ClosedBall

end TauCeti
