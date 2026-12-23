/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Cylinder
public import TauCeti.Geometry.Manifold.Boundary.Neat.Collared
import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
import TauCeti.Geometry.Manifold.Immersion.ModelChange

/-!
# Product cylinders are collared neat embeddings

Let `L : S → Y` be a smooth embedding of boundaryless manifolds of dimensions `k` and `n`, for
instance a link in a closed three-manifold. Its *product cylinder* is
`L × id : S × [a, b] → Y × [a, b]`, both cylinders carrying their half-space atlases
`ModelWithCorners.prodIccBandChartedSpace`. It is a neat embedding
(`Manifold.IsSmoothEmbedding.isNeatEmbedding_prodMap_id`): it is the product of two smooth
embeddings, read through the linear identification of the product model `J.prod (𝓡∂ 1)` with the
half-space model `𝓡∂ (n + 1)`, and it sends exactly the two end faces of `S × [a, b]` to the two
end faces of `Y × [a, b]`.

For `[a, b] = [0, 1]` it is collared, with `ε = 1`, for the product collars
`TauCeti.SmoothCollar.prodUnitInterval` of the two cylinders
(`Manifold.IsSmoothEmbedding.isCollaredNeatEmbedding_prodMap_id`), since both collars move only the
interval coordinate and by the same formula. Product cylinders are the identity cobordisms of
links and, more generally, the units for gluing neat pairs along their boundaries.

## Main results

* `Manifold.IsSmoothEmbedding.isNeatEmbedding_prodMap_id`: the product cylinder of a smooth
  embedding is a neat embedding.
* `Manifold.IsSmoothEmbedding.isCollaredNeatEmbedding_prodMap_id`: the product cylinder over
  `[0, 1]` is collared for the product collars.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 1, §4 (neat submanifolds), and Chapter 4, §6 (collars and neat submanifolds).
-/

public section

open Set Function Module TauCeti
open scoped Manifold ContDiff

namespace Manifold.IsSmoothEmbedding

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} [J'.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J' ∞ S]
  {k n : ℕ} {L : S → Y}

/-- **Product cylinders are neat.** For a smooth embedding `L : S → Y` of boundaryless manifolds of
dimensions `k` and `n`, the product cylinder `L × id : S × [a, b] → Y × [a, b]` is a neat embedding
for the half-space atlases of the two cylinders. -/
theorem isNeatEmbedding_prodMap_id (hL : IsSmoothEmbedding J' J ∞ L) (hk : finrank ℝ E' = k)
    (hn : finrank ℝ E = n) (a b : ℝ) [Fact (a < b)] :
    letI := J'.prodIccBandChartedSpace S hk a b
    letI := J.prodIccBandChartedSpace Y hn a b
    IsNeatEmbedding k n (Prod.map L (id : Icc a b → Icc a b)) := by
  -- In the product models, `L × id` is the product of two smooth embeddings.
  have hprod : IsImmersion (J'.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞
      (Prod.map L (id : Icc a b → Icc a b)) :=
    (hL.prodMap (IsSmoothEmbedding.id (I := 𝓡∂ 1) (n := ∞) (M := Icc a b))).isImmersion
  -- The product models are linearly the half-space models.
  obtain ⟨A, hA⟩ := J'.exists_continuousLinearEquiv_image_range_prod hk
  obtain ⟨B, hB⟩ := J.exists_continuousLinearEquiv_image_range_prod hn
  have hA' : A.symm '' range (𝓡∂ (k + 1)) = range (J'.prod (𝓡∂ 1)) := by
    rw [← hA, ← image_comp]
    simp
  let := J'.prodIccBandChartedSpace S hk a b
  let := J.prodIccBandChartedSpace Y hn a b
  have := J'.isManifold_prodIccBand S hk a b (k := ∞)
  have := J.isManifold_prodIccBand Y hn a b (k := ∞)
  refine ⟨⟨isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_,
    hL.isEmbedding.prodMap Topology.IsEmbedding.id⟩, ?_⟩
  · -- Read `L × id` through the identity diffeomorphisms between the product and half-space
    -- atlases of the two cylinders.
    have h := isImmersionAt_diffeomorph_comp_of_image_range_eq B hB
      (J.prodIccBandDiffeomorph Y hn a b (k := ∞)).symm le_rfl
      (isImmersionAt_comp_diffeomorph_of_image_range_eq A.symm hA'
        (J'.prodIccBandDiffeomorph S hk a b (k := ∞)) le_rfl (x := x)
        (by simpa using hprod.isImmersionAt x))
    simpa using h
  · ext x
    simp

/-- **Product cylinders are collared.** For a smooth embedding `L : S → Y` of boundaryless
manifolds, the product cylinder `L × id : S × [0, 1] → Y × [0, 1]` is a collared neat embedding for
the product collars of the two cylinders, with `ε = 1`: both collars move only the interval
coordinate, by `t ↦ t / 2` from the lower face and `t ↦ 1 - t / 2` from the upper one. -/
theorem isCollaredNeatEmbedding_prodMap_id (hL : IsSmoothEmbedding J' J ∞ L)
    (hk : finrank ℝ E' = k) (hn : finrank ℝ E = n) (m m' : WithTop ℕ∞) :
    letI := J'.prodIccBandChartedSpace S hk 0 1
    letI := J.prodIccBandChartedSpace Y hn 0 1
    IsCollaredNeatEmbedding (SmoothCollar.prodUnitInterval J' S hk m)
      (SmoothCollar.prodUnitInterval J Y hn m')
      (Prod.map L (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1)) := by
  let := J'.prodIccBandChartedSpace S hk 0 1
  let := J.prodIccBandChartedSpace Y hn 0 1
  refine ⟨hL.isNeatEmbedding_prodMap_id hk hn 0 1, 1, one_pos, fun x t _ ↦ ?_⟩
  exact Prod.ext (by simp) (Subtype.ext (by simp))

end Manifold.IsSmoothEmbedding
