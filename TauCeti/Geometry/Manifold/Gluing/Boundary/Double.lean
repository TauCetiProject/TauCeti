/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Diffeomorph
public import TauCeti.Topology.Constructions.DoubleAlong.Basic
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# The double of a manifold with collared boundary

Let `M` be a `C^k` manifold modelled on the half-space `𝓡∂ (n + 1)`. Its **double** `D(M)` is the
boundary pushout `M ∪_{id} M` of `M` with itself along the identity of `∂M`. A smooth collar
`c : SmoothCollar n k M` of the boundary equips `D(M)` with a `C^k` atlas modelled on `ℝⁿ⁺¹`, so
`D(M)` is a boundaryless `C^k` manifold. The underlying space does not depend on the collar; only
the atlas does. Since `BoundaryDouble` unfolds to a `BoundaryPushout`, the instances for compact,
Hausdorff and second countable pieces apply to the double directly.

## Main definitions

* `TauCeti.BoundaryDouble`: the double `D(M) = M ∪_{id} M`, as a topological space.
* `TauCeti.SmoothCollar.doubleChartedSpace`: the atlas of `D(M)` induced by a collar of `M`.
* `TauCeti.BoundaryDouble.inl`, `TauCeti.BoundaryDouble.inr`: the two inclusions `M → D(M)`.

## Main results

* `TauCeti.SmoothCollar.isManifold_double`: `D(M)` is a boundaryless `C^k` manifold.
* `TauCeti.SmoothCollar.contMDiff_double_inl`, `TauCeti.SmoothCollar.isSmoothEmbedding_double_inl`
  (and the `inr` versions): the inclusions are `C^k`, and smooth embeddings when `1 ≤ k`.
* `TauCeti.BoundaryDouble.homeomorphDoubleAlong`: as a topological space, `D(M)` is the double
  `TauCeti.DoubleAlong ∂M` of `M` along `∂M`, compatibly with the two inclusions.
* `TauCeti.BoundaryDouble.inl_eq_inr_iff`: the two inclusions agree exactly on `∂M`.
* `TauCeti.BoundaryDouble.range_inl_union_range_inr`,
  `TauCeti.BoundaryDouble.range_inl_inter_range_inr`: the two copies of `M` cover `D(M)` and meet
  exactly along `∂M`.
* The double of an empty manifold is empty, by the `IsEmpty` instance of `BoundaryPushout`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.29.
* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, Section 2.
-/

public noncomputable section

open CategoryTheory Limits Set
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

/-- **The double** `D(M) = M ∪_{id} M` of a manifold `M` modelled on `𝓡∂ (n + 1)`: the pushout of
two copies of `M` along the identity of their common boundary `∂M`. -/
abbrev BoundaryDouble (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] : Type u :=
  ↥(BoundaryPushout (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M)))

namespace BoundaryDouble

variable {n : ℕ} {k : ℕ∞ω} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The inclusion of the first copy of `M` into its double. -/
def inl : M → BoundaryDouble n M :=
  pushout.inl (BoundaryPushout.seamInl M) (BoundaryPushout.seamInr (Homeomorph.refl _))

/-- The inclusion of the second copy of `M` into its double. -/
def inr : M → BoundaryDouble n M :=
  pushout.inr (BoundaryPushout.seamInl M) (BoundaryPushout.seamInr (Homeomorph.refl _))

/-- The first inclusion of `M` into its double is the first inclusion of the boundary pushout. -/
theorem inl_eq_pushout_inl :
    inl (n := n) (M := M) =
      pushout.inl (BoundaryPushout.seamInl M) (BoundaryPushout.seamInr (Homeomorph.refl _)) :=
  (rfl)

/-- The second inclusion of `M` into its double is the second inclusion of the boundary
pushout. -/
theorem inr_eq_pushout_inr :
    inr (n := n) (M := M) =
      pushout.inr (BoundaryPushout.seamInl M) (BoundaryPushout.seamInr (Homeomorph.refl _)) :=
  (rfl)

/-- The first inclusion of `M` into its double is a closed embedding. -/
theorem isClosedEmbedding_inl : Topology.IsClosedEmbedding (inl (n := n) (M := M)) := by
  rw [inl_eq_pushout_inl]
  exact BoundaryPushout.isClosedEmbedding_inl _

/-- The second inclusion of `M` into its double is a closed embedding. -/
theorem isClosedEmbedding_inr : Topology.IsClosedEmbedding (inr (n := n) (M := M)) := by
  rw [inr_eq_pushout_inr]
  exact BoundaryPushout.isClosedEmbedding_inr _

/-- The two copies of `M` cover the double. -/
theorem range_inl_union_range_inr :
    range (inl (n := n) (M := M)) ∪ range (inr (n := n) (M := M)) = univ := by
  rw [inl_eq_pushout_inl, inr_eq_pushout_inr]
  exact BoundaryPushout.range_inl_union_range_inr _

/-- The two copies of `M` in the double meet exactly along the image of the boundary `∂M`. -/
theorem range_inl_inter_range_inr :
    range (inl (n := n) (M := M)) ∩ range (inr (n := n) (M := M)) =
      inl '' (𝓡∂ (n + 1)).boundary M := by
  rw [Set.image_eq_range, inl_eq_pushout_inl, inr_eq_pushout_inr]
  exact BoundaryPushout.range_inl_inter_range_inr (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M))

/-- The attaching maps of the double are both the inclusion of `∂M`. -/
private theorem seam_eq :
    BoundaryPushout.seamInl (n := n) M = TopCat.ofHom (ContinuousMap.subtypeVal _) ∧
      BoundaryPushout.seamInr (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M)) =
        TopCat.ofHom (ContinuousMap.subtypeVal _) :=
  ⟨TopCat.hom_ext (ContinuousMap.ext fun _ ↦ BoundaryPushout.seamInl_apply _),
    TopCat.hom_ext (ContinuousMap.ext fun _ ↦ BoundaryPushout.seamInr_apply _ _)⟩

variable (n M) in
/-- The pushout square of the double, with both attaching maps the inclusion of `∂M`. -/
private theorem isPushout_double :
    IsPushout (TopCat.ofHom (ContinuousMap.subtypeVal ((𝓡∂ (n + 1)).boundary M)))
      (TopCat.ofHom (ContinuousMap.subtypeVal ((𝓡∂ (n + 1)).boundary M)))
      (pushout.inl (BoundaryPushout.seamInl M)
        (BoundaryPushout.seamInr (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M))))
      (pushout.inr (BoundaryPushout.seamInl M)
        (BoundaryPushout.seamInr (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M)))) := by
  convert IsPushout.of_hasPushout (BoundaryPushout.seamInl M)
    (BoundaryPushout.seamInr (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M))) using 1
  exacts [(seam_eq (n := n) (M := M)).1.symm, (seam_eq (n := n) (M := M)).2.symm]

variable (n M) in
/-- The double `D(M)` is the topological double of `M` along `∂M`, `TauCeti.DoubleAlong ∂M`,
by a homeomorphism matching the two inclusions. -/
noncomputable def homeomorphDoubleAlong :
    BoundaryDouble n M ≃ₜ DoubleAlong ((𝓡∂ (n + 1)).boundary M) :=
  TopCat.homeoOfIso <| (isPushout_double n M).isoIsPushout _ _ (IsPushout.of_hasPushout _ _)

/-- The homeomorphism `homeomorphDoubleAlong` matches the first inclusions. -/
@[simp]
theorem homeomorphDoubleAlong_inl (x : M) :
    homeomorphDoubleAlong n M (inl x) = DoubleAlong.inl _ x := by
  rw [DoubleAlong.inl_eq_pushout_inl]
  -- `homeomorphDoubleAlong` applies the `hom` of the comparison isomorphism of the two pushout
  -- squares (`TopCat.homeoOfIso`), and `inl` is `pushout.inl`.
  exact ConcreteCategory.congr_hom
    ((isPushout_double n M).inl_isoIsPushout_hom _ _ (IsPushout.of_hasPushout _ _)) x

/-- The homeomorphism `homeomorphDoubleAlong` matches the second inclusions. -/
@[simp]
theorem homeomorphDoubleAlong_inr (x : M) :
    homeomorphDoubleAlong n M (inr x) = DoubleAlong.inr _ x := by
  rw [DoubleAlong.inr_eq_pushout_inr]
  -- As for `homeomorphDoubleAlong_inl`.
  exact ConcreteCategory.congr_hom
    ((isPushout_double n M).inr_isoIsPushout_hom _ _ (IsPushout.of_hasPushout _ _)) x

/-- The inverse of `homeomorphDoubleAlong` matches the first inclusions. -/
@[simp]
theorem homeomorphDoubleAlong_symm_inl (x : M) :
    (homeomorphDoubleAlong n M).symm (DoubleAlong.inl _ x) = inl x := by
  rw [Homeomorph.symm_apply_eq, homeomorphDoubleAlong_inl]

/-- The inverse of `homeomorphDoubleAlong` matches the second inclusions. -/
@[simp]
theorem homeomorphDoubleAlong_symm_inr (x : M) :
    (homeomorphDoubleAlong n M).symm (DoubleAlong.inr _ x) = inr x := by
  rw [Homeomorph.symm_apply_eq, homeomorphDoubleAlong_inr]

/-- A point of the first copy of `M` equals a point of the second copy exactly when the two points
of `M` coincide and lie on the boundary. -/
@[simp]
theorem inl_eq_inr_iff {x y : M} :
    inl (n := n) x = inr y ↔ x = y ∧ x ∈ (𝓡∂ (n + 1)).boundary M := by
  rw [inl_eq_pushout_inl, inr_eq_pushout_inr, BoundaryPushout.inl_eq_inr_iff]
  exact ⟨fun ⟨h, hxy⟩ ↦ ⟨hxy, h⟩, fun ⟨hxy, h⟩ ↦ ⟨h, hxy⟩⟩

/-- The two inclusions of `M` into its double agree on the boundary `∂M`. -/
theorem inl_eq_inr_of_mem_boundary {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    inl (n := n) x = inr x :=
  BoundaryPushout.inl_boundary_eq_inr _ ⟨x, hx⟩

/-- A point of the second copy of `M` equals a point of the first copy exactly when the two points
of `M` coincide and lie on the boundary. -/
@[simp]
theorem inr_eq_inl_iff {x y : M} :
    inr (n := n) x = inl y ↔ x = y ∧ x ∈ (𝓡∂ (n + 1)).boundary M := by
  rw [eq_comm, inl_eq_inr_iff]
  constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

/-- The first inclusion of `M` into its double is injective. -/
@[simp]
theorem inl_inj {x y : M} : inl (n := n) x = inl y ↔ x = y :=
  isClosedEmbedding_inl.injective.eq_iff

/-- The second inclusion of `M` into its double is injective. -/
@[simp]
theorem inr_inj {x y : M} : inr (n := n) x = inr y ↔ x = y :=
  isClosedEmbedding_inr.injective.eq_iff

end BoundaryDouble

namespace SmoothCollar

variable {n : ℕ} {k : ℕ∞ω} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (c : SmoothCollar n k M)

/-- **The atlas of the double** `D(M)`, modelled on `ℝⁿ⁺¹`, induced by a collar `c` of `∂M`: it is
the atlas of the boundary pushout of `M` with itself, glued along the identity with the collar `c`
on both sides. -/
@[instance_reducible]
def doubleChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (BoundaryDouble n M) :=
  BoundaryPushout.chartedSpace c c (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k)

variable [IsManifold (𝓡∂ (n + 1)) k M]

/-- **The double of a manifold with collared boundary is a manifold.** For a `C^k` collar `c` of
`M`, the double `D(M)` is a boundaryless `C^k` manifold modelled on `ℝⁿ⁺¹` for the atlas
`SmoothCollar.doubleChartedSpace c`. -/
theorem isManifold_double :
    letI := c.doubleChartedSpace
    IsManifold (𝓡 (n + 1)) k (BoundaryDouble n M) :=
  BoundaryPushout.isManifold c c (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k)

/-- **The first inclusion `M → D(M)` is `C^k`.** -/
theorem contMDiff_double_inl :
    letI := c.doubleChartedSpace
    ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (BoundaryDouble.inl (n := n) (M := M)) :=
  BoundaryPushout.contMDiff_inl c c (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k)

/-- **The second inclusion `M → D(M)` is `C^k`.** -/
theorem contMDiff_double_inr :
    letI := c.doubleChartedSpace
    ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (BoundaryDouble.inr (n := n) (M := M)) :=
  BoundaryPushout.contMDiff_inr c c (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k)

/-- **The first inclusion `M → D(M)` is a smooth embedding**, for `1 ≤ k`. -/
theorem isSmoothEmbedding_double_inl (hk : 1 ≤ k) :
    letI := c.doubleChartedSpace
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (BoundaryDouble.inl (n := n) (M := M)) :=
  BoundaryPushout.isSmoothEmbedding_inl c c
    (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k) hk

/-- **The second inclusion `M → D(M)` is a smooth embedding**, for `1 ≤ k`. -/
theorem isSmoothEmbedding_double_inr (hk : 1 ≤ k) :
    letI := c.doubleChartedSpace
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (BoundaryDouble.inr (n := n) (M := M)) :=
  BoundaryPushout.isSmoothEmbedding_inr c c
    (Diffeomorph.refl (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) k) hk

end SmoothCollar

end TauCeti
