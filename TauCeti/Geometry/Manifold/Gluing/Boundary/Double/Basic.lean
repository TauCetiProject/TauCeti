/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Diffeomorph
public import TauCeti.Topology.Constructions.DoubleAlong.Basic
import TauCeti.Geometry.Manifold.RegularValue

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
* `TauCeti.SmoothCollar.doubleReflection`: the reflection of `D(M)`, the `C^k` involution
  exchanging the two copies of `M`.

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
* `TauCeti.SmoothCollar.doubleReflection_inl`, `TauCeti.SmoothCollar.doubleReflection_inr`,
  `TauCeti.SmoothCollar.doubleReflection_doubleReflection`: the reflection exchanges the two
  inclusions and is an involution.
* `TauCeti.SmoothCollar.homeomorphDoubleAlong_doubleReflection`: read in `TauCeti.DoubleAlong ∂M`,
  the reflection is the sheet exchange `TauCeti.DoubleAlong.swap`.
* `TauCeti.SmoothCollar.fixedPoints_doubleReflection`: its fixed points are the seam `∂M`.
* `TauCeti.SmoothCollar.isInvertible_mfderiv_double_inl` (and the `inr` version): for `1 ≤ k`,
  the derivative of each inclusion is invertible, so it identifies the tangent spaces of `M` and of
  `D(M)` along each copy.
* `TauCeti.SmoothCollar.isLocalDiffeomorph_double_inl_interior` (and the `inr` version): on the
  interior of `M`, each inclusion is a `C^k` local diffeomorphism.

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
@[expose, instance_reducible]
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

/-- Exchanging the two copies of the glued double is smooth, for any form `e'` of the inverse of the
identity of `∂M`. -/
private theorem contMDiff_swap_double {e' : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
    ↥((𝓡∂ (n + 1)).boundary M)} (he : e' = (Diffeomorph.refl (𝓡 n) _ k).symm) :
    letI := c.doubleChartedSpace
    letI := BoundaryPushout.chartedSpace c c e'
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (BoundaryPushout.swap (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M)) (e' := e'.toHomeomorph)
        (by subst he; ext; simp)) := by
  subst he
  exact BoundaryPushout.contMDiff_swap c c (Diffeomorph.refl (𝓡 n) _ k)

/-- Exchanging back the two copies of the glued double is smooth, for any form `e'` of the inverse
of the identity of `∂M`. -/
private theorem contMDiff_swap_double_symm {e' : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
    ↥((𝓡∂ (n + 1)).boundary M)} (he : e' = (Diffeomorph.refl (𝓡 n) _ k).symm) :
    letI := c.doubleChartedSpace
    letI := BoundaryPushout.chartedSpace c c e'
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (BoundaryPushout.swap (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M)) (e' := e'.toHomeomorph)
        (by subst he; ext; simp)).symm := by
  subst he
  exact BoundaryPushout.contMDiff_swap_symm c c (Diffeomorph.refl (𝓡 n) _ k)

/-- **The reflection of the double**: the `C^k` involution of `D(M)` exchanging the two copies of
`M`, the diffeomorphism `TauCeti.BoundaryPushout.swapDiffeomorph` of the gluing of `M` to itself
along the identity of `∂M`. -/
def doubleReflection :
    letI := c.doubleChartedSpace
    BoundaryDouble n M ≃ₘ^k⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ BoundaryDouble n M :=
  letI := c.doubleChartedSpace
  { toEquiv := (BoundaryPushout.swap (Homeomorph.refl ↥((𝓡∂ (n + 1)).boundary M))
      (e' := Homeomorph.refl _) Homeomorph.refl_symm.symm).toEquiv
    contMDiff_toFun := contMDiff_swap_double c Diffeomorph.symm_refl.symm
    contMDiff_invFun := contMDiff_swap_double_symm c Diffeomorph.symm_refl.symm }

/-- The reflection sends the first copy of `M` to the second. -/
@[simp]
theorem doubleReflection_inl (x : M) :
    letI := c.doubleChartedSpace
    c.doubleReflection (BoundaryDouble.inl x) = BoundaryDouble.inr x := by
  rw [BoundaryDouble.inl_eq_pushout_inl, BoundaryDouble.inr_eq_pushout_inr]
  exact BoundaryPushout.swap_inl _ _ x

/-- The reflection sends the second copy of `M` to the first. -/
@[simp]
theorem doubleReflection_inr (x : M) :
    letI := c.doubleChartedSpace
    c.doubleReflection (BoundaryDouble.inr x) = BoundaryDouble.inl x := by
  rw [BoundaryDouble.inl_eq_pushout_inl, BoundaryDouble.inr_eq_pushout_inr]
  exact BoundaryPushout.swap_inr _ _ x

/-- Read in the topological double `TauCeti.DoubleAlong ∂M`, the reflection is the sheet exchange
`TauCeti.DoubleAlong.swap`. -/
@[simp]
theorem homeomorphDoubleAlong_doubleReflection (y : BoundaryDouble n M) :
    letI := c.doubleChartedSpace
    BoundaryDouble.homeomorphDoubleAlong n M (c.doubleReflection y) =
      DoubleAlong.swap _ (BoundaryDouble.homeomorphDoubleAlong n M y) := by
  let := c.doubleChartedSpace
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ :=
    (BoundaryDouble.range_inl_union_range_inr (n := n) (M := M)).symm ▸ mem_univ y
  · simp
  · simp

/-- **The reflection is an involution**: applying it twice is the identity. -/
@[simp]
theorem doubleReflection_doubleReflection (y : BoundaryDouble n M) :
    letI := c.doubleChartedSpace
    c.doubleReflection (c.doubleReflection y) = y := by
  let := c.doubleChartedSpace
  refine (BoundaryDouble.homeomorphDoubleAlong n M).injective ?_
  rw [c.homeomorphDoubleAlong_doubleReflection, c.homeomorphDoubleAlong_doubleReflection,
    DoubleAlong.swap_swap]

/-- The inverse of the reflection is the reflection. -/
@[simp]
theorem doubleReflection_symm :
    letI := c.doubleChartedSpace
    c.doubleReflection.symm = c.doubleReflection := by
  let := c.doubleChartedSpace
  ext y
  exact c.doubleReflection.injective
    ((c.doubleReflection.apply_symm_apply y).trans (c.doubleReflection_doubleReflection y).symm)

/-- **The fixed points of the reflection are the seam** `∂M`. -/
theorem fixedPoints_doubleReflection :
    letI := c.doubleChartedSpace
    {y | c.doubleReflection y = y} = BoundaryDouble.inl '' (𝓡∂ (n + 1)).boundary M := by
  let := c.doubleChartedSpace
  let h := BoundaryDouble.homeomorphDoubleAlong n M
  have hρ : {y | c.doubleReflection y = y} =
      h ⁻¹' {z | DoubleAlong.swap ((𝓡∂ (n + 1)).boundary M) z = z} := by
    ext y
    rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, ← c.homeomorphDoubleAlong_doubleReflection,
      h.injective.eq_iff]
  rw [hρ, DoubleAlong.fixed_locus, ← h.image_symm, image_image]
  simp [h]

omit [IsManifold (𝓡∂ (n + 1)) k M] in
/-- The derivative of a smooth embedding `M → D(M)` is invertible at every point, for `1 ≤ k`:
it is injective, and `M` and `D(M)` have the same dimension. -/
private theorem isInvertible_mfderiv_of_isSmoothEmbedding (hk : 1 ≤ k) {f : M → BoundaryDouble n M}
    (hf : letI := c.doubleChartedSpace; Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k f)
    (x : M) :
    letI := c.doubleChartedSpace
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f x).IsInvertible := by
  let := c.doubleChartedSpace
  exact (isRegularPoint_iff_isInvertible_mfderiv rfl).1 <|
    (isRegularPoint_iff_injective_mfderiv rfl).2 <|
      hf.isImmersion.mfderiv_injective (ENat.one_le_iff_ne_zero_withTop.mp hk) x

/-- **The derivative of the first inclusion is invertible**: for `1 ≤ k`, the derivative of
`ι₁ : M → D(M)` is invertible at every point, so it identifies the tangent spaces of `M` and of
`D(M)` along the first copy. -/
theorem isInvertible_mfderiv_double_inl (hk : 1 ≤ k) (x : M) :
    letI := c.doubleChartedSpace
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) (BoundaryDouble.inl (n := n) (M := M)) x).IsInvertible :=
  c.isInvertible_mfderiv_of_isSmoothEmbedding hk (c.isSmoothEmbedding_double_inl hk) x

/-- **The derivative of the second inclusion is invertible**: for `1 ≤ k`, the derivative of
`ι₂ : M → D(M)` is invertible at every point. -/
theorem isInvertible_mfderiv_double_inr (hk : 1 ≤ k) (x : M) :
    letI := c.doubleChartedSpace
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) (BoundaryDouble.inr (n := n) (M := M)) x).IsInvertible :=
  c.isInvertible_mfderiv_of_isSmoothEmbedding hk (c.isSmoothEmbedding_double_inr hk) x

/-- **The first inclusion is a local diffeomorphism on the interior**: restricted to the interior
of `M`, the inclusion `ι₁ : M → D(M)` is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_double_inl_interior :
    letI := c.doubleChartedSpace
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      fun x : (𝓡∂ (n + 1)).interior M ↦ BoundaryDouble.inl (n := n) x.val := by
  let _ := c.doubleChartedSpace
  -- `BoundaryDouble.inl` is the first inclusion of the boundary pushout.
  have e : (fun x : (𝓡∂ (n + 1)).interior M ↦ BoundaryDouble.inl (n := n) x.val) =
      ((𝓡∂ (n + 1)).interior M).domRestrict
        (ConcreteCategory.hom (pushout.inl (BoundaryPushout.seamInl M)
          (BoundaryPushout.seamInr (Homeomorph.refl _)))) :=
    funext fun x ↦ congrFun BoundaryDouble.inl_eq_pushout_inl x.val
  rw [e]
  exact BoundaryPushout.isLocalDiffeomorph_inl_interior c c (Diffeomorph.refl (𝓡 n) _ k)

/-- **The second inclusion is a local diffeomorphism on the interior**: restricted to the interior
of `M`, the inclusion `ι₂ : M → D(M)` is a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_double_inr_interior :
    letI := c.doubleChartedSpace
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      fun x : (𝓡∂ (n + 1)).interior M ↦ BoundaryDouble.inr (n := n) x.val := by
  let _ := c.doubleChartedSpace
  -- `BoundaryDouble.inr` is the second inclusion of the boundary pushout.
  have e : (fun x : (𝓡∂ (n + 1)).interior M ↦ BoundaryDouble.inr (n := n) x.val) =
      ((𝓡∂ (n + 1)).interior M).domRestrict
        (ConcreteCategory.hom (pushout.inr (BoundaryPushout.seamInl M)
          (BoundaryPushout.seamInr (Homeomorph.refl _)))) :=
    funext fun x ↦ congrFun BoundaryDouble.inr_eq_pushout_inr x.val
  rw [e]
  exact BoundaryPushout.isLocalDiffeomorph_inr_interior c c (Diffeomorph.refl (𝓡 n) _ k)

end SmoothCollar

end TauCeti
