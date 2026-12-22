/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Pushout
public import TauCeti.Geometry.Manifold.Gluing.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.Boundary.Collar.Basic
import TauCeti.Geometry.Manifold.Boundary.Collar.HalfOpenCylinder
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.EuclideanSpace

/-!
# Gluing two manifolds with boundary along their boundaries

Let `M` and `N` be `C^k` manifolds modelled on the half-space `𝓡∂ (n + 1)`, with smooth collars
`c` of `M` and `d` of `N`, and let `e : ∂M ≃ ∂N` be a `C^k` diffeomorphism of their boundaries.
The topological gluing `M ∪_e N` is `TauCeti.BoundaryPushout e`, the pushout of the two boundary
inclusions. This file makes it a boundaryless `C^k` manifold modelled on `ℝⁿ⁺¹`.

The atlas is `TauCeti.chartedSpaceOfIsOpenEmbedding` for the cover of `M ∪_e N` by three open
pieces: the interiors of `M` and `N`, each a boundaryless manifold, and the open cylinder
`∂M × (-1, 1)` around the seam. The cylinder embeds through the seam collar
`TauCeti.BoundaryPushout.seamCollar`, which is `c (x, t)` at depths `t ≥ 0` and `d (e x, -t)` at
depths `t ≤ 0`; it is the signed collar `TauCeti.SmoothCollar.glueHomeomorph` with its depth
interval read as an open subset of `ℝ`, so that the cylinder is a product manifold. Its charts are
moved from `ℝⁿ × ℝ` to `ℝⁿ⁺¹` along the linear isomorphism that puts the depth first. The
transitions between the cylinder and the interiors are the collars themselves away from depth
zero, which are local diffeomorphisms, and the two interiors do not meet. So the glued atlas is a
`C^k` manifold (`TauCeti.BoundaryPushout.isManifold`) in which the inclusions of both interiors
and the seam collar are `C^k` local diffeomorphisms, and these three properties determine its
maximal atlas (`TauCeti.BoundaryPushout.maximalAtlas_chartedSpace_eq`). The inclusions of `M` and
`N` themselves are `C^k`: near the boundary they are the seam collar composed with the inverses of
the collars.

For `1 ≤ k` the inclusion of `M` is moreover a smooth embedding
(`TauCeti.BoundaryPushout.isSmoothEmbedding_inl`). It is a closed topological embedding, and an
immersion: at an interior point of `M` its differential is injective, and at a boundary point it is
read through the collar of `M`. Composed with the collar, it is the inclusion of `∂M × [0, 1)` into
the cylinder `∂M × (-1, 1)` followed by the seam collar. With both products charted in `ℝⁿ⁺¹`, the
depth put first, that inclusion is the identity of the half-space in coordinates, so an immersion.

## Main definitions

* `TauCeti.BoundaryPushout.signedDepth`: the open interval `(-1, 1)` of signed depths.
* `TauCeti.BoundaryPushout.seamCollar`: the open embedding of the cylinder `∂M × (-1, 1)` around
  the seam.
* `TauCeti.BoundaryPushout.chartedSpace`: the atlas of `M ∪_e N`, modelled on `ℝⁿ⁺¹`.

## Main results

* `TauCeti.BoundaryPushout.seamCollar_of_nonneg`, `TauCeti.BoundaryPushout.seamCollar_of_nonpos`:
  the seam collar is the collar of `M` at nonnegative depths and the collar of `N` at nonpositive
  ones.
* `TauCeti.BoundaryPushout.range_seamCollar`: the image of the seam collar is the seam
  neighbourhood `TauCeti.SmoothCollar.opensGlue`.
* `TauCeti.BoundaryPushout.isManifold`: the glued space is a boundaryless `C^k` manifold.
* `TauCeti.BoundaryPushout.isLocalDiffeomorph_inl_interior`,
  `TauCeti.BoundaryPushout.isLocalDiffeomorph_inr_interior`: the interiors of `M` and `N` are
  included by `C^k` local diffeomorphisms.
* `TauCeti.BoundaryPushout.isLocalDiffeomorph_seamCollar`: the seam collar is a `C^k` local
  diffeomorphism from the product manifold `∂M × (-1, 1)`.
* `TauCeti.BoundaryPushout.maximalAtlas_chartedSpace_eq`: these local diffeomorphisms determine the
  smooth structure of `M ∪_e N`.
* `TauCeti.BoundaryPushout.contMDiff_iff`: a map out of `M ∪_e N` is `C^k` exactly when it is
  `C^k` on the two interiors and along the seam collar.
* `TauCeti.BoundaryPushout.contMDiff_inl`, `TauCeti.BoundaryPushout.contMDiff_inr`: the inclusions
  of `M` and `N` into `M ∪_e N` are `C^k`.
* `TauCeti.BoundaryPushout.isSmoothEmbedding_inl`: for `1 ≤ k`, the inclusion of `M` into
  `M ∪_e N` is a smooth embedding.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, Theorem 2.1.
* J. M. Lee, *Introduction to Smooth Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.29.
-/

public noncomputable section

open CategoryTheory Limits Function Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

namespace BoundaryPushout

/-- The open interval `(-1, 1)` of signed depths across the seam, as an open subset of `ℝ`. -/
def signedDepth : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

/-- A signed depth is a real number in `(-1, 1)`. -/
@[simp]
theorem mem_signedDepth {t : ℝ} : t ∈ signedDepth ↔ t ∈ Ioo (-1 : ℝ) 1 := Iff.rfl

/-- A signed depth is larger than `-1`. -/
theorem neg_one_lt_signedDepth (t : signedDepth) : -1 < (t : ℝ) :=
  (mem_signedDepth.1 t.property).1

/-- A signed depth is smaller than `1`. -/
theorem signedDepth_lt_one (t : signedDepth) : (t : ℝ) < 1 :=
  (mem_signedDepth.1 t.property).2

/-- The opposite of a signed depth is a signed depth. -/
theorem neg_mem_signedDepth (t : signedDepth) : -(t : ℝ) ∈ signedDepth :=
  mem_signedDepth.2 ⟨by linarith [signedDepth_lt_one t], by linarith [neg_one_lt_signedDepth t]⟩

variable {n : ℕ} {k : ℕ∞ω} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  (c : SmoothCollar n k M) (d : SmoothCollar n k N)
  (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N))

/-! ### The seam collar -/

/-- The cylinder `∂M × (-1, 1)` around the seam of `M ∪_e N`: the point `(x, t)` is `c (x, t)` for
`t ≥ 0` and `d (e x, -t)` for `t ≤ 0`. This is `TauCeti.SmoothCollar.glueHomeomorph` with its
depth interval read as the open subset `signedDepth` of `ℝ`. -/
def seamCollar (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :
    BoundaryPushout e.toHomeomorph :=
  SmoothCollar.glueHomeomorph c d e.toHomeomorph (p.1, ⟨p.2, mem_signedDepth.1 p.2.property⟩)

/-- The seam collar is the signed collar `TauCeti.SmoothCollar.glueHomeomorph`, read at the signed
depth in `(-1, 1)`. -/
theorem seamCollar_apply (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :
    seamCollar c d e p =
      SmoothCollar.glueHomeomorph c d e.toHomeomorph (p.1, ⟨p.2, mem_signedDepth.1 p.2.property⟩) :=
  (rfl)

/-- At nonnegative depth, the seam collar is the collar of `M`. -/
theorem seamCollar_of_nonneg (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth)
    (hp : 0 ≤ (p.2 : ℝ)) :
    seamCollar c d e p = pushout.inl (seamInl M) (seamInr e.toHomeomorph)
      (c (p.1, (homeomorphNormalIioOpens 1).symm ⟨p.2, hp, signedDepth_lt_one p.2⟩)) := by
  have hq : ((p.1, ⟨p.2, mem_signedDepth.1 p.2.property⟩) :
      ↥((𝓡∂ (n + 1)).boundary M) × Ioo (-1 : ℝ) 1) =
      IsCollar.signedInl (p.1, ⟨p.2, hp, signedDepth_lt_one p.2⟩) :=
    Prod.ext (by rw [IsCollar.signedInl_fst])
      (Subtype.ext (by rw [IsCollar.coe_signedInl_snd]))
  rw [seamCollar_apply, hq, SmoothCollar.coe_glueHomeomorph_signedInl]

/-- At nonpositive depth, the seam collar is the collar of `N` over the identified boundary
point, at the opposite depth. -/
theorem seamCollar_of_nonpos (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth)
    (hp : (p.2 : ℝ) ≤ 0) :
    seamCollar c d e p = pushout.inr (seamInl M) (seamInr e.toHomeomorph)
      (d (e p.1, (homeomorphNormalIioOpens 1).symm
        ⟨-(p.2 : ℝ), neg_nonneg.2 hp, by linarith [neg_one_lt_signedDepth p.2]⟩)) := by
  have hq : ((p.1, ⟨p.2, mem_signedDepth.1 p.2.property⟩) :
      ↥((𝓡∂ (n + 1)).boundary M) × Ioo (-1 : ℝ) 1) =
      IsCollar.signedInr
        (p.1, ⟨-(p.2 : ℝ), neg_nonneg.2 hp, by linarith [neg_one_lt_signedDepth p.2]⟩) :=
    Prod.ext (by rw [IsCollar.signedInr_fst])
      (Subtype.ext (by rw [IsCollar.coe_signedInr_snd, neg_neg]))
  rw [seamCollar_apply, hq, SmoothCollar.coe_glueHomeomorph_signedInr]
  -- The two sides differ only in the proofs that the depths lie in `[0, 1)`.
  rfl

/-- The seam collar is an open embedding. -/
theorem isOpenEmbedding_seamCollar : IsOpenEmbedding (seamCollar c d e) := by
  have h : IsOpenEmbedding fun p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth ↦
      ((p.1, ⟨p.2, mem_signedDepth.1 p.2.property⟩) :
        ↥((𝓡∂ (n + 1)).boundary M) × Ioo (-1 : ℝ) 1) :=
    ((Homeomorph.refl _).prodCongr
      (Homeomorph.setCongr (Set.ext fun _ ↦ mem_signedDepth))).isOpenEmbedding
  exact (SmoothCollar.opensGlue c d e.toHomeomorph).isOpen.isOpenEmbedding_subtypeVal.comp
    ((SmoothCollar.glueHomeomorph c d e.toHomeomorph).isOpenEmbedding.comp h)

/-- The image of the seam collar is the seam neighbourhood `SmoothCollar.opensGlue`. -/
theorem range_seamCollar :
    range (seamCollar c d e) = SmoothCollar.opensGlue c d e.toHomeomorph := by
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨p, rfl⟩
    rw [seamCollar_apply]
    exact Subtype.property _
  · obtain ⟨q, hq⟩ := (SmoothCollar.glueHomeomorph c d e.toHomeomorph).surjective ⟨z, hz⟩
    exact ⟨(q.1, ⟨q.2, mem_signedDepth.2 q.2.property⟩), by
      rw [seamCollar_apply]; exact congrArg Subtype.val hq⟩

/-- The seam collar covers every point of the seam neighbourhood `SmoothCollar.opensGlue`. -/
theorem exists_seamCollar_eq {z : BoundaryPushout e.toHomeomorph}
    (hz : z ∈ SmoothCollar.opensGlue c d e.toHomeomorph) : ∃ p, seamCollar c d e p = z :=
  (range_seamCollar c d e).ge hz

/-! ### Depths read in the collar parameter -/

/-- The depth `max t 0` of a signed depth, in the collar parameter `[0, 1)`. -/
def depthPos (t : signedDepth) : normalIioOpens 1 :=
  ⟨normalRay t, by
    rw [mem_normalIioOpens, normalRay_coe_apply]
    exact max_lt (signedDepth_lt_one t) one_pos⟩

/-- The depth `max (-t) 0` of a signed depth, in the collar parameter `[0, 1)`. -/
def depthNeg (t : signedDepth) : normalIioOpens 1 :=
  ⟨normalRay (-t), by
    rw [mem_normalIioOpens, normalRay_coe_apply]
    exact max_lt (by linarith [neg_one_lt_signedDepth t]) one_pos⟩

/-- `depthPos t` is the normal ray at `t`. -/
@[simp]
theorem coe_depthPos (t : signedDepth) : (depthPos t : EuclideanHalfSpace 1) = normalRay t :=
  (rfl)

/-- `depthNeg t` is the normal ray at `-t`. -/
@[simp]
theorem coe_depthNeg (t : signedDepth) : (depthNeg t : EuclideanHalfSpace 1) = normalRay (-t) :=
  (rfl)

private theorem continuous_depthPos : Continuous depthPos :=
  (continuous_normalRay.comp continuous_subtypeVal).subtype_mk _

private theorem continuous_depthNeg : Continuous depthNeg :=
  (continuous_normalRay.comp continuous_subtypeVal.neg).subtype_mk _

/-- At a positive signed depth, `depthPos` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_depthPos {t : signedDepth} (ht : 0 < (t : ℝ)) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) k depthPos t := by
  have h : IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) k (Subtype.val ∘ depthPos) t :=
    (isLocalDiffeomorph_subtype_val t).comp (hg := isLocalDiffeomorphAt_normalRay ht)
  exact h.of_comp_left (isLocalDiffeomorph_subtype_val _) continuous_depthPos.continuousAt

/-- At a negative signed depth, `depthNeg` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_depthNeg {t : signedDepth} (ht : (t : ℝ) < 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) k depthNeg t := by
  have hneg : IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) k (fun s : signedDepth ↦ -(s : ℝ)) t :=
    ((isLocalDiffeomorph_subtype_val t).comp
      (hg := ((ContinuousLinearEquiv.neg ℝ).toContDiffDiffeomorph k).isLocalDiffeomorph _)
      ).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)
  have h : IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) k (Subtype.val ∘ depthNeg) t :=
    hneg.comp (hg := isLocalDiffeomorphAt_normalRay (neg_pos.2 ht))
  exact h.of_comp_left (isLocalDiffeomorph_subtype_val _) continuous_depthNeg.continuousAt

/-- At nonnegative depth, `depthPos` is the interval reading of the depth. -/
private theorem depthPos_eq (t : signedDepth) (ht : 0 ≤ (t : ℝ)) :
    depthPos t = (homeomorphNormalIioOpens 1).symm ⟨t, ht, signedDepth_lt_one t⟩ :=
  Subtype.ext (by rw [coe_homeomorphNormalIioOpens_symm]; rfl)

/-- At nonpositive depth, `depthNeg` is the interval reading of the opposite depth. -/
private theorem depthNeg_eq (t : signedDepth) (ht : (t : ℝ) ≤ 0) :
    depthNeg t = (homeomorphNormalIioOpens 1).symm
      ⟨-(t : ℝ), neg_nonneg.2 ht, by linarith [neg_one_lt_signedDepth t]⟩ :=
  Subtype.ext (by rw [coe_homeomorphNormalIioOpens_symm]; rfl)

/-! ### The two collars read on the cylinder -/

/-- The collar of `M` read on the cylinder, through the depth `max t 0`. -/
private def leftCollar (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth) : M :=
  c (p.1, depthPos p.2)

/-- The collar of `N` read on the cylinder, through `e` and the depth `max (-t) 0`. -/
private def rightCollar (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth) : N :=
  d (e p.1, depthNeg p.2)

private theorem isLocalDiffeomorphAt_leftCollar {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hp : 0 < (p.2 : ℝ)) :
    IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ)) (𝓡∂ (n + 1)) k (leftCollar c) p :=
  (((Diffeomorph.refl (𝓡 n) _ k).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorphAt_depthPos hp)).comp (hg := c.isLocalDiffeomorph _)

private theorem isLocalDiffeomorphAt_rightCollar {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hp : (p.2 : ℝ) < 0) :
    IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ)) (𝓡∂ (n + 1)) k (rightCollar d e) p :=
  ((e.isLocalDiffeomorph p.1).prodMap (isLocalDiffeomorphAt_depthNeg hp)).comp
    (hg := d.isLocalDiffeomorph _)

/-- At nonnegative depth, the seam collar is the collar of `M` at the depth `depthPos`. -/
theorem seamCollar_eq_inl_depthPos {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hp : 0 ≤ (p.2 : ℝ)) :
    seamCollar c d e p =
      pushout.inl (seamInl M) (seamInr e.toHomeomorph) (c (p.1, depthPos p.2)) := by
  rw [seamCollar_of_nonneg c d e p hp, depthPos_eq p.2 hp]

/-- At nonpositive depth, the seam collar is the collar of `N` over the identified boundary point,
at the depth `depthNeg`. -/
theorem seamCollar_eq_inr_depthNeg {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hp : (p.2 : ℝ) ≤ 0) :
    seamCollar c d e p =
      pushout.inr (seamInl M) (seamInr e.toHomeomorph) (d (e p.1, depthNeg p.2)) := by
  rw [seamCollar_of_nonpos c d e p hp, depthNeg_eq p.2 hp]

/-- At positive depth, the collar of `M` lands in the interior of `M`. -/
theorem apply_depthPos_mem_interior {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hp : 0 < (p.2 : ℝ)) : c (p.1, depthPos p.2) ∈ (𝓡∂ (n + 1)).interior M := by
  rw [c.apply_mem_interior_iff]
  simpa only [depthPos, normalRay_coe_apply, max_eq_left hp.le] using hp.ne'

/-- At negative depth, the collar of `N` over the identified boundary point lands in the
interior of `N`. -/
theorem apply_depthNeg_mem_interior {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hp : (p.2 : ℝ) < 0) : d (e p.1, depthNeg p.2) ∈ (𝓡∂ (n + 1)).interior N := by
  rw [d.apply_mem_interior_iff]
  simpa only [depthNeg, normalRay_coe_apply, max_eq_left (neg_nonneg.2 hp.le)] using
    (neg_pos.2 hp).ne'

/-- A point of the cylinder sent into the interior of `M` has positive depth. -/
theorem pos_of_seamCollar_eq_inl {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    {x : (𝓡∂ (n + 1)).interior M}
    (h : seamCollar c d e p = pushout.inl (seamInl M) (seamInr e.toHomeomorph) x) :
    0 < (p.2 : ℝ) := by
  by_contra hp
  rw [seamCollar_eq_inr_depthNeg c d e (not_lt.1 hp)] at h
  have hx : pushout.inl (seamInl M) (seamInr e.toHomeomorph) (x : M) ∈
      (range (pushout.inr (seamInl M) (seamInr e.toHomeomorph)))ᶜ := by
    rw [← image_inl_interior]
    exact mem_image_of_mem _ x.property
  exact hx ⟨_, h⟩

/-- A point of the cylinder sent into the interior of `N` has negative depth. -/
theorem neg_of_seamCollar_eq_inr {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    {y : (𝓡∂ (n + 1)).interior N}
    (h : seamCollar c d e p = pushout.inr (seamInl M) (seamInr e.toHomeomorph) y) :
    (p.2 : ℝ) < 0 := by
  by_contra hp
  rw [seamCollar_eq_inl_depthPos c d e (not_lt.1 hp)] at h
  have hy : pushout.inr (seamInl M) (seamInr e.toHomeomorph) (y : N) ∈
      (range (pushout.inl (seamInl M) (seamInr e.toHomeomorph)))ᶜ := by
    rw [← image_inr_interior]
    exact mem_image_of_mem _ y.property
  exact hy ⟨_, h⟩

/-! ### The cylinder as a manifold modelled on `ℝⁿ⁺¹` -/

/-- `EuclideanSpace.swapConsDiffeomorph` as a `C^k` diffeomorphism whose underlying equivalence does
not depend on `k`, so that the charts below serve every `k`. -/
private def cylinderModelDiffeomorph (n : ℕ) (k : ℕ∞ω) :
    ModelProd (EuclideanSpace ℝ (Fin n)) ℝ ≃ₘ^k⟮(𝓡 n).prod 𝓘(ℝ), 𝓡 (n + 1)⟯
      EuclideanSpace ℝ (Fin (n + 1)) where
  toEquiv := (EuclideanSpace.swapConsDiffeomorph n ⊤).toEquiv
  contMDiff_toFun := (EuclideanSpace.swapConsDiffeomorph n k).contMDiff.congr fun _ ↦ by simp
  contMDiff_invFun := (EuclideanSpace.swapConsDiffeomorph n k).symm.contMDiff.congr fun _ ↦ by
    simp

private theorem cylinderModelDiffeomorph_apply (n : ℕ) (k : ℕ∞ω)
    (z : ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) :
    cylinderModelDiffeomorph n k z = EuclideanSpace.swapConsDiffeomorph n ⊤ z :=
  rfl

/-- The charts of the cylinder `∂M × (-1, 1)` in `ℝⁿ⁺¹`: its product charts followed by
`EuclideanSpace.swapConsDiffeomorph`, which makes the depth the zeroth coordinate. -/
@[instance_reducible]
private def cylinderChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :=
  (cylinderModelDiffeomorph n ⊤).toHomeomorph.chartedSpaceComp _

attribute [local instance] cylinderChartedSpace

/-- The identity of the cylinder, from its charts in `ℝⁿ⁺¹` to its product charts. -/
private def cylinderDiffeomorph :
    (↥((𝓡∂ (n + 1)).boundary M) × signedDepth) ≃ₘ^k⟮𝓡 (n + 1), (𝓡 n).prod 𝓘(ℝ)⟯
      (↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :=
  (cylinderModelDiffeomorph n k).chartedSpaceCompDiffeomorph _

private theorem coe_cylinderDiffeomorph :
    ⇑(cylinderDiffeomorph (n := n) (k := k) (M := M)) = id :=
  Diffeomorph.coe_chartedSpaceCompDiffeomorph _ _

private theorem coe_cylinderDiffeomorph_symm :
    ⇑(cylinderDiffeomorph (n := n) (k := k) (M := M)).symm = id :=
  Diffeomorph.coe_chartedSpaceCompDiffeomorph_symm _ _

attribute [local instance] isManifold_boundary in
private theorem isManifold_cylinder [IsManifold (𝓡∂ (n + 1)) k M] :
    IsManifold (𝓡 (n + 1)) k (↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :=
  (cylinderModelDiffeomorph n k).isManifold_chartedSpaceComp _

/-! ### The three pieces -/

/-- The three open pieces covering `M ∪_e N`: the two interiors and the cylinder around the
seam. -/
private inductive Piece
  | left
  | right
  | seam

variable (n M N) in
/-- The underlying space of a piece. -/
private def Piece.carrier : Piece → Type u
  | .left => (𝓡∂ (n + 1)).interior M
  | .right => (𝓡∂ (n + 1)).interior N
  | .seam => ↥((𝓡∂ (n + 1)).boundary M) × signedDepth

private instance Piece.instTopologicalSpace (j : Piece) :
    TopologicalSpace (Piece.carrier n M N j) :=
  match j with
  | .left => inferInstanceAs (TopologicalSpace ((𝓡∂ (n + 1)).interior M))
  | .right => inferInstanceAs (TopologicalSpace ((𝓡∂ (n + 1)).interior N))
  | .seam => inferInstanceAs (TopologicalSpace (↥((𝓡∂ (n + 1)).boundary M) × signedDepth))

private instance Piece.instChartedSpace (j : Piece) :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (Piece.carrier n M N j) :=
  match j with
  | .left => inferInstanceAs (ChartedSpace _ ((𝓡∂ (n + 1)).interior M))
  | .right => inferInstanceAs (ChartedSpace _ ((𝓡∂ (n + 1)).interior N))
  | .seam => inferInstanceAs (ChartedSpace _ (↥((𝓡∂ (n + 1)).boundary M) × signedDepth))

private instance Piece.instIsManifold [IsManifold (𝓡∂ (n + 1)) k M]
    [IsManifold (𝓡∂ (n + 1)) k N] (j : Piece) : IsManifold (𝓡 (n + 1)) k (Piece.carrier n M N j) :=
  match j with
  | .left => inferInstanceAs (IsManifold _ k ((𝓡∂ (n + 1)).interior M))
  | .right => inferInstanceAs (IsManifold _ k ((𝓡∂ (n + 1)).interior N))
  | .seam => isManifold_cylinder

/-- The open embeddings of the pieces into `M ∪_e N`. -/
private def pieceMap : (j : Piece) → Piece.carrier n M N j → BoundaryPushout e.toHomeomorph
  | .left => ((𝓡∂ (n + 1)).interior M).domRestrict
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph))
  | .right => ((𝓡∂ (n + 1)).interior N).domRestrict
      (pushout.inr (seamInl M) (seamInr e.toHomeomorph))
  | .seam => seamCollar c d e

@[simp]
private theorem pieceMap_left :
    pieceMap c d e .left =
      ((𝓡∂ (n + 1)).interior M).domRestrict (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) :=
  (rfl)

@[simp]
private theorem pieceMap_right :
    pieceMap c d e .right =
      ((𝓡∂ (n + 1)).interior N).domRestrict (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) :=
  (rfl)

@[simp]
private theorem pieceMap_seam : pieceMap c d e .seam = seamCollar c d e :=
  (rfl)

private theorem isOpenEmbedding_pieceMap : ∀ j, IsOpenEmbedding (pieceMap c d e j)
  | .left => isOpenEmbedding_inl_interior e.toHomeomorph
  | .right => isOpenEmbedding_inr_interior e.toHomeomorph
  | .seam => isOpenEmbedding_seamCollar c d e

private theorem exists_pieceMap_eq (z : BoundaryPushout e.toHomeomorph) :
    ∃ j y, pieceMap c d e j y = z := by
  by_cases hz : z ∈ SmoothCollar.opensGlue c d e.toHomeomorph
  · obtain ⟨p, hp⟩ := exists_seamCollar_eq c d e hz
    exact ⟨.seam, p, hp⟩
  have hs : z ∈ (range fun x : (𝓡∂ (n + 1)).boundary M ↦
      pushout.inl (seamInl M) (seamInr e.toHomeomorph) (x : M))ᶜ := by
    rintro ⟨x, rfl⟩
    exact hz (SmoothCollar.inl_boundary_mem_opensGlue c d e.toHomeomorph x)
  rw [compl_seam_eq_union_interiors] at hs
  rcases hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨.left, ⟨x, hx⟩, rfl⟩
  · exact ⟨.right, ⟨y, hy⟩, rfl⟩

/-! ### The glued atlas -/

/-- **The atlas of `M ∪_e N`**, modelled on `ℝⁿ⁺¹`: the charts of the interiors of `M` and `N`
and of the cylinder `∂M × (-1, 1)`, carried along their open embeddings into `M ∪_e N`. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (BoundaryPushout e.toHomeomorph) :=
  chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap c d e) (exists_pieceMap_eq c d e)

/-- The transitions between the cylinder and the interior of one side `X` are `C^k` near a point
`y` of the cylinder at which the seam collar is read, through the open embedding `φ` of the
interior of `X`, as a local diffeomorphism `f` into `X`. -/
private theorem transitions_of_eventually_eq {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) k X]
    {φ : (𝓡∂ (n + 1)).interior X → BoundaryPushout e.toHomeomorph} (hφ : IsOpenEmbedding φ)
    {f : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth → X} {x : (𝓡∂ (n + 1)).interior X}
    {y : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth} (hxy : φ x = seamCollar c d e y)
    (hf : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ)) (𝓡∂ (n + 1)) k f y)
    (hfφ : ∀ᶠ p in 𝓝 y, ∃ h : f p ∈ (𝓡∂ (n + 1)).interior X, seamCollar c d e p = φ ⟨f p, h⟩) :
    (∃ S : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth → (𝓡∂ (n + 1)).interior X,
        ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) k S y ∧ φ ∘ S =ᶠ[𝓝 y] seamCollar c d e) ∧
      ∃ S : (𝓡∂ (n + 1)).interior X → ↥((𝓡∂ (n + 1)).boundary M) × signedDepth,
        ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) k S x ∧ seamCollar c d e ∘ S =ᶠ[𝓝 x] φ := by
  have : Nonempty ((𝓡∂ (n + 1)).interior X) := ⟨x⟩
  set ψ := seamCollar c d e
  set Φ := hφ.toOpenPartialHomeomorph φ
  have hψ := (isOpenEmbedding_seamCollar c d e).continuous
  have hy : ψ y ∈ range φ := ⟨x, hxy⟩
  have hTy : (Φ.symm ∘ ψ) y = x := by rw [comp_apply, ← hxy, hφ.toOpenPartialHomeomorph_left_inv]
  -- Near `y`, the transition `Φ⁻¹ ∘ ψ` stays in the range of `φ`, and it is continuous at `y`.
  have hrange : ∀ᶠ p in 𝓝 y, ψ p ∈ range φ :=
    hψ.continuousAt.preimage_mem_nhds (hφ.isOpen_range.mem_nhds hy)
  have hφT : φ ∘ (Φ.symm ∘ ψ) =ᶠ[𝓝 y] ψ := by
    filter_upwards [hrange] with p hp
    exact hφ.toOpenPartialHomeomorph_right_inv _ hp
  have hc : ContinuousAt (Φ.symm ∘ ψ) y :=
    (Φ.continuousOn_symm.continuousAt (by
      simpa only [Φ, IsOpenEmbedding.toOpenPartialHomeomorph_target] using
        hφ.isOpen_range.mem_nhds hy)).comp hψ.continuousAt
  -- Read in `X` through the inclusion of its interior, the transition is `f`, which is a local
  -- diffeomorphism also for the charts of the cylinder in `ℝⁿ⁺¹`.
  have hg : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡∂ (n + 1)) k f y :=
    ((cylinderDiffeomorph.isLocalDiffeomorph y).comp
      (hg := by rwa [coe_cylinderDiffeomorph])).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by rw [coe_cylinderDiffeomorph, comp_id])
  have hhg : (Subtype.val ∘ Φ.symm ∘ ψ) =ᶠ[𝓝 y] f := by
    filter_upwards [hfφ] with p ⟨h, hp⟩
    rw [comp_apply, comp_apply, hp, hφ.toOpenPartialHomeomorph_left_inv]
  have hT : IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) k (Φ.symm ∘ ψ) y :=
    (hg.congr_of_eventuallyEq hhg).of_comp_left
      ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior _) hc
  refine ⟨⟨Φ.symm ∘ ψ, hT.contMDiffAt, hφT⟩, ?_⟩
  rw [← hTy]
  exact exists_contMDiffAt_transition_of_isLocalDiffeomorphAt hT hφT

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]

omit [IsManifold (𝓡∂ (n + 1)) k N] in
/-- The transitions between the cylinder and the interior of `M`. -/
private theorem transitions_left {x : (𝓡∂ (n + 1)).interior M}
    {y : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hxy : pieceMap c d e .left x = seamCollar c d e y) :
    (∃ S : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth → (𝓡∂ (n + 1)).interior M,
        ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) k S y ∧
          pieceMap c d e .left ∘ S =ᶠ[𝓝 y] seamCollar c d e) ∧
      ∃ S : (𝓡∂ (n + 1)).interior M → ↥((𝓡∂ (n + 1)).boundary M) × signedDepth,
        ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) k S x ∧
          seamCollar c d e ∘ S =ᶠ[𝓝 x] pieceMap c d e .left := by
  have hpos : 0 < (y.2 : ℝ) := pos_of_seamCollar_eq_inl c d e (x := x) hxy.symm
  refine transitions_of_eventually_eq c d e (isOpenEmbedding_pieceMap c d e .left) hxy
    (isLocalDiffeomorphAt_leftCollar c hpos) ?_
  filter_upwards [(continuous_subtypeVal.comp continuous_snd).continuousAt.eventually
    (lt_mem_nhds hpos)] with p hp
  exact ⟨apply_depthPos_mem_interior c hp, seamCollar_eq_inl_depthPos c d e hp.le⟩

omit [IsManifold (𝓡∂ (n + 1)) k M] in
/-- The transitions between the cylinder and the interior of `N`. -/
private theorem transitions_right {x : (𝓡∂ (n + 1)).interior N}
    {y : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (hxy : pieceMap c d e .right x = seamCollar c d e y) :
    (∃ S : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth → (𝓡∂ (n + 1)).interior N,
        ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) k S y ∧
          pieceMap c d e .right ∘ S =ᶠ[𝓝 y] seamCollar c d e) ∧
      ∃ S : (𝓡∂ (n + 1)).interior N → ↥((𝓡∂ (n + 1)).boundary M) × signedDepth,
        ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) k S x ∧
          seamCollar c d e ∘ S =ᶠ[𝓝 x] pieceMap c d e .right := by
  have hneg : (y.2 : ℝ) < 0 := neg_of_seamCollar_eq_inr c d e (y := x) hxy.symm
  refine transitions_of_eventually_eq c d e (isOpenEmbedding_pieceMap c d e .right) hxy
    (isLocalDiffeomorphAt_rightCollar d e hneg) ?_
  filter_upwards [(continuous_subtypeVal.comp continuous_snd).continuousAt.eventually
    (gt_mem_nhds hneg)] with p hp
  exact ⟨apply_depthNeg_mem_interior d e hp, seamCollar_eq_inr_depthNeg c d e hp.le⟩

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N] in
/-- The interiors of `M` and `N` do not meet in `M ∪_e N`. -/
private theorem pieceMap_left_ne_right (x : (𝓡∂ (n + 1)).interior M)
    (y : (𝓡∂ (n + 1)).interior N) : pieceMap c d e .left x ≠ pieceMap c d e .right y := by
  intro h
  simp only [pieceMap, Set.domRestrict_apply] at h
  exact disjoint_left.1 (disjoint_image_inl_interior_image_inr_interior e.toHomeomorph)
    ⟨x, x.property, rfl⟩ ⟨y, y.property, h.symm⟩

/-- The pieces of `M ∪_e N` are glued along `C^k` maps. -/
private theorem exists_transition (j j' : Piece) (x : Piece.carrier n M N j)
    (y : Piece.carrier n M N j') (hxy : pieceMap c d e j x = pieceMap c d e j' y) :
    ∃ T : Piece.carrier n M N j → Piece.carrier n M N j',
      ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) k T x ∧
        pieceMap c d e j' ∘ T =ᶠ[𝓝 x] pieceMap c d e j := by
  cases j <;> cases j'
  case left.left | right.right | seam.seam => exact ⟨id, contMDiffAt_id, .rfl⟩
  case left.right => exact (pieceMap_left_ne_right c d e x y hxy).elim
  case right.left => exact (pieceMap_left_ne_right c d e y x hxy.symm).elim
  case left.seam => exact (transitions_left c d e hxy).2
  case right.seam => exact (transitions_right c d e hxy).2
  case seam.left => exact (transitions_left c d e hxy.symm).1
  case seam.right => exact (transitions_right c d e hxy.symm).1

/-- **Two manifolds with boundary glued along their boundaries form a manifold.** For `C^k`
collars of `M` and `N` and a `C^k` diffeomorphism `e : ∂M ≃ ∂N`, the glued space `M ∪_e N` is a
boundaryless `C^k` manifold modelled on `ℝⁿ⁺¹` for the atlas `BoundaryPushout.chartedSpace`. -/
theorem isManifold :
    letI := chartedSpace c d e
    IsManifold (𝓡 (n + 1)) k (BoundaryPushout e.toHomeomorph) :=
  isManifold_chartedSpaceOfIsOpenEmbedding _ _ (exists_transition c d e)

/-- The interior of `M` is included in `M ∪_e N` by a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_inl_interior :
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (((𝓡∂ (n + 1)).interior M).domRestrict (pushout.inl (seamInl M) (seamInr e.toHomeomorph))) :=
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ _ (exists_transition c d e) Piece.left

/-- The interior of `N` is included in `M ∪_e N` by a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_inr_interior :
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (((𝓡∂ (n + 1)).interior N).domRestrict (pushout.inr (seamInl M) (seamInr e.toHomeomorph))) :=
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ _ (exists_transition c d e) Piece.right

/-- On the cylinder with its charts in `ℝⁿ⁺¹`, the seam collar is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_seamCollar_cylinder :
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k (seamCollar c d e) :=
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ _ (exists_transition c d e) Piece.seam

/-- The cylinder `∂M × (-1, 1)`, a product manifold, is mapped onto a neighbourhood of the seam of
`M ∪_e N` by the seam collar, a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_seamCollar :
    letI := chartedSpace c d e
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k (seamCollar c d e) := by
  let := chartedSpace c d e
  intro p
  refine ((cylinderDiffeomorph.symm.isLocalDiffeomorph p).comp
    (hg := isLocalDiffeomorph_seamCollar_cylinder c d e _)).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ ?_)
  rw [Function.comp_apply, coe_cylinderDiffeomorph_symm, id_eq]

/-- **Uniqueness of the glued smooth structure.** A `C^k` manifold structure on `M ∪_e N`,
modelled on `ℝⁿ⁺¹`, in which the inclusions of the interiors of `M` and `N` and the seam collar
are `C^k` local diffeomorphisms has the same maximal atlas as `BoundaryPushout.chartedSpace`. -/
theorem maximalAtlas_chartedSpace_eq
    {C : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (BoundaryPushout e.toHomeomorph)}
    (hC : letI := C; IsManifold (𝓡 (n + 1)) k (BoundaryPushout e.toHomeomorph))
    (hl : letI := C; IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (((𝓡∂ (n + 1)).interior M).domRestrict (pushout.inl (seamInl M) (seamInr e.toHomeomorph))))
    (hr : letI := C; IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
      (((𝓡∂ (n + 1)).interior N).domRestrict (pushout.inr (seamInl M) (seamInr e.toHomeomorph))))
    (hs : letI := C; IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k (seamCollar c d e)) :
    (letI := chartedSpace c d e; IsManifold.maximalAtlas (𝓡 (n + 1)) k
        (BoundaryPushout e.toHomeomorph)) =
      (letI := C; IsManifold.maximalAtlas (𝓡 (n + 1)) k (BoundaryPushout e.toHomeomorph)) := by
  refine maximalAtlas_chartedSpaceOfIsOpenEmbedding_eq _ _ hC fun j ↦ ?_
  let := C
  cases j
  · exact hl
  · exact hr
  · intro p
    refine ((cylinderDiffeomorph.isLocalDiffeomorph p).comp (hg := hs _)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
    rw [Function.comp_apply, coe_cylinderDiffeomorph, id_eq]
    -- The embedding of the cylinder piece is the seam collar, by definition of `pieceMap`.
    rfl

/-! ### Smooth maps out of `M ∪_e N` -/

/-- **Smooth maps out of `M ∪_e N`.** A map out of the glued manifold is `C^k` exactly when its
restrictions to the interiors of `M` and `N` and its composite with the seam collar, on the
product manifold `∂M × (-1, 1)`, are `C^k`. -/
theorem contMDiff_iff {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
    {F : BoundaryPushout e.toHomeomorph → X} :
    letI := chartedSpace c d e
    ContMDiff (𝓡 (n + 1)) I' k F ↔
      ContMDiff (𝓡 (n + 1)) I' k (F ∘ ((𝓡∂ (n + 1)).interior M).domRestrict
          (pushout.inl (seamInl M) (seamInr e.toHomeomorph))) ∧
        ContMDiff (𝓡 (n + 1)) I' k (F ∘ ((𝓡∂ (n + 1)).interior N).domRestrict
          (pushout.inr (seamInl M) (seamInr e.toHomeomorph))) ∧
        ContMDiff ((𝓡 n).prod 𝓘(ℝ)) I' k (F ∘ seamCollar c d e) := by
  let := chartedSpace c d e
  refine (contMDiff_iff_chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap c d e)
    (exists_pieceMap_eq c d e) (exists_transition c d e)).trans
    ⟨fun h ↦ ⟨pieceMap_left c d e ▸ h .left, pieceMap_right c d e ▸ h .right, ?_⟩,
      fun ⟨hl, hr, hs⟩ j ↦ ?_⟩
  · -- The cylinder piece carries the charts in `ℝⁿ⁺¹`; pass to the product charts.
    refine ((h .seam).comp cylinderDiffeomorph.symm.contMDiff).congr fun p ↦ ?_
    exact congrArg (F ∘ pieceMap c d e .seam) (congrFun coe_cylinderDiffeomorph_symm p).symm
  · cases j
    · rw [pieceMap_left]
      exact hl
    · rw [pieceMap_right]
      exact hr
    · rw [pieceMap_seam]
      refine (hs.comp cylinderDiffeomorph.contMDiff).congr fun p ↦ ?_
      rw [Function.comp_apply, coe_cylinderDiffeomorph, id_eq]
      -- The two sides differ only in the implicit domain `Piece.carrier n M N .seam`, which is
      -- the cylinder `∂M × (-1, 1)` by definition.
      rfl

/-! ### Smoothness of the inclusions of `M` and `N` -/

/-- The depth of a collar parameter `t ∈ [0, 1)`, as a signed depth. -/
def depthOfNormal (t : normalIioOpens 1) : signedDepth :=
  ⟨(t : EuclideanHalfSpace 1).val 0, mem_signedDepth.2 ⟨by
    linarith [(t : EuclideanHalfSpace 1).property], mem_normalIioOpens.1 t.property⟩⟩

/-- The opposite of the depth of a collar parameter `t ∈ [0, 1)`, as a signed depth. -/
def negDepthOfNormal (t : normalIioOpens 1) : signedDepth :=
  ⟨-(t : EuclideanHalfSpace 1).val 0, mem_signedDepth.2 ⟨by
    linarith [mem_normalIioOpens.1 t.property], by
    linarith [(t : EuclideanHalfSpace 1).property]⟩⟩

/-- The signed depth of a collar parameter `t` is its normal coordinate. -/
@[simp]
theorem coe_depthOfNormal (t : normalIioOpens 1) :
    ((depthOfNormal t : signedDepth) : ℝ) = (t : EuclideanHalfSpace 1).val 0 :=
  (rfl)

/-- The opposite signed depth of a collar parameter `t` is the opposite of its normal
coordinate. -/
@[simp]
theorem coe_negDepthOfNormal (t : normalIioOpens 1) :
    ((negDepthOfNormal t : signedDepth) : ℝ) = -(t : EuclideanHalfSpace 1).val 0 :=
  (rfl)

private theorem contMDiff_depthOfNormal : ContMDiff (𝓡∂ 1) 𝓘(ℝ) k depthOfNormal :=
  (ContMDiff.subtypeVal_comp_iff signedDepth _).1
    (contMDiff_val_zero.comp contMDiff_subtypeVal)

private theorem contMDiff_negDepthOfNormal : ContMDiff (𝓡∂ 1) 𝓘(ℝ) k negDepthOfNormal :=
  (ContMDiff.subtypeVal_comp_iff signedDepth _).1
    (contDiff_neg.contMDiff.comp (contMDiff_val_zero.comp contMDiff_subtypeVal))

/-- The collar parameter of the depth of `t` is `t`. -/
@[simp]
theorem depthPos_depthOfNormal (t : normalIioOpens 1) : depthPos (depthOfNormal t) = t :=
  Subtype.ext (normalRay_normalCoord _)

/-- The collar parameter of the opposite of the depth of `t` is `t`. -/
@[simp]
theorem depthNeg_negDepthOfNormal (t : normalIioOpens 1) :
    depthNeg (negDepthOfNormal t) = t :=
  Subtype.ext (by simp only [depthNeg, negDepthOfNormal, neg_neg, normalRay_normalCoord])

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N] in
/-- Composed with the collar of `M`, the inclusion of `M` into `M ∪_e N` is the seam collar at the
collar parameter read as a signed depth. -/
theorem inl_collar_eq (q : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    pushout.inl (seamInl M) (seamInr e.toHomeomorph) (c q) =
      seamCollar c d e (Prod.map id depthOfNormal q) := by
  have hq : 0 ≤ ((depthOfNormal q.2 : signedDepth) : ℝ) := by
    rw [coe_depthOfNormal]
    exact (q.2 : EuclideanHalfSpace 1).property
  rw [Prod.map_apply, id_eq, seamCollar_eq_inl_depthPos c d e (p := (q.1, depthOfNormal q.2)) hq,
    depthPos_depthOfNormal]

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N] in
/-- At depth zero the seam collar is the inclusion of the seam. -/
@[simp]
theorem seamCollar_depthOfNormal_zero (x : (𝓡∂ (n + 1)).boundary M) :
    seamCollar c d e (x, depthOfNormal (normalIioOpensZero one_pos)) =
      pushout.inl (seamInl M) (seamInr e.toHomeomorph) (x : M) := by
  have h := inl_collar_eq c d e (x, normalIioOpensZero one_pos)
  rw [c.apply_zero] at h
  exact h.symm

/-- **The inclusion of `M` into `M ∪_e N` is `C^k`.** -/
theorem contMDiff_inl :
    letI := chartedSpace c d e
    ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) := by
  let := chartedSpace c d e
  refine c.contMDiff_of_comp le_rfl (isLocalDiffeomorph_inl_interior c d e).contMDiff ?_
  exact ((isLocalDiffeomorph_seamCollar c d e).contMDiff.comp
    (contMDiff_id.prodMap contMDiff_depthOfNormal)).congr fun q ↦ inl_collar_eq c d e q

/-- **The inclusion of `N` into `M ∪_e N` is `C^k`.** -/
theorem contMDiff_inr :
    letI := chartedSpace c d e
    ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) := by
  let := chartedSpace c d e
  refine d.contMDiff_of_comp le_rfl (isLocalDiffeomorph_inr_interior c d e).contMDiff ?_
  -- Composed with the collar of `N`, the inclusion is the seam collar read through `e⁻¹`.
  refine ((isLocalDiffeomorph_seamCollar c d e).contMDiff.comp
    (e.symm.contMDiff.prodMap contMDiff_negDepthOfNormal)).congr fun q ↦ ?_
  have hq : ((negDepthOfNormal q.2 : signedDepth) : ℝ) ≤ 0 := by
    rw [coe_negDepthOfNormal]
    exact neg_nonpos.2 (q.2 : EuclideanHalfSpace 1).property
  rw [Function.comp_apply, Function.comp_apply, Prod.map_apply,
    seamCollar_eq_inr_depthNeg c d e (p := (e.symm q.1, negDepthOfNormal q.2)) hq,
    Diffeomorph.apply_symm_apply, depthNeg_negDepthOfNormal]

/-! ### The inclusion of `M` is a smooth embedding

The inclusion of `N` is handled in `Gluing/Boundary/Diffeomorph.lean`, by transport along the
swap diffeomorphism. -/

attribute [local instance] halfOpenCylinderChartedSpace

private theorem continuous_depthOfNormal : Continuous depthOfNormal :=
  (contMDiff_depthOfNormal (k := 0)).continuous

/-- The rearrangement `ℝⁿ × H¹ ≃ H^(n+1)` of the charts of the half-open cylinder puts the normal
coordinate first. -/
private theorem coe_euclideanSpaceProdEuclideanHalfSpaceHomeomorph_zero
    (z : EuclideanSpace ℝ (Fin n) × EuclideanHalfSpace 1) :
    (euclideanSpaceProdEuclideanHalfSpaceHomeomorph n 0 z).val =
      euclideanHalfSpaceBoundaryNormalEquiv n (z.1, z.2.val 0) := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · rw [euclideanHalfSpaceBoundaryNormalEquiv_apply_zero]
    exact euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero (p := n) (q := 0) z
  · rw [euclideanHalfSpaceBoundaryNormalEquiv_apply_succ]
    have h := congrArg (· i)
      (euclideanHalfSpaceBoundaryProj_euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply
        (p := n) (q := 0) z)
    simp only [euclideanHalfSpaceBoundaryProj_apply] at h
    rw [h]
    simp only [Nat.add_zero, ContinuousLinearEquiv.symm_trans_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply,
      LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv, LinearIsometryEquiv.piLpCongrLeft_symm,
      Equiv.symm_symm, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      PiLp.sumPiLpEquivProdLpPiLp_symm_apply_ofLp, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [show (finSumFinEquiv (m := n) (n := 0)).symm i = Sum.inl i from
      finSumFinEquiv_symm_apply_castAdd i]

/-- Read in the charts `TauCeti.halfOpenCylinderChartedSpace` of the collar domain and in the
charts of the cylinder in `ℝⁿ⁺¹`, the map `(x, t) ↦ (x, t)` from `∂M × [0, 1)` to `∂M × (-1, 1)`
is the identity of the half-space, so it is an immersion. -/
private theorem isImmersionAt_prodMap_depthOfNormal
    (p : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    Manifold.IsImmersionAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (Prod.map id depthOfNormal) p := by
  have : IsManifold (𝓡 n) k ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  have := isManifold_halfOpenCylinder (n := n) (Y := ↥((𝓡∂ (n + 1)).boundary M)) k
  have := isManifold_cylinder (n := n) (k := k) (M := M)
  refine (Manifold.IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt (F := PUnit.{1})
    (continuous_id.prodMap continuous_depthOfNormal).continuousAt
    (.prodUnique ℝ _ _) fun u hu ↦ ?_).isImmersionAt
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (extChartAt (𝓡∂ (n + 1)) p).source,
      extChartAt (𝓡∂ (n + 1)) p q = u :=
    ⟨_, (extChartAt _ p).map_target hu, (extChartAt _ p).right_inv hu⟩
  rw [Function.comp_apply, Function.comp_apply, (extChartAt _ p).left_inv hq]
  -- The product charts are the chart of `∂M` times the charts of the open subsets `[0, 1)` and
  -- `(-1, 1)` of the model spaces, which are their inclusions.
  have h₁ : ∀ z : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1,
      ((chartAt (EuclideanSpace ℝ (Fin n)) p.1).prod (chartAt (EuclideanHalfSpace 1) p.2)) z =
        (chartAt (EuclideanSpace ℝ (Fin n)) p.1 z.1, (z.2 : EuclideanHalfSpace 1)) := fun _ ↦ by
    rw [OpenPartialHomeomorph.prod_apply]
    simp only [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe, chartAt_self_eq,
      domRestrict_apply, OpenPartialHomeomorph.refl_apply, id_eq]
  have h₂ : ∀ z : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth,
      chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) ℝ) (Prod.map id depthOfNormal p) z =
        (chartAt (EuclideanSpace ℝ (Fin n)) p.1 z.1, (z.2 : ℝ)) := fun _ ↦ by
    rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_apply]
    simp only [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe, chartAt_self_eq,
      domRestrict_apply, OpenPartialHomeomorph.refl_apply, id_eq, Prod.map_fst]
  have hp : chartAt (EuclideanHalfSpace (n + 1)) p =
      ((chartAt (EuclideanSpace ℝ (Fin n)) p.1).prod (chartAt (EuclideanHalfSpace 1) p.2)) ≫ₕ
        (euclideanSpaceProdEuclideanHalfSpaceHomeomorph n 0).toOpenPartialHomeomorph :=
    prodHalfSpaceChartedSpace_chartAt (p := n) (q := 0) p
  simp only [extChartAt_coe, Function.comp_apply, Homeomorph.chartAt_chartedSpaceComp, hp,
    OpenPartialHomeomorph.coe_trans, h₁, h₂, Homeomorph.toOpenPartialHomeomorph_apply,
    Diffeomorph.coe_toHomeomorph, cylinderModelDiffeomorph_apply,
    ContinuousLinearEquiv.prodUnique_apply, modelWithCornersSelf_coe, id_eq,
    EuclideanSpace.swapConsDiffeomorph_apply, Prod.map_fst, Prod.map_snd, coe_depthOfNormal,
    modelWithCornersEuclideanHalfSpace_apply]
  exact (coe_euclideanSpaceProdEuclideanHalfSpaceHomeomorph_zero
    (chartAt _ p.1 q.1, (q.2 : EuclideanHalfSpace 1))).symm

/-- At a point of the collar of `M`, the inclusion of `M` into `M ∪_e N` is an immersion: composed
with the collar, read in the half-space of `ℝⁿ⁺¹`, it is the seam collar, a local diffeomorphism,
after `Prod.map id depthOfNormal`, an immersion. -/
private theorem isImmersionAt_inl_collar (q : ↥((𝓡∂ (n + 1)).boundary M) × normalIioOpens 1) :
    letI := chartedSpace c d e
    Manifold.IsImmersionAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) (c q) := by
  let := chartedSpace c d e
  have := isManifold c d e
  have : IsManifold (𝓡 n) k ↥((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  have := isManifold_halfOpenCylinder (n := n) (Y := ↥((𝓡∂ (n + 1)).boundary M)) k
  have hc : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k c q := by
    have h := ((halfOpenCylinderDiffeomorph k).isLocalDiffeomorph q).comp
      (hg := c.isLocalDiffeomorph _)
    rwa [coe_halfOpenCylinderDiffeomorph, comp_id] at h
  rw [← isImmersionAt_comp_isLocalDiffeomorphAt_iff hc]
  exact (isImmersionAt_isLocalDiffeomorphAt_comp (isLocalDiffeomorph_seamCollar_cylinder c d e _)
    (isImmersionAt_prodMap_depthOfNormal q)).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ (inl_collar_eq c d e q).symm)

/-- At an interior point of `M`, the inclusion of `M` into `M ∪_e N` is an immersion: its
differential is injective, since composed with the inclusion of the interior of `M`, a local
diffeomorphism, it is a local diffeomorphism. -/
private theorem isImmersionAt_inl_of_mem_interior (hk : 1 ≤ k) {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).interior M) :
    letI := chartedSpace c d e
    Manifold.IsImmersionAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) x := by
  let := chartedSpace c d e
  have := isManifold c d e
  have hk₀ : k ≠ 0 := (zero_lt_one.trans_le hk).ne'
  have hv := (𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior (n := k) (M := M) ⟨x, hx⟩
  have hg := isLocalDiffeomorph_inl_interior c d e ⟨x, hx⟩
  refine (contMDiff_inl c d e).contMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint
    isOpen_univ (mem_univ x) hk hx BoundarylessManifold.isInteriorPoint fun v w hvw ↦ ?_
  obtain ⟨v, rfl⟩ := (hv.mfderivToContinuousLinearEquiv hk₀).surjective v
  obtain ⟨w, rfl⟩ := (hv.mfderivToContinuousLinearEquiv hk₀).surjective w
  -- The differential of the inclusion of the interior of `M` into `M ∪_e N` is injective, and it
  -- is the differential of the inclusion of `M` after that of the inclusion of the interior.
  have h : Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph) ∘ Subtype.val) ⟨x, hx⟩) := by
    rw [← Set.domRestrict_eq]
    exact (hg.mfderivToContinuousLinearEquiv hk₀).injective
  rw [hv.mfderiv_comp hk₀] at h
  exact congrArg _ (h hvw)

/-- **The inclusion of `M` into `M ∪_e N` is a smooth embedding**, for `1 ≤ k`: a `C^k` immersion
which is a homeomorphism onto its image, the closed subset `M` of `M ∪_e N`. -/
theorem isSmoothEmbedding_inl (hk : 1 ≤ k) :
    letI := chartedSpace c d e
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) := by
  let := chartedSpace c d e
  refine ⟨isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_,
    (isClosedEmbedding_inl e.toHomeomorph).isEmbedding⟩
  by_cases hx : x ∈ (𝓡∂ (n + 1)).interior M
  · exact isImmersionAt_inl_of_mem_interior c d e hk hx
  · have hx : x ∈ (𝓡∂ (n + 1)).boundary M := by
      rw [← (𝓡∂ (n + 1)).compl_interior]
      exact hx
    simpa only [c.apply_zero] using
      isImmersionAt_inl_collar c d e (⟨x, hx⟩, normalIioOpensZero one_pos)

end BoundaryPushout

end TauCeti
