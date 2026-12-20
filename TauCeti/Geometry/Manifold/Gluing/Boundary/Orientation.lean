/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Orientation
public import TauCeti.Geometry.Manifold.Orientation.Glue
public import TauCeti.Geometry.Manifold.Orientation.Interior
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Manifold.Gluing.Boundary.Diffeomorph
import TauCeti.Geometry.Manifold.RegularValue

/-!
# Orientations of manifolds glued along their boundaries

Let `M` and `N` be manifolds modelled on `𝓡∂ (n + 1)` with smooth collars `c` and `d`, and let
`e : ∂M ≃ ∂N` be a diffeomorphism, so that `M ∪_e N` is a boundaryless manifold
(`TauCeti.BoundaryPushout.isManifold`). Let `o₁` and `o₂` orient `M` and `N`. If `e` reverses the
induced boundary orientations, `M ∪_e N` carries an orientation that restricts to `o₁` and `o₂`
on the interiors of `M` and `N` (`TauCeti.BoundaryPushout.orientation`). The interiors determine
it (`TauCeti.BoundaryPushout.eq_orientation_iff`).

It is glued (`TauCeti.Manifold.Orientation.glue`) from two pieces:
* the disjoint union of the interiors, oriented by `o₁` and `o₂`;
* the cylinder `∂M × (-1, 1)` around the seam, mapped in by the seam collar.

The cylinder carries the product of the induced orientation of `∂M` and the standard orientation of
`(-1, 1)`, with the sign `(-1) ^ (n + 1)` (`TauCeti.BoundaryPushout.seamOrientation`). At positive
depth the seam collar is the collar of `M` read through the depth `t ↦ t`. This preserves
orientations because a collar carries the product orientation to `(-1) ^ (n + 1) o₁`
(`TauCeti.SmoothCollar.isOrientationPreservingAt_boundaryOrientation_prod_ite`). At negative depth
it is the collar of `N`, read through `e` and through `t ↦ -t`. Both reverse orientations, so their
product preserves them.

## Main definitions

* `TauCeti.BoundaryPushout.signedDepthOrientation`: the standard orientation of `(-1, 1)`.
* `TauCeti.BoundaryPushout.seamOrientation`: the orientation of the seam cylinder.
* `TauCeti.BoundaryPushout.orientation`: the orientation of `M ∪_e N` glued from `o₁` and `o₂`.

## Main results

* `TauCeti.BoundaryPushout.isOrientationPreservingAt_orientation_inl`,
  `TauCeti.BoundaryPushout.isOrientationPreservingAt_orientation_inr`: the inclusions of `M` and
  `N` preserve orientations from `o₁` and `o₂` at every point, boundary points included: they do
  so at the dense interior points and their derivatives are invertible
  (`TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_mem_closure`).
* `TauCeti.BoundaryPushout.isOrientationPreservingAt_orientation_seamCollar`: the seam collar
  preserves orientations from the seam orientation.
* `TauCeti.BoundaryPushout.eq_orientation_iff`: the glued orientation is the only one for which the
  inclusions of the interiors preserve orientations.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Theorem 9.29
  (gluing along boundaries) and Proposition 15.24 (the induced boundary orientation).
* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8.
-/

public noncomputable section

open Set Function Filter Topology CategoryTheory Limits
open scoped ContDiff Manifold

namespace TauCeti

universe u

open _root_.TauCeti.EuclideanHalfSpace Manifold.Orientation

/-! ### The depth coordinate -/

namespace BoundaryPushout

/-- The standard orientation of the signed depths `(-1, 1)`, in which the positive direction of
`ℝ` is positive. -/
def signedDepthOrientation : Manifold.Orientation 𝓘(ℝ) signedDepth (Fin 1) :=
  Manifold.Orientation.real.restrict signedDepth

/-- At every signed depth, the standard orientation is the one of the unit vector `1`. -/
@[simp]
theorem orientationAt_signedDepthOrientation (t : signedDepth) :
    signedDepthOrientation.orientationAt t = (Module.Basis.singleton (Fin 1) ℝ).orientation := by
  rw [signedDepthOrientation, orientationAt_restrict, orientationAt_real]

/-- At a positive signed depth, `depthPos` preserves orientations. -/
theorem isOrientationPreservingAt_depthPos {t : signedDepth} (ht : 0 < (t : ℝ)) :
    IsOrientationPreservingAt signedDepthOrientation normalIioOrientation depthPos t := by
  rw [signedDepthOrientation, normalIioOrientation_def,
    isOrientationPreservingAt_restrict_iff_of_comp_eq (A := normalRay)
      (funext fun s ↦ coe_depthPos s)]
  refine (isOrientationPreservingAt_iff_of_coe_eq _ _ _ _
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm (mfderiv_normalRay ht).symm).2 ?_
  rw [orientationAt_model, orientationAt_real]
  -- The tangent spaces are the model spaces, and the orientation of `ℝ` is the one of its unit
  -- basis; `change` restates the goal with those types.
  change _root_.Orientation.map (Fin 1)
      ((PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.toLinearEquiv :
        ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) (Module.Basis.singleton (Fin 1) ℝ).orientation = _
  rw [← Module.Basis.orientation_map]
  congr 1
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- At a negative signed depth, `depthNeg` reverses orientations. -/
theorem isOrientationReversingAt_depthNeg {t : signedDepth} (ht : (t : ℝ) < 0) :
    IsOrientationReversingAt signedDepthOrientation normalIioOrientation depthNeg t := by
  rw [signedDepthOrientation, normalIioOrientation_def,
    isOrientationReversingAt_restrict_iff_of_comp_eq (A := fun s : ℝ ↦ normalRay (-s))
      (funext fun s ↦ coe_depthNeg s)]
  set L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm
  have hd : mfderiv 𝓘(ℝ) (𝓡∂ 1) (fun s : ℝ ↦ normalRay (-s)) t =
      (((ContinuousLinearEquiv.neg ℝ).trans L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    have hneg : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ ↦ -s) (t : ℝ)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-1 : ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_neg' (x := (t : ℝ))).hasFDerivAt
    have hr : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 1) normalRay (-(t : ℝ))
        (L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
      rw [← mfderiv_normalRay (neg_pos.2 ht)]
      exact ((isLocalDiffeomorphAt_normalRay (k := 1) (neg_pos.2 ht)).mdifferentiableAt
        one_ne_zero).hasMFDerivAt
    refine (hr.comp (t : ℝ) hneg).mfderiv.trans ?_
    ext
    -- The maps act on tangent spaces, which are `ℝ` and `EuclideanSpace ℝ (Fin 1)` only up to
    -- unfolding `TangentSpace`, so `rw [ContinuousLinearMap.comp_apply]` does not typecheck;
    -- `change` restates the goal in the model spaces.
    change L ((1 : ℝ →L[ℝ] ℝ).smulRight (-1 : ℝ) 1) = L (-1)
    simp
  refine (isOrientationReversingAt_iff_of_coe_eq _ _ _ _
    ((ContinuousLinearEquiv.neg ℝ).trans L) hd.symm).2 ?_
  rw [orientationAt_model, orientationAt_real]
  -- The tangent spaces are the model spaces, and the orientation of `ℝ` is the one of its unit
  -- basis; `change` restates the goal with those types.
  change _root_.Orientation.map (Fin 1)
      (((ContinuousLinearEquiv.neg ℝ).trans L).toLinearEquiv :
        ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) (Module.Basis.singleton (Fin 1) ℝ).orientation = _
  rw [← Module.Basis.orientation_map]
  -- The target orientation is the opposite of the unit orientation, read in the model space.
  change _ = -((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1))
  rw [← Module.Basis.orientation_neg_single _ 0]
  congr 1
  ext i j
  fin_cases i
  fin_cases j
  simp [L, Module.Basis.unitsSMul_apply]

/-! ### The orientation of the seam cylinder -/

attribute [local instance] isManifold_boundary

variable {n : ℕ} {k : ℕ∞ω} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  [IsManifold (𝓡∂ (n + 1)) 1 M] [IsManifold (𝓡∂ (n + 1)) 1 N]
  (c : SmoothCollar n k M) (d : SmoothCollar n k N)
  (e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary N)) (hk : 1 ≤ k)
  (o₁ : Manifold.Orientation (𝓡∂ (n + 1)) M (Fin (n + 1)))
  (o₂ : Manifold.Orientation (𝓡∂ (n + 1)) N (Fin (n + 1)))

/-- The orientation of the cylinder `∂M × (-1, 1)` around the seam determined by an orientation
`o₁` of `M`: the product of the induced boundary orientation and the standard orientation of the
signed depth, with the sign `(-1) ^ (n + 1)` that makes the collar of `M` preserve orientations
(`TauCeti.SmoothCollar.isOrientationPreservingAt_boundaryOrientation_prod_ite`). -/
def seamOrientation : Manifold.Orientation ((𝓡 n).prod 𝓘(ℝ))
    (↥((𝓡∂ (n + 1)).boundary M) × signedDepth) (Fin (n + 1)) :=
  if Even n then -(boundaryOrientation o₁).prod signedDepthOrientation
  else (boundaryOrientation o₁).prod signedDepthOrientation

/-- A map preserves orientations from the seam orientation when it does from the product
orientation into `o`, negated in even boundary dimension, the sign of the collar lemma. -/
private theorem isOrientationPreservingAt_seamOrientation_of_ite {X : Type u}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [IsManifold (𝓡∂ (n + 1)) 1 X] {o : Manifold.Orientation (𝓡∂ (n + 1)) X (Fin (n + 1))}
    {f : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth → X}
    {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth}
    (h : IsOrientationPreservingAt ((boundaryOrientation o₁).prod signedDepthOrientation)
      (if Even n then -o else o) f p) :
    IsOrientationPreservingAt (seamOrientation o₁) o f p := by
  rw [seamOrientation]
  split_ifs with hn
  · simp only [hn, ↓reduceIte, isOrientationPreservingAt_neg_right] at h
    exact (isOrientationPreservingAt_neg_left _ _ _ _).2 h
  · simp only [hn, ↓reduceIte] at h
    exact h

include hk in
/-- At a positive depth, the collar of `M` read on the seam cylinder preserves orientations from
the seam orientation to `o₁`. -/
theorem isOrientationPreservingAt_seamOrientation_collar
    {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth} (hp : 0 < (p.2 : ℝ)) :
    IsOrientationPreservingAt (seamOrientation o₁) o₁ (fun q ↦ c (q.1, depthPos q.2)) p := by
  have h := (c.isOrientationPreservingAt_boundaryOrientation_prod_ite hk o₁
    (p.1, depthPos p.2)).comp (f := Prod.map id depthPos) (x := p)
    ((isOrientationPreservingAt_id (boundaryOrientation o₁) p.1).prodMap
      (isOrientationPreservingAt_depthPos hp))
  exact isOrientationPreservingAt_seamOrientation_of_ite (h := h)

include hk in
/-- At a negative depth, the collar of `N` read on the seam cylinder through `e` preserves
orientations from the seam orientation to `o₂`, if `e` reverses the induced boundary
orientations. -/
theorem isOrientationPreservingAt_seamOrientation_collar_of_reversing
    (he : ∀ x, IsOrientationReversingAt (boundaryOrientation o₁) (boundaryOrientation o₂) e x)
    {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth} (hp : (p.2 : ℝ) < 0) :
    IsOrientationPreservingAt (seamOrientation o₁) o₂ (fun q ↦ d (e q.1, depthNeg q.2)) p := by
  have h := (d.isOrientationPreservingAt_boundaryOrientation_prod_ite hk o₂
    (e p.1, depthNeg p.2)).comp (f := Prod.map e depthNeg) (x := p)
    ((he p.1).prodMap (isOrientationReversingAt_depthNeg hp))
  exact isOrientationPreservingAt_seamOrientation_of_ite (h := h)

/-! ### The orientation of the glued manifold -/

/-- The orientation of the disjoint union of the interiors of `M` and `N`. -/
private def interiorsOrientation :
    Manifold.Orientation (𝓡 (n + 1)) ((𝓡∂ (n + 1)).interior M ⊕ (𝓡∂ (n + 1)).interior N)
      (Fin (n + 1)) :=
  glue (n := 1) (o₁ := o₁.interior) (o₂ := o₂.interior)
    isLocalDiffeomorph_sumInl isLocalDiffeomorph_sumInr Sum.inl_injective Sum.inr_injective
    (by ext (x | y) <;> simp) (fun _ _ h ↦ (Sum.inl_ne_inr h).elim)

/-- The inclusions of the interiors of `M` and `N` into `M ∪_e N`. -/
private def interiorsMap :
    (𝓡∂ (n + 1)).interior M ⊕ (𝓡∂ (n + 1)).interior N → BoundaryPushout e.toHomeomorph :=
  Sum.elim
    (((𝓡∂ (n + 1)).interior M).domRestrict (pushout.inl (seamInl M) (seamInr e.toHomeomorph)))
    (((𝓡∂ (n + 1)).interior N).domRestrict (pushout.inr (seamInl M) (seamInr e.toHomeomorph)))

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]

omit [IsManifold (𝓡∂ (n + 1)) 1 M] [IsManifold (𝓡∂ (n + 1)) 1 N] in
include hk in
private theorem isLocalDiffeomorph_interiorsMap :
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) 1 (interiorsMap e) := by
  let := chartedSpace c d e
  rintro (x | y)
  · exact IsLocalDiffeomorphAt.of_comp_right (e := Sum.inl)
      ((isLocalDiffeomorph_inl_interior c d e x).of_le hk) (isLocalDiffeomorph_sumInl x)
  · exact IsLocalDiffeomorphAt.of_comp_right (e := Sum.inr)
      ((isLocalDiffeomorph_inr_interior c d e y).of_le hk) (isLocalDiffeomorph_sumInr y)

omit [IsManifold (𝓡∂ (n + 1)) 1 M] [IsManifold (𝓡∂ (n + 1)) 1 N]
  [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N] in
private theorem injective_interiorsMap : Injective (interiorsMap e) := by
  have hdis := disjoint_image_inl_interior_image_inr_interior (n := n) (M := M) e.toHomeomorph
  rintro (x | y) (x' | y') h
  · exact congrArg Sum.inl (Subtype.ext ((isClosedEmbedding_inl e.toHomeomorph).injective h))
  · exact (hdis.ne_of_mem (mem_image_of_mem _ x.property) (mem_image_of_mem _ y'.property) h).elim
  · exact (hdis.ne_of_mem (mem_image_of_mem _ x'.property) (mem_image_of_mem _ y.property)
      h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext ((isClosedEmbedding_inr e.toHomeomorph).injective h))

omit [IsManifold (𝓡∂ (n + 1)) 1 M] [IsManifold (𝓡∂ (n + 1)) 1 N]
  [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N] in
private theorem range_interiorsMap_union_range_seamCollar :
    range (interiorsMap e) ∪ range (seamCollar c d e) = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  by_cases hz : z ∈ SmoothCollar.opensGlue c d e.toHomeomorph
  · exact .inr ((range_seamCollar c d e).ge hz)
  have hs : z ∈ (range fun x : (𝓡∂ (n + 1)).boundary M ↦
      pushout.inl (seamInl M) (seamInr e.toHomeomorph) (x : M))ᶜ := by
    rintro ⟨x, rfl⟩
    exact hz (SmoothCollar.inl_boundary_mem_opensGlue c d e.toHomeomorph x)
  rw [compl_seam_eq_union_interiors] at hs
  rcases hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact .inl ⟨.inl ⟨x, hx⟩, rfl⟩
  · exact .inl ⟨.inr ⟨y, hy⟩, rfl⟩

/-- A map into the interior of `X` preserves orientations from `oX.interior` when its
composite with the inclusion does. -/
private theorem isOrientationPreservingAt_interior_of_val {X : Type u}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
    [IsManifold (𝓡∂ (n + 1)) 1 X] {oX : Manifold.Orientation (𝓡∂ (n + 1)) X (Fin (n + 1))}
    {U : TopologicalSpace.Opens (↥((𝓡∂ (n + 1)).boundary M) × signedDepth)}
    {ψ : U → (𝓡∂ (n + 1)).interior X} {q : U}
    (hval : IsOrientationPreservingAt ((seamOrientation o₁).restrict U) oX (Subtype.val ∘ ψ) q) :
    IsOrientationPreservingAt ((seamOrientation o₁).restrict U) oX.interior ψ q :=
  (isOrientationPreservingAt_interior oX _).of_comp hval
    (((𝓡∂ (n + 1)).hasMFDerivAt_subtypeVal_comp_iff).1
      (mdifferentiableAt_of_isInvertible_mfderiv hval.isInvertible_mfderiv).hasMFDerivAt
      ).mdifferentiableAt

include hk in
/-- The overlap compatibility of the interior of `M` with the seam cylinder. -/
private theorem map_orientationAt_interiorsMap_inl_eq :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    ∀ (x : (𝓡∂ (n + 1)).interior M) p, interiorsMap e (.inl x) = seamCollar c d e p →
      _root_.Orientation.map (Fin (n + 1))
          ((isLocalDiffeomorph_interiorsMap c d e hk (.inl x)).mfderivToContinuousLinearEquiv
            one_ne_zero).toLinearEquiv ((interiorsOrientation o₁ o₂).orientationAt (.inl x)) =
        _root_.Orientation.map (Fin (n + 1))
          ((IsLocalDiffeomorph.of_le (isLocalDiffeomorph_seamCollar c d e) hk p
            ).mfderivToContinuousLinearEquiv
            one_ne_zero).toLinearEquiv ((seamOrientation o₁).orientationAt p) := by
  let := chartedSpace c d e
  have := (isManifold c d e).of_le hk
  have hcont : Continuous fun q : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth ↦ (q.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  intro x p hap
  have hp : 0 < (p.2 : ℝ) := pos_of_seamCollar_eq_inl c d e (x := x) hap.symm
  let U : TopologicalSpace.Opens (↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :=
    ⟨{q | 0 < (q.2 : ℝ)}, isOpen_lt continuous_const hcont⟩
  let ψ : U → (𝓡∂ (n + 1)).interior M := fun q ↦
    ⟨c (q.val.1, depthPos q.val.2), apply_depthPos_mem_interior c q.property⟩
  have hx : ψ ⟨p, hp⟩ = x := Subtype.ext ((isClosedEmbedding_inl e.toHomeomorph).injective
    ((seamCollar_eq_inl_depthPos c d e hp.le).symm.trans hap.symm))
  subst hx
  have hval : IsOrientationPreservingAt ((seamOrientation o₁).restrict U) o₁
      (Subtype.val ∘ ψ) ⟨p, hp⟩ :=
    (isOrientationPreservingAt_seamOrientation_collar c hk o₁ hp).comp
      (f := (Subtype.val : U → _)) (x := ⟨p, hp⟩) (isOrientationPreservingAt_restrict _ U _)
  have hρ : interiorsMap e ∘ (Sum.inl ∘ ψ) =ᶠ[𝓝 ⟨p, hp⟩] seamCollar c d e ∘ Subtype.val :=
    Eventually.of_forall fun q ↦ (seamCollar_eq_inl_depthPos c d e q.property.le).symm
  have hρ₁ : IsOrientationPreservingAt ((seamOrientation o₁).restrict U)
      (interiorsOrientation o₁ o₂) (Sum.inl ∘ ψ) ⟨p, hp⟩ :=
    (isOrientationPreservingAt_glue_left _ _ _ _ _ _ _).comp
      (isOrientationPreservingAt_interior_of_val (hval := hval))
  have hρ₂ : IsOrientationPreservingAt ((seamOrientation o₁).restrict U) (seamOrientation o₁)
      Subtype.val ⟨p, hp⟩ :=
    isOrientationPreservingAt_restrict _ U _
  -- Elaborated without the expected type: unifying it with the goal first times out.
  have key := map_orientationAt_eq_of_comp_eventuallyEq
    (isLocalDiffeomorph_interiorsMap c d e hk)
    (IsLocalDiffeomorph.of_le (isLocalDiffeomorph_seamCollar c d e) hk) hρ₁ hρ₂ hρ
  exact key

include hk in
/-- The overlap compatibility of the interior of `N` with the seam cylinder. -/
private theorem map_orientationAt_interiorsMap_inr_eq
    (he : ∀ x, IsOrientationReversingAt (boundaryOrientation o₁) (boundaryOrientation o₂) e x) :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    ∀ (y : (𝓡∂ (n + 1)).interior N) p, interiorsMap e (.inr y) = seamCollar c d e p →
      _root_.Orientation.map (Fin (n + 1))
          ((isLocalDiffeomorph_interiorsMap c d e hk (.inr y)).mfderivToContinuousLinearEquiv
            one_ne_zero).toLinearEquiv ((interiorsOrientation o₁ o₂).orientationAt (.inr y)) =
        _root_.Orientation.map (Fin (n + 1))
          ((IsLocalDiffeomorph.of_le (isLocalDiffeomorph_seamCollar c d e) hk p
            ).mfderivToContinuousLinearEquiv
            one_ne_zero).toLinearEquiv ((seamOrientation o₁).orientationAt p) := by
  let := chartedSpace c d e
  have := (isManifold c d e).of_le hk
  have hcont : Continuous fun q : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth ↦ (q.2 : ℝ) :=
    continuous_subtypeVal.comp continuous_snd
  intro y p hap
  have hp : (p.2 : ℝ) < 0 := neg_of_seamCollar_eq_inr c d e (y := y) hap.symm
  let U : TopologicalSpace.Opens (↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :=
    ⟨{q | (q.2 : ℝ) < 0}, isOpen_lt hcont continuous_const⟩
  let ψ : U → (𝓡∂ (n + 1)).interior N := fun q ↦
    ⟨d (e q.val.1, depthNeg q.val.2), apply_depthNeg_mem_interior d e q.property⟩
  have hy : ψ ⟨p, hp⟩ = y := Subtype.ext ((isClosedEmbedding_inr e.toHomeomorph).injective
    ((seamCollar_eq_inr_depthNeg c d e hp.le).symm.trans hap.symm))
  subst hy
  have hval : IsOrientationPreservingAt ((seamOrientation o₁).restrict U) o₂
      (Subtype.val ∘ ψ) ⟨p, hp⟩ :=
    (isOrientationPreservingAt_seamOrientation_collar_of_reversing d e hk o₁ o₂ he hp).comp
      (f := (Subtype.val : U → _)) (x := ⟨p, hp⟩) (isOrientationPreservingAt_restrict _ U _)
  have hρ : interiorsMap e ∘ (Sum.inr ∘ ψ) =ᶠ[𝓝 ⟨p, hp⟩] seamCollar c d e ∘ Subtype.val :=
    Eventually.of_forall fun q ↦ (seamCollar_eq_inr_depthNeg c d e (le_of_lt q.property)).symm
  have hρ₁ : IsOrientationPreservingAt ((seamOrientation o₁).restrict U)
      (interiorsOrientation o₁ o₂) (Sum.inr ∘ ψ) ⟨p, hp⟩ :=
    (isOrientationPreservingAt_glue_right _ _ _ _ _ _ _).comp
      (isOrientationPreservingAt_interior_of_val (hval := hval))
  have hρ₂ : IsOrientationPreservingAt ((seamOrientation o₁).restrict U) (seamOrientation o₁)
      Subtype.val ⟨p, hp⟩ :=
    isOrientationPreservingAt_restrict _ U _
  -- Elaborated without the expected type: unifying it with the goal first times out.
  have key := map_orientationAt_eq_of_comp_eventuallyEq
    (isLocalDiffeomorph_interiorsMap c d e hk)
    (IsLocalDiffeomorph.of_le (isLocalDiffeomorph_seamCollar c d e) hk) hρ₁ hρ₂ hρ
  exact key

include hk in
private theorem map_orientationAt_interiorsMap_eq
    (he : ∀ x, IsOrientationReversingAt (boundaryOrientation o₁) (boundaryOrientation o₂) e x) :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    ∀ a p, interiorsMap e a = seamCollar c d e p →
      _root_.Orientation.map (Fin (n + 1))
          ((isLocalDiffeomorph_interiorsMap c d e hk a).mfderivToContinuousLinearEquiv
            one_ne_zero).toLinearEquiv ((interiorsOrientation o₁ o₂).orientationAt a) =
        _root_.Orientation.map (Fin (n + 1))
          ((IsLocalDiffeomorph.of_le (isLocalDiffeomorph_seamCollar c d e) hk p
            ).mfderivToContinuousLinearEquiv
            one_ne_zero).toLinearEquiv ((seamOrientation o₁).orientationAt p) := by
  rintro (x | y) p hap
  · exact map_orientationAt_interiorsMap_inl_eq c d e hk o₁ o₂ x p hap
  · exact map_orientationAt_interiorsMap_inr_eq c d e hk o₁ o₂ he y p hap

/-- **The orientation of a manifold glued along the boundary.** Let `o₁` and `o₂` orient `M`
and `N`, and let the diffeomorphism `e : ∂M ≃ ∂N` reverse the induced boundary orientations. Then
`M ∪_e N` carries the orientation in which the interiors of `M` and `N` keep the orientations `o₁`
and `o₂`. -/
def orientation
    (he : ∀ x, IsOrientationReversingAt (boundaryOrientation o₁) (boundaryOrientation o₂) e x) :
    letI := chartedSpace c d e
    Manifold.Orientation (𝓡 (n + 1)) (BoundaryPushout e.toHomeomorph) (Fin (n + 1)) :=
  letI := chartedSpace c d e
  haveI := (isManifold c d e).of_le hk
  glue (isLocalDiffeomorph_interiorsMap c d e hk)
    (IsLocalDiffeomorph.of_le (isLocalDiffeomorph_seamCollar c d e) hk)
    (injective_interiorsMap e) (isOpenEmbedding_seamCollar c d e).injective
    (range_interiorsMap_union_range_seamCollar c d e)
    (map_orientationAt_interiorsMap_eq c d e hk o₁ o₂ he)

variable {o₁ o₂}
  (he : ∀ x, IsOrientationReversingAt (boundaryOrientation o₁) (boundaryOrientation o₂) e x)

/-- The seam collar preserves orientations from the seam orientation to the glued orientation. -/
theorem isOrientationPreservingAt_orientation_seamCollar
    (p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth) :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    IsOrientationPreservingAt (seamOrientation o₁) (orientation c d e hk o₁ o₂ he)
      (seamCollar c d e) p := by
  let := chartedSpace c d e
  have := (isManifold c d e).of_le hk
  exact isOrientationPreservingAt_glue_right _ _ _ _ _ _ p

/-- At the interior points of `M`, the inclusion of `M` into `M ∪_e N` preserves orientations
from `o₁` to the glued orientation. -/
private theorem isOrientationPreservingAt_orientation_inl_of_mem_interior {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).interior M) :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    IsOrientationPreservingAt o₁ (orientation c d e hk o₁ o₂ he)
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) x := by
  let := chartedSpace c d e
  have := (isManifold c d e).of_le hk
  have h : IsOrientationPreservingAt o₁.interior (orientation c d e hk o₁ o₂ he)
      (interiorsMap e ∘ Sum.inl) ⟨x, hx⟩ :=
    (isOrientationPreservingAt_glue_left _ _ _ _ _ _
      (Sum.inl (⟨x, hx⟩ : (𝓡∂ (n + 1)).interior M) :
        (𝓡∂ (n + 1)).interior M ⊕ (𝓡∂ (n + 1)).interior N)).comp
      (isOrientationPreservingAt_glue_left _ _ _ _ _ _ (⟨x, hx⟩ : (𝓡∂ (n + 1)).interior M))
  exact h.of_comp_right (f := Subtype.val) (isOrientationPreservingAt_interior o₁ _)
    (((contMDiff_inl c d e).of_le hk).mdifferentiable one_ne_zero x)

omit [IsManifold (𝓡∂ (n + 1)) 1 M] [IsManifold (𝓡∂ (n + 1)) 1 N] in
include hk in
/-- The derivative of the inclusion of `M` into `M ∪_e N` is invertible at every point: it is
injective, as the inclusion is a smooth embedding, and the dimensions agree. -/
private theorem isInvertible_mfderiv_inl (x : M) :
    letI := chartedSpace c d e
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1))
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) x).IsInvertible := by
  let := chartedSpace c d e
  exact (isRegularPoint_iff_isInvertible_mfderiv rfl).1 <|
    (isRegularPoint_iff_injective_mfderiv rfl).2 <|
      (isSmoothEmbedding_inl c d e hk).isImmersion.mfderiv_injective
        (ENat.one_le_iff_ne_zero_withTop.mp hk) x

/-- The inclusion of `M` into `M ∪_e N` preserves orientations from `o₁` to the glued
orientation, at every point: it does so at the interior points, which are dense, and its
derivative is invertible everywhere. -/
theorem isOrientationPreservingAt_orientation_inl (x : M) :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    IsOrientationPreservingAt o₁ (orientation c d e hk o₁ o₂ he)
      (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) x := by
  let := chartedSpace c d e
  have := (isManifold c d e).of_le hk
  exact isOrientationPreservingAt_of_mem_closure
    ((𝓡∂ (n + 1)).dense_interior_of_finiteDimensional (M := M) x)
    ((contMDiff_inl c d e).of_le hk).contMDiffAt (isInvertible_mfderiv_inl c d e hk x)
    fun z hz ↦ isOrientationPreservingAt_orientation_inl_of_mem_interior c d e hk he hz

/-- At the interior points of `N`, the inclusion of `N` into `M ∪_e N` preserves orientations
from `o₂` to the glued orientation. -/
private theorem isOrientationPreservingAt_orientation_inr_of_mem_interior {y : N}
    (hy : y ∈ (𝓡∂ (n + 1)).interior N) :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    IsOrientationPreservingAt o₂ (orientation c d e hk o₁ o₂ he)
      (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) y := by
  let := chartedSpace c d e
  have := (isManifold c d e).of_le hk
  have h : IsOrientationPreservingAt o₂.interior (orientation c d e hk o₁ o₂ he)
      (interiorsMap e ∘ Sum.inr) ⟨y, hy⟩ :=
    (isOrientationPreservingAt_glue_left _ _ _ _ _ _
      (Sum.inr (⟨y, hy⟩ : (𝓡∂ (n + 1)).interior N) :
        (𝓡∂ (n + 1)).interior M ⊕ (𝓡∂ (n + 1)).interior N)).comp
      (isOrientationPreservingAt_glue_right _ _ _ _ _ _ (⟨y, hy⟩ : (𝓡∂ (n + 1)).interior N))
  exact h.of_comp_right (f := Subtype.val) (isOrientationPreservingAt_interior o₂ _)
    (((contMDiff_inr c d e).of_le hk).mdifferentiable one_ne_zero y)

omit [IsManifold (𝓡∂ (n + 1)) 1 M] [IsManifold (𝓡∂ (n + 1)) 1 N] in
include hk in
/-- The derivative of the inclusion of `N` into `M ∪_e N` is invertible at every point: it is
injective, as the inclusion is a smooth embedding, and the dimensions agree. -/
private theorem isInvertible_mfderiv_inr (y : N) :
    letI := chartedSpace c d e
    (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1))
      (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) y).IsInvertible := by
  let := chartedSpace c d e
  exact (isRegularPoint_iff_isInvertible_mfderiv rfl).1 <|
    (isRegularPoint_iff_injective_mfderiv rfl).2 <|
      (isSmoothEmbedding_inr c d e hk).isImmersion.mfderiv_injective
        (ENat.one_le_iff_ne_zero_withTop.mp hk) y

/-- The inclusion of `N` into `M ∪_e N` preserves orientations from `o₂` to the glued
orientation, at every point: it does so at the interior points, which are dense, and its
derivative is invertible everywhere. -/
theorem isOrientationPreservingAt_orientation_inr (y : N) :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    IsOrientationPreservingAt o₂ (orientation c d e hk o₁ o₂ he)
      (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) y := by
  let := chartedSpace c d e
  have := (isManifold c d e).of_le hk
  exact isOrientationPreservingAt_of_mem_closure
    ((𝓡∂ (n + 1)).dense_interior_of_finiteDimensional (M := N) y)
    ((contMDiff_inr c d e).of_le hk).contMDiffAt (isInvertible_mfderiv_inr c d e hk y)
    fun z hz ↦ isOrientationPreservingAt_orientation_inr_of_mem_interior c d e hk he hz

/-- **The glued orientation is determined by the interiors.** An orientation of `M ∪_e N` is the
glued orientation exactly when the inclusions of `M` and `N` preserve orientations from `o₁` and
`o₂` at the interior points. -/
theorem eq_orientation_iff
    {O : letI := chartedSpace c d e
      Manifold.Orientation (𝓡 (n + 1)) (BoundaryPushout e.toHomeomorph) (Fin (n + 1))} :
    letI := chartedSpace c d e
    haveI := (isManifold c d e).of_le hk
    O = orientation c d e hk o₁ o₂ he ↔
      (∀ x ∈ (𝓡∂ (n + 1)).interior M, IsOrientationPreservingAt o₁ O
        (pushout.inl (seamInl M) (seamInr e.toHomeomorph)) x) ∧
      ∀ y ∈ (𝓡∂ (n + 1)).interior N, IsOrientationPreservingAt o₂ O
        (pushout.inr (seamInl M) (seamInr e.toHomeomorph)) y := by
  let := chartedSpace c d e
  have := (isManifold c d e).of_le hk
  refine ⟨?_, fun ⟨hl, hr⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun x _ ↦ isOrientationPreservingAt_orientation_inl c d e hk he x,
      fun y _ ↦ isOrientationPreservingAt_orientation_inr c d e hk he y⟩
  -- The two orientations agree on the images of the interiors.
  have hl' : ∀ z ∈ pushout.inl (seamInl M) (seamInr e.toHomeomorph) '' (𝓡∂ (n + 1)).interior M,
      (orientation c d e hk o₁ o₂ he).orientationAt z = O.orientationAt z := by
    rintro _ ⟨x, hx, rfl⟩
    exact (isOrientationPreservingAt_orientation_inl c d e hk he x).orientationAt_eq (hl x hx)
  have hr' : ∀ z ∈ pushout.inr (seamInl M) (seamInr e.toHomeomorph) '' (𝓡∂ (n + 1)).interior N,
      (orientation c d e hk o₁ o₂ he).orientationAt z = O.orientationAt z := by
    rintro _ ⟨y, hy, rfl⟩
    exact (isOrientationPreservingAt_orientation_inr c d e hk he y).orientationAt_eq (hr y hy)
  ext z
  rcases (range_interiorsMap_union_range_seamCollar c d e).symm ▸ mem_univ z with
    ⟨x | y, rfl⟩ | ⟨p, rfl⟩
  · exact (hl' _ (mem_image_of_mem _ x.property)).symm
  · exact (hr' _ (mem_image_of_mem _ y.property)).symm
  -- Along the segment through `p` of the seam cylinder, the seam collar preserves orientations
  -- from the seam orientation to `O`, since it does at a point of positive depth.
  have hset : (signedDepth : Set ℝ) = Ioo (-1) 1 := Set.ext fun _ ↦ mem_signedDepth
  have : PreconnectedSpace signedDepth := Subtype.preconnectedSpace (hset ▸ isPreconnected_Ioo)
  let half : signedDepth := ⟨1 / 2, mem_signedDepth.2 ⟨by norm_num, by norm_num⟩⟩
  have hhalf : 0 < ((half : ℝ)) := by norm_num [half]
  have hmem : c (p.1, depthPos half) ∈ (𝓡∂ (n + 1)).interior M :=
    apply_depthPos_mem_interior c (p := (p.1, half)) hhalf
  have ha : IsOrientationPreservingAt (seamOrientation o₁) O (seamCollar c d e) (p.1, half) := by
    obtain ⟨D, hD, hDo⟩ := (isOrientationPreservingAt_iff _ _ _ _).1
      (isOrientationPreservingAt_orientation_seamCollar c d e hk he (p.1, half))
    exact (isOrientationPreservingAt_iff _ _ _ _).2 ⟨D, hD,
      hDo.trans (hl' _ ⟨_, hmem,
        (seamCollar_eq_inl_depthPos c d e (p := (p.1, half)) hhalf.le).symm⟩)⟩
  have hp := ((isPreconnected_range (f := fun t : signedDepth ↦ (p.1, t)) (by fun_prop)
    ).isOrientationPreservingAt_iff
    (fun q _ ↦ (IsLocalDiffeomorph.of_le (isLocalDiffeomorph_seamCollar c d e) hk q).contMDiffAt)
    (fun q _ ↦ (IsLocalDiffeomorph.of_le (isLocalDiffeomorph_seamCollar c d e) hk q
      ).isInvertible_mfderiv one_ne_zero) _ _ ⟨half, rfl⟩ ⟨p.2, rfl⟩).1 ha
  exact ((isOrientationPreservingAt_orientation_seamCollar c d e hk he p).orientationAt_eq hp).symm

end BoundaryPushout

end TauCeti
