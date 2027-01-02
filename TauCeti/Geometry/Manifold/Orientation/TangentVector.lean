/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Orienting one-manifolds by tangent vectors

An orientation of a one-manifold `M` is a choice of a direction in every tangent line, varying
continuously. This file builds the orientation from a choice of nonzero tangent vectors `e x`. The
vectors need not depend continuously on `x`; only their directions matter. Continuity of the
direction (`TauCeti.Manifold.Orientation.IsContinuousDirection`) is tested against functions: near
every point some `C¹` function `L` increases in the direction of every `e x`, that is
`0 < d_x L (e x)`.

This is the form in which a zero set of a family of equations is oriented: its tangent lines are
kernels of linearized operators, whose orientations come from determinant lines. A kernel vector is
then known up to a positive factor, and a bounded functional on the ambient space serves as `L`.

The sign of a function `f : M → ℝ` at `x`, for this orientation and the standard orientation of
`ℝ`, is the sign of `d_x f (e x)`. So the signed count of the points of a fibre of `f`, which is
the degree of `f` if `f` is proper, counts each point by the sign of the derivative of `f` in the
chosen direction.

## Main definitions

* `TauCeti.Manifold.Orientation.IsContinuousDirection`: the directions of the tangent vectors `e x`
  vary continuously.
* `TauCeti.Manifold.Orientation.ofDirection`: the orientation in which every `e x` is positive.

## Main results

* `TauCeti.Manifold.Orientation.orientationAt_ofDirection`: the tangent orientation at `x` is that
  of the basis `e x`.
* `TauCeti.Manifold.Orientation.orientationSign_ofDirection_real`: the orientation sign of
  `f : M → ℝ` at `x` is the sign of `d_x f (e x)`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 15 (orientations of manifolds and pointwise orientations).
* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §5 (the sign of a regular point).
-/

public section

noncomputable section

open Bundle Filter Module
open scoped Manifold Topology

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

variable (I) in
/-- Tangent vectors `e x` have **continuous directions** if near every point some `C¹` function has
positive derivative along every `e x`. In particular every `e x` is nonzero. On a one-manifold such
vectors determine an orientation (`TauCeti.Manifold.Orientation.ofDirection`). -/
def IsContinuousDirection (e : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ a, ∃ L : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 L a ∧
    ∀ᶠ x in 𝓝 a, 0 < mvfderiv I L x (e x)

variable {e : ∀ x : M, TangentSpace I x}

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- Unfold `TauCeti.Manifold.Orientation.IsContinuousDirection`. -/
theorem isContinuousDirection_iff : IsContinuousDirection I e ↔
    ∀ a, ∃ L : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 L a ∧ ∀ᶠ x in 𝓝 a, 0 < mvfderiv I L x (e x) :=
  Iff.rfl

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- Tangent vectors with continuous directions do not vanish. -/
theorem IsContinuousDirection.ne_zero (he : IsContinuousDirection I e) (x : M) : e x ≠ 0 := by
  obtain ⟨L, -, hL⟩ := he x
  intro h
  have := hL.self_of_nhds
  rw [h, map_zero] at this
  exact lt_irrefl (0 : ℝ) this

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- On a one-manifold, a function whose differential does not vanish at the tangent vector `v` has
invertible manifold derivative there. -/
private theorem exists_continuousLinearEquiv (hE : finrank ℝ E = 1) {L : M → ℝ} {x : M}
    {v : TangentSpace I x} (hL : mvfderiv I L x v ≠ 0) :
    ∃ A : TangentSpace I x ≃L[ℝ] TangentSpace 𝓘(ℝ) (L x),
      (A : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ) (L x)) = mfderiv I 𝓘(ℝ) L x := by
  have h0 : mfderiv I 𝓘(ℝ) L x ≠ 0 := fun h ↦ hL (by simp [mvfderiv, h])
  exact ⟨(mfderiv I 𝓘(ℝ) L x).continuousLinearEquivOfRankOne ((finrank_tangentSpace x).trans hE)
    ((finrank_tangentSpace _).trans (finrank_self ℝ)) h0, by ext; simp⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- A linear map which is the manifold derivative of a real function `f` takes on tangent vectors
the values of the differential of `f`. -/
private theorem apply_eq_mvfderiv {f : M → ℝ} {x : M}
    {A : TangentSpace I x ≃L[ℝ] TangentSpace 𝓘(ℝ) (f x)}
    (hA : (A : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ) (f x)) = mfderiv I 𝓘(ℝ) f x)
    (v : TangentSpace I x) : A v = mvfderiv I f x v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply, ← hA,
    ContinuousLinearEquiv.coe_coe]

/-- The orientations of the tangent lines of a one-manifold by tangent vectors `e x` with continuous
directions are locally constant in the preferred trivializations of the tangent bundle. -/
private theorem eventually_mapOrientation_basisSingleton_eq (hE : finrank ℝ E = 1)
    (he : IsContinuousDirection I e) (a : M) :
    ∀ᶠ x in 𝓝 a, ∀ hx : x ∈ (trivializationAt E (TangentSpace I) a).baseSet,
      (trivializationAt E (TangentSpace I) a).mapOrientation (Fin 1) hx
          (FiniteDimensional.basisSingleton (Fin 1) ((finrank_tangentSpace x).trans hE) (e x)
            (he.ne_zero x)).orientation =
        (trivializationAt E (TangentSpace I) a).mapOrientation (Fin 1)
          (FiberBundle.mem_baseSet_trivializationAt' a)
          (FiniteDimensional.basisSingleton (Fin 1) ((finrank_tangentSpace a).trans hE) (e a)
            (he.ne_zero a)).orientation := by
  obtain ⟨L, hL, hpos⟩ := he a
  classical
  -- Near `a` the derivative of `L` is an isomorphism `A x`. Where `L` does not increase along
  -- `e x`, an arbitrary isomorphism is chosen, only to make `A` a family over all of `M`.
  have hex (x : M) : ∃ A : TangentSpace I x ≃L[ℝ] TangentSpace 𝓘(ℝ) (L x),
      0 < mvfderiv I L x (e x) →
        (A : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ) (L x)) = mfderiv I 𝓘(ℝ) L x := by
    by_cases hx : 0 < mvfderiv I L x (e x)
    · obtain ⟨A, hA⟩ := exists_continuousLinearEquiv hE hx.ne'
      exact ⟨A, fun _ ↦ hA⟩
    · exact ⟨ContinuousLinearEquiv.ofFinrankEq (by
        rw [finrank_tangentSpace, finrank_tangentSpace, hE, finrank_self]), fun h ↦ (hx h).elim⟩
  choose A hA using hex
  -- The orientation by `e x` is the pullback along `A x` of the standard orientation of `ℝ`.
  have hkey {x : M} (hx : 0 < mvfderiv I L x (e x)) :
      _root_.Orientation.map (Fin 1) (A x).symm.toLinearEquiv (real.orientationAt (L x)) =
        (FiniteDimensional.basisSingleton (Fin 1) ((finrank_tangentSpace x).trans hE) (e x)
          (he.ne_zero x)).orientation := by
    rw [ContinuousLinearEquiv.toLinearEquiv_symm, ← _root_.Orientation.map_symm,
      Equiv.symm_apply_eq, orientationAt_real]
    exact ((map_orientation_basisSingleton_eq_iff _ _ (A x).toLinearEquiv).2
      (hx.trans_eq (apply_eq_mvfderiv (hA x hx) (e x)).symm)).symm
  -- Pullbacks of a continuous orientation along the derivatives of `L` are locally constant.
  have h := real.toVectorBundleOrientation.eventually_mapOrientation_eq real.card_eq
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) (L a)) (FiberBundle.mem_baseSet_trivializationAt' (L a))
  simp only [toVectorBundleOrientation_apply] at h
  filter_upwards [hpos, eventually_mapOrientation_map_symm_eq hL A
    (hpos.mono fun x hx ↦ hA x hx) (by simp [hE]) (fun x ↦ real.orientationAt (L x))
    (hL.continuousAt.eventually h)] with x hx hx' hxb
  rw [← hkey hx, ← hkey hpos.self_of_nhds]
  exact hx' hxb

/-- **The orientation of a one-manifold by tangent vectors** `e x` with continuous directions: the
tangent line at `x` is oriented by `e x`. -/
def ofDirection (hE : finrank ℝ E = 1) (he : IsContinuousDirection I e) :
    Orientation I M (Fin 1) :=
  ofVectorBundleOrientation (finBasisOfFinrankEq ℝ E hE).orientation (by simp [hE])
    ⟨fun x ↦ (FiniteDimensional.basisSingleton (Fin 1) ((finrank_tangentSpace x).trans hE) (e x)
      (he.ne_zero x)).orientation, eventually_mapOrientation_basisSingleton_eq hE he⟩

/-- The tangent orientation at `x` is the orientation of the basis `e x` of the tangent line. -/
@[simp]
theorem orientationAt_ofDirection (hE : finrank ℝ E = 1) (he : IsContinuousDirection I e) (x : M) :
    (ofDirection hE he).orientationAt x =
      (FiniteDimensional.basisSingleton (Fin 1) ((finrank_tangentSpace x).trans hE) (e x)
        (he.ne_zero x)).orientation := by
  rw [ofDirection, orientationAt_ofVectorBundleOrientation, VectorBundleOrientation.coe_mk]

/-- **The sign of a real function** on a one-manifold oriented by the tangent vectors `e x` is, at
`x`, the sign of its derivative along `e x`. -/
@[simp]
theorem orientationSign_ofDirection_real (hE : finrank ℝ E = 1) (he : IsContinuousDirection I e)
    (f : M → ℝ) (x : M) :
    orientationSign (ofDirection hE he) real f x = SignType.sign (mvfderiv I f x (e x)) := by
  by_cases h0 : mvfderiv I f x (e x) = 0
  · rw [orientationSign_of_not_isInvertible, h0, sign_zero, SignType.coe_zero]
    rintro ⟨A, hA⟩
    refine he.ne_zero x (A.injective ?_)
    rw [map_zero]
    exact (apply_eq_mvfderiv hA (e x)).trans h0
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv hE h0
  have hAe : A (e x) = mvfderiv I f x (e x) := apply_eq_mvfderiv hA (e x)
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · rw [sign_neg hlt]
    refine orientationSign_of_isOrientationReversingAt
      ((isOrientationReversingAt_iff_of_coe_eq _ _ f x A hA).2 ?_)
    rw [orientationAt_ofDirection, orientationAt_real]
    exact (map_orientation_basisSingleton_eq_neg_iff _ _ A.toLinearEquiv).2
      (lt_of_eq_of_lt hAe hlt)
  · rw [sign_pos hgt]
    refine orientationSign_of_isOrientationPreservingAt
      ((isOrientationPreservingAt_iff_of_coe_eq _ _ f x A hA).2 ?_)
    rw [orientationAt_ofDirection, orientationAt_real]
    exact (map_orientation_basisSingleton_eq_iff _ _ A.toLinearEquiv).2
      (lt_of_lt_of_eq hgt hAe.symm)

end TauCeti.Manifold.Orientation
