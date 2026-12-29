/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Elliptic.Flat
import TauCeti.Geometry.Manifold.Orientation.Preserving

/-!
# The flat open Möbius band carries no orientation

The powers of the glide reflection `(x, y) ↦ (x + 1, -y)` act freely and properly discontinuously on
the Euclidean plane by isometries. Its orbit space, the open Möbius band, is therefore a flat
manifold covered by the plane. But the glide reflection reverses orientation, so the orbit space
carries no orientation (`TauCeti.GlideReflection.isEmpty_orientation`), and the notion of a
quasiregularly elliptic manifold, which is defined for oriented manifolds, does not apply to it.
Being covered by Euclidean space does not imply orientability: the hypothesis in
`TauCeti.EuclideanOrbitSpace.nonempty_orientation_iff` is needed.

`TauCeti.MoebiusBand` is the open Möbius band as the mapping torus of `y ↦ -y`, and
`TauCeti.MoebiusBand.not_orientable` is the corresponding statement there. Here the band is an orbit
space of `ℝ²`, with the flat metric.
-/

public section

noncomputable section

open TauCeti.Manifold.Orientation
open scoped Manifold

namespace TauCeti.GlideReflection

/-- The Euclidean plane. -/
local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

/-- The sign `(-1)ᵏ` as a real number. -/
private def sign (k : ℤ) : ℝ := ((k.negOnePow : ℤ) : ℝ)

private theorem sign_add (k l : ℤ) : sign (k + l) = sign k * sign l := by
  simp [sign, Int.negOnePow_add]

private theorem sign_sq (k : ℤ) : sign k ^ 2 = 1 := by
  rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [sign, h]

/-- The action of `ℤ`, written multiplicatively, on the Euclidean plane by the powers
`(x, y) ↦ (x + k, (-1)ᵏ y)` of a glide reflection. -/
@[instance_reducible]
def action : MulAction (Multiplicative ℤ) 𝔼² where
  smul k p := !₂[p 0 + k.toAdd, ((k.toAdd.negOnePow : ℤ) : ℝ) * p 1]
  one_smul p := by
    ext i
    fin_cases i
    · exact (congrArg (p 0 + ·) Int.cast_zero).trans (add_zero _)
    · change ((Int.negOnePow 0 : ℤ) : ℝ) * p 1 = p 1
      simp
  mul_smul k l p := by
    ext i
    fin_cases i
    · change p 0 + ((k.toAdd + l.toAdd : ℤ) : ℝ) = p 0 + l.toAdd + k.toAdd
      push_cast
      ring
    · change sign (k.toAdd + l.toAdd) * p 1 = sign k.toAdd * (sign l.toAdd * p 1)
      rw [sign_add, mul_assoc]

attribute [local instance] action

theorem smul_apply_zero (k : Multiplicative ℤ) (p : 𝔼²) : (k • p) 0 = p 0 + k.toAdd := (rfl)

theorem smul_apply_one (k : Multiplicative ℤ) (p : 𝔼²) :
    (k • p) 1 = ((k.toAdd.negOnePow : ℤ) : ℝ) * p 1 := (rfl)

/-- The glide reflection acts by isometries. -/
local instance instIsIsometricSMul : IsIsometricSMul (Multiplicative ℤ) 𝔼² where
  isometry_smul k := Isometry.of_dist_eq fun p q ↦ by
    have h : ((k.toAdd.negOnePow : ℤ) : ℝ) ^ 2 = 1 := sign_sq _
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_two, smul_apply_zero, smul_apply_one, Real.dist_eq, sq_abs]
    congr 1
    linear_combination (p 1 - q 1) ^ 2 * h

/-- The action is free. -/
local instance instIsCancelSMul : IsCancelSMul (Multiplicative ℤ) 𝔼² where
  right_cancel' k l p h := by
    have h0 := congrArg (fun q : 𝔼² ↦ q 0) h
    simp only [smul_apply_zero, add_right_inj, Int.cast_inj] at h0
    exact Multiplicative.toAdd.injective h0

/-- The action is properly discontinuous: moving a point of one compact set into another changes
its first coordinate by a bounded amount. -/
local instance instProperlyDiscontinuousSMul : ProperlyDiscontinuousSMul (Multiplicative ℤ) 𝔼² where
  finite_disjoint_inter_image {A B} hA hB := by
    obtain ⟨a, ha⟩ := hA.isBounded.exists_norm_le
    obtain ⟨b, hb⟩ := hB.isBounded.exists_norm_le
    refine ((Set.finite_Icc (-⌈a + b⌉) ⌈a + b⌉).preimage
      Multiplicative.toAdd.injective.injOn).subset fun k hk ↦ ?_
    obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hk
    have hk : (k.toAdd : ℝ) = (k • p) 0 - p 0 := by rw [smul_apply_zero]; ring
    have h₁ := (PiLp.norm_apply_le (k • p) 0).trans (hb _ hq)
    have h₂ := (PiLp.norm_apply_le p 0).trans (ha _ hp)
    have h : |(k.toAdd : ℝ)| ≤ a + b := by
      rw [hk]
      calc |(k • p) 0 - p 0| ≤ |(k • p) 0| + |p 0| := abs_sub _ _
        _ ≤ a + b := by simpa [add_comm] using add_le_add h₁ h₂
    have h' : |k.toAdd| ≤ ⌈a + b⌉ := by exact_mod_cast h.trans (Int.le_ceil _)
    exact abs_le.1 h'

/-- The reflection `(x, y) ↦ (x, -y)`, the differential of the glide reflection. -/
private def reflection : 𝔼² →ₗ[ℝ] 𝔼² :=
  Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis !![1, 0; 0, -1]

private theorem reflection_apply (p : 𝔼²) : reflection p = !₂[p 0, -p 1] := by
  ext i
  fin_cases i <;>
  simp [reflection, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem det_reflection : LinearMap.det reflection = -1 := by
  rw [reflection, LinearMap.det_toLin, Matrix.det_fin_two_of]
  norm_num

/-- The reflection as a continuous linear equivalence. -/
private def reflectionEquiv : 𝔼² ≃L[ℝ] 𝔼² :=
  (LinearEquiv.ofInvolutive reflection fun p ↦ by
    ext i
    fin_cases i <;> simp [reflection_apply]).toContinuousLinearEquiv

/-- The generator of the action reverses the standard orientation. -/
private theorem isOrientationReversingAt_smul (x : 𝔼²) :
    IsOrientationReversingAt (euclideanSpace 2) (euclideanSpace 2)
      (Multiplicative.ofAdd (1 : ℤ) • ·) x := by
  have hrev := isOrientationReversingAt_of_det_neg (euclideanSpace 2) reflectionEquiv
    (det_reflection.trans_lt (by norm_num)) x
  have hf : (fun p : 𝔼² ↦ Multiplicative.ofAdd (1 : ℤ) • p) =
      fun p ↦ reflectionEquiv p + !₂[1, 0] := by
    funext p
    have hr : reflectionEquiv p = !₂[p 0, -p 1] := reflection_apply p
    rw [hr]
    ext i
    fin_cases i
    · exact (smul_apply_zero _ p).trans (by simp)
    · exact (smul_apply_one _ p).trans (by simp)
  have hD : HasFDerivAt (fun p : 𝔼² ↦ Multiplicative.ofAdd (1 : ℤ) • p)
      (reflectionEquiv : 𝔼² →L[ℝ] 𝔼²) x := by
    rw [hf]
    exact reflectionEquiv.hasFDerivAt.add_const _
  -- The glide reflection and the reflection have the same differential.
  refine (isOrientationReversingAt_iff_of_coe_eq _ _ _ x reflectionEquiv
    hD.hasMFDerivAt.mfderiv.symm).2 ?_
  have h := (isOrientationReversingAt_iff_of_coe_eq _ _ _ x reflectionEquiv
    reflectionEquiv.hasFDerivAt.hasMFDerivAt.mfderiv.symm).1 hrev
  rw [orientationAt_euclideanSpace] at h ⊢
  rw [orientationAt_euclideanSpace] at h ⊢
  exact h

/-- **The flat open Möbius band carries no orientation.** The orbit space of the group generated by
the glide reflection `(x, y) ↦ (x + 1, -y)` of the plane is not orientable. -/
theorem isEmpty_orientation :
    IsEmpty (Manifold.Orientation 𝓘(ℝ, 𝔼²)
      (WithMetric (EuclideanOrbitSpace.metric (Multiplicative ℤ) 𝔼²)) (Fin 2)) := by
  rw [← not_nonempty_iff, EuclideanOrbitSpace.nonempty_orientation_iff]
  exact fun h ↦ not_isOrientationPreservingAt_and_isOrientationReversingAt _ _ _ _
    ⟨h (Multiplicative.ofAdd 1) 0, isOrientationReversingAt_smul 0⟩

end TauCeti.GlideReflection
