/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
public import TauCeti.Geometry.Manifold.Riemannian.EuclideanOrbitSpace.Orientation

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

/-- The `k`-th power `(x, y) ↦ (x + k, (-1)ᵏ y)` of the glide reflection `(x, y) ↦ (x + 1, -y)`. -/
def glide (k : ℤ) (p : 𝔼²) : 𝔼² := !₂[p 0 + k, ((k.negOnePow : ℤ) : ℝ) * p 1]

@[simp]
theorem glide_apply_zero (k : ℤ) (p : 𝔼²) : glide k p 0 = p 0 + k := by
  simp [glide]

@[simp]
theorem glide_apply_one (k : ℤ) (p : 𝔼²) :
    glide k p 1 = ((k.negOnePow : ℤ) : ℝ) * p 1 := by
  simp [glide]

theorem glide_zero (p : 𝔼²) : glide 0 p = p := by
  ext i
  fin_cases i <;> simp

theorem glide_add (k l : ℤ) (p : 𝔼²) : glide (k + l) p = glide k (glide l p) := by
  ext i
  fin_cases i
  · simp [add_assoc, add_comm (k : ℝ)]
  · simp [Int.negOnePow_add, mul_assoc]

/-- The action of `ℤ`, written multiplicatively, on the Euclidean plane by the powers
`(x, y) ↦ (x + k, (-1)ᵏ y)` of a glide reflection. -/
@[instance_reducible]
def action : MulAction (Multiplicative ℤ) 𝔼² where
  smul k p := glide k.toAdd p
  -- By the definition of `Multiplicative`, `toAdd` sends `1` to `0` and products to sums.
  one_smul := glide_zero
  mul_smul k l := glide_add k.toAdd l.toAdd

attribute [local instance] action

theorem smul_def (k : Multiplicative ℤ) (p : 𝔼²) : k • p = glide k.toAdd p := (rfl)

theorem smul_apply_zero (k : Multiplicative ℤ) (p : 𝔼²) : (k • p) 0 = p 0 + k.toAdd := by
  rw [smul_def, glide_apply_zero]

theorem smul_apply_one (k : Multiplicative ℤ) (p : 𝔼²) :
    (k • p) 1 = ((k.toAdd.negOnePow : ℤ) : ℝ) * p 1 := by
  rw [smul_def, glide_apply_one]

/-- The glide reflection acts by isometries. -/
local instance instIsIsometricSMul : IsIsometricSMul (Multiplicative ℤ) 𝔼² where
  isometry_smul k := Isometry.of_dist_eq fun p q ↦ by
    have h : ((k.toAdd.negOnePow : ℤ) : ℝ) ^ 2 = 1 := by
      rw [sq]
      exact_mod_cast Int.units_coe_mul_self k.toAdd.negOnePow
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

/-- The generator of the action reverses the standard orientation: its differential is the
reflection, which has determinant `-1`. -/
private theorem isOrientationReversingAt_smul (x : 𝔼²) :
    IsOrientationReversingAt (euclideanSpace 2) (euclideanSpace 2)
      (Multiplicative.ofAdd (1 : ℤ) • ·) x := by
  have hf : (fun p : 𝔼² ↦ Multiplicative.ofAdd (1 : ℤ) • p) =
      fun p ↦ reflection.toContinuousLinearMap p + !₂[1, 0] := by
    funext p
    ext i
    fin_cases i <;> simp [smul_def, reflection_apply]
  have hD : fderiv ℝ (fun p : 𝔼² ↦ Multiplicative.ofAdd (1 : ℤ) • p) x =
      reflection.toContinuousLinearMap := by
    rw [hf]
    exact (reflection.toContinuousLinearMap.hasFDerivAt.add_const !₂[1, 0]).fderiv
  refine isOrientationReversingAt_of_det_fderiv_neg _ ?_
  rw [hD, LinearMap.det_toContinuousLinearMap, det_reflection]
  norm_num

/-- **The flat open Möbius band carries no orientation.** The orbit space of the group generated by
the glide reflection `(x, y) ↦ (x + 1, -y)` of the plane is not orientable. -/
theorem isEmpty_orientation :
    IsEmpty (Manifold.Orientation 𝓘(ℝ, 𝔼²)
      (WithMetric (EuclideanOrbitSpace.metric (Multiplicative ℤ) 𝔼²)) (Fin 2)) := by
  rw [← not_nonempty_iff, EuclideanOrbitSpace.nonempty_orientation_iff (euclideanSpace 2)]
  exact fun h ↦ not_isOrientationPreservingAt_and_isOrientationReversingAt _ _ _ _
    ⟨h (Multiplicative.ofAdd 1) 0, isOrientationReversingAt_smul 0⟩

end TauCeti.GlideReflection
