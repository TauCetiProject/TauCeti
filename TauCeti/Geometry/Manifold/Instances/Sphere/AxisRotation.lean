/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.AxisRotation
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# The rotations of the two-sphere about an axis

The unit circle `Circle ⊆ ℂ` acts on the unit sphere `S² ⊆ ℝ³` by rotating about the first
coordinate axis: `z • x = axisRotate z x` fixes the height `x₀` and multiplies `x₁ + i x₂` by `z`
(`TauCeti.SphereRotation.coe_smul`). Since the choice of axis is not canonical, the action, its
smoothness and its effectiveness are scoped instances in the namespace `TauCeti.SphereRotation`.

A rotation other than the identity fixes exactly the two poles `±e₀`, the points of height `±1`
(`TauCeti.SphereRotation.smul_eq_self_iff`, `TauCeti.SphereRotation.mem_fixedPoints_iff`). Every
other point has trivial stabilizer (`TauCeti.SphereRotation.stabilizer_eq_bot_iff`), and the
action is effective (`TauCeti.SphereRotation.instFaithfulSMul`).

## Main results

* `TauCeti.SphereRotation.smul_eq_self_iff`: a rotation fixes a point exactly when it is the
  identity or the point is a pole.
* `TauCeti.SphereRotation.mem_fixedPoints_iff`, `TauCeti.SphereRotation.stabilizer_eq_bot_iff`:
  the fixed points are the poles, and the action is free elsewhere.
-/

public section

noncomputable section

open Metric Module
open scoped Manifold ContDiff

namespace TauCeti.SphereRotation

attribute [local instance] finrank_real_complex_fact' finrank_euclideanSpace_fin_succ_fact

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-! ### The action of the circle on the sphere -/

/-- The circle acts on the unit sphere of `ℝ³` by rotating about the first coordinate axis: `z`
acts as `axisRotate z`. -/
scoped instance instSMul : SMul Circle S² where
  smul z x := ⟨axisRotate z x, by
    rw [mem_sphere_zero_iff_norm, norm_axisRotate (Circle.norm_coe z), ← mem_sphere_zero_iff_norm]
    exact x.property⟩

/-- The circle element `z` acts on the sphere as the rotation `axisRotate z` about the first axis.
-/
@[simp]
theorem coe_smul (z : Circle) (x : S²) : ((z • x : S²) : ℝ³) = axisRotate z x :=
  (rfl)

/-- The rotations about the first axis form an action of the circle on the sphere. -/
scoped instance instMulAction : MulAction Circle S² where
  one_smul x := Subtype.ext <| by simp
  mul_smul z z' x := Subtype.ext <| by simp [axisRotate_mul]

/-- The rotation `(z, x) ↦ z • x` of the sphere is jointly smooth. -/
scoped instance instContMDiffSMul : ContMDiffSMul (𝓡 1) (𝓡 2) ∞ Circle S² where
  contMDiff_smul := by
    have hz : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle ↦ (z : ℂ) := contMDiff_coe_sphere
    refine ((contDiff_axisRotate.contMDiff.comp
      ((hz.comp contMDiff_fst).prodMk_space
        (contMDiff_coe_sphere.comp contMDiff_snd))).codRestrict_sphere fun p ↦ ?_).congr
          fun p ↦ Subtype.ext (coe_smul p.1 p.2)
    exact (p.1 • p.2).property

/-- The rotations preserve the height `x₀`. -/
theorem coe_smul_apply_zero (z : Circle) (x : S²) : ((z • x : S²) : ℝ³) 0 = (x : ℝ³) 0 := by
  rw [coe_smul, axisRotate_apply_zero]

/-! ### Poles, fixed points and stabilizers -/

/-- **A rotation fixes a point exactly when it is the identity or the point is a pole**, a point of
height `±1`. -/
theorem smul_eq_self_iff {z : Circle} {x : S²} : z • x = x ↔ z = 1 ∨ |(x : ℝ³) 0| = 1 := by
  rw [← EuclideanSpace.apply_one_eq_zero_and_apply_two_eq_zero_iff_of_mem_sphere x.property,
    ← Subtype.coe_inj, coe_smul, axisRotate_eq_self_iff]
  by_cases hx : (x : ℝ³) 1 = 0 ∧ (x : ℝ³) 2 = 0
  · simp [hx, Complex.ext_iff]
  · have hz : (⟨(x : ℝ³) 1, (x : ℝ³) 2⟩ : ℂ) ≠ 0 := fun h ↦
      hx ⟨congr_arg Complex.re h, congr_arg Complex.im h⟩
    simp [hx, mul_eq_right₀ hz, Circle.coe_eq_one]

/-- **The fixed points of the rotations are the poles**, the two points of height `±1`. -/
theorem mem_fixedPoints_iff {x : S²} : x ∈ MulAction.fixedPoints Circle S² ↔ |(x : ℝ³) 0| = 1 := by
  refine ⟨fun h ↦ ?_, fun h z ↦ smul_eq_self_iff.2 (.inr h)⟩
  obtain ⟨z, hz⟩ := exists_ne (1 : Circle)
  exact (smul_eq_self_iff.1 (h z)).resolve_left hz

/-- **The rotations act freely away from the poles**: a point has trivial stabilizer exactly when
its height lies strictly between `-1` and `1`. -/
theorem stabilizer_eq_bot_iff {x : S²} : MulAction.stabilizer Circle x = ⊥ ↔ |(x : ℝ³) 0| < 1 := by
  have hle : |(x : ℝ³) 0| ≤ 1 :=
    (PiLp.norm_apply_le (x : ℝ³) 0).trans (norm_eq_of_mem_sphere x).le
  rw [lt_iff_le_and_ne, and_iff_right hle, Subgroup.eq_bot_iff_forall]
  refine ⟨fun h hx ↦ ?_, fun hx z hz ↦ (smul_eq_self_iff.1 hz).resolve_right hx⟩
  obtain ⟨z, hz⟩ := exists_ne (1 : Circle)
  exact hz (h z (smul_eq_self_iff.2 (.inr hx)))

/-- The point `e₁` of the sphere, on the equator. -/
private def equatorPoint : S² :=
  ⟨EuclideanSpace.single 1 1, by simp⟩

/-- **The rotations act effectively**: only the identity fixes every point of the sphere. -/
scoped instance instFaithfulSMul : FaithfulSMul Circle S² where
  eq_of_smul_eq_smul {z w} h := by
    have hz : (z / w) • equatorPoint = equatorPoint := by
      rw [div_eq_mul_inv, mul_smul, h, smul_inv_smul]
    exact div_eq_one.1 <| (smul_eq_self_iff.1 hz).resolve_right (by simp [equatorPoint])

end TauCeti.SphereRotation
