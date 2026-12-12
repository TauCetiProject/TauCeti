/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan.Unitary
public import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The left Maurer–Cartan form of a closed subgroup of `U(n)`

For a closed subgroup `G` of the unitary matrix group `U(n) = Matrix.unitaryGroup n 𝕜` (over `ℝ`
or `ℂ`), the inclusion `G → Matrix.unitaryGroup n 𝕜` is a smooth Lie-group homomorphism. Naturality
and the Maurer–Cartan formula for the full unitary group give the following formulas in matrix
coordinates:

* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_leftMaurerCartanForm`: under
  `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, `θ_g(v) = g⋆ (dι_g v)`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_leftMaurerCartanForm`:
  pulling back along a differentiable map `O : M → G` gives `(O^* θ)_x v = O(x)⋆ (dO_x v)`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm`:
  pulling back along `O⁻¹` gives `((O⁻¹)^* θ)_x v = -(dO_x v) O(x)⋆`.

All manifold statements are stated with `Matrix.linftyOpTopologicalSpace` (the operator-norm
topology on matrices, matching `ClosedSubgroup.instLieGroup`).

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3–3.4 and 3.7.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4.
-/

public section

noncomputable section

open Manifold TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
  (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- **The left Maurer–Cartan form in matrix coordinates**: `θ_g(v) = g⋆ (dι_g v)`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_leftMaurerCartanForm (g : G)
    (v : TangentSpace
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) g) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        ((leftMaurerCartanForm
          𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
          G).val g ![v]) : Matrix n n 𝕜) =
      star (g : Matrix n n 𝕜) *
        mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
          (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) g v := by
  let IG := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
  let IU := Unitary.model (Matrix n n 𝕜)
  let φ : ContMDiffMonoidMorphism IG IU ∞ G (Matrix.unitaryGroup n 𝕜) :=
    ⟨G.subtype, Unitary.contMDiff_iff.mpr (contMDiff_subtypeVal_subtypeVal G)⟩
  have hnat := φ.leftMaurerCartanForm_apply_mfderiv g v
  have hone (ξ : GroupLieAlgebra IG G) :
      (Unitary.lieAlgebraEquiv (Matrix n n 𝕜)
          (φ.toMonoidHom.groupLieAlgebraMap IG IU ξ) : Matrix n n 𝕜) =
        (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) := by
    have hmap := φ.toMonoidHom.groupLieAlgebraMap_apply (I := IU) IG ξ
    have hcomp := mvfderiv_comp_apply_of_eq (f := (φ : G → Matrix.unitaryGroup n 𝕜))
      (g := Subtype.val) 1 (Unitary.contMDiff_val.mdifferentiableAt (by simp))
      ((φ.contMDiff_toFun 1).mdifferentiableAt (by simp)) (map_one φ) ξ
    exact (Unitary.coe_lieAlgebraEquiv_apply _).trans <|
      (congrArg (mvfderiv IU Subtype.val 1) hmap).trans <| hcomp.symm.trans <|
        (G.matrixInclusionDeriv_apply ξ).symm.trans
          (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply ξ).symm
  refine (hone _).symm.trans <| (congrArg
    (fun ξ ↦ (Unitary.lieAlgebraEquiv (Matrix n n 𝕜) ξ : Matrix n n 𝕜)) hnat.symm).trans ?_
  exact (Unitary.coe_lieAlgebraEquiv_leftMaurerCartanForm_apply_mfderiv
    ((φ.contMDiff_toFun g).mdifferentiableAt (by simp)) v)

section Pullback

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
  [ChartedSpace HM M]

/-- **Pullback of the left Maurer–Cartan form along `O : M → G`**: in matrix coordinates,
`(O^* θ)_x v = O(x)⋆ (dO_x v)`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_leftMaurerCartanForm {O : M → G}
    {x : M}
    (hO : MDifferentiableAt IM
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) O x)
    (v : TangentSpace IM x) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (mpullback IM
          𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) O
          (leftMaurerCartanForm
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
            G).val x ![v]) : Matrix n n 𝕜) =
      star (O x : Matrix n n 𝕜) *
        mvfderiv IM (fun y ↦ ((O y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) x v := by
  let IG := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
  rw [mpullback_apply_one, coe_groupLieAlgebraEquivMatrixLieAlgebra_leftMaurerCartanForm,
    mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply]
  have hval : MDifferentiableAt IG 𝓘(ℝ, Matrix n n 𝕜)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) (O x) :=
    (contMDiff_subtypeVal_subtypeVal G).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (I := IM) (I' := IG) (I'' := 𝓘(ℝ, Matrix n n 𝕜)) x hval hO
  exact congrArg (star (O x : Matrix n n 𝕜) * ·) (congrArg (fun T ↦ T v) hc.symm)

/-- **Pullback of the left Maurer–Cartan form along `O⁻¹`**: in matrix coordinates,
`((O⁻¹)^* θ)_x v = -(dO_x v) O(x)⋆`, minus the right Maurer–Cartan form of `O`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm {O : M → G}
    {x : M}
    (hO : MDifferentiableAt IM
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) O x)
    (v : TangentSpace IM x) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (mpullback IM
          𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
          (fun y ↦ (O y)⁻¹)
          (leftMaurerCartanForm
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
            G).val x ![v]) : Matrix n n 𝕜) =
      -(mvfderiv IM (fun y ↦ ((O y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) x v *
        star (O x : Matrix n n 𝕜)) := by
  let IG := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
  have hOinv : MDifferentiableAt IM IG (fun y ↦ (O y)⁻¹) x :=
    ((contMDiff_inv (I := IG) (n := ∞) (O x)).mdifferentiableAt (by simp)).comp x hO
  rw [coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_leftMaurerCartanForm G hOinv v]
  have hvalO : MDifferentiableAt IM 𝓘(ℝ, Matrix n n 𝕜)
      (fun y ↦ ((O y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) x :=
    ((contMDiff_subtypeVal_subtypeVal G).mdifferentiableAt (by simp)).comp x hO
  have hvalOinv : MDifferentiableAt IM 𝓘(ℝ, Matrix n n 𝕜)
      (fun y ↦ ((((O y)⁻¹ : G) : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) x :=
    ((contMDiff_subtypeVal_subtypeVal G).mdifferentiableAt (by simp)).comp x hOinv
  have hmul : (fun y ↦ ((O y : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) *
        (fun y ↦ ((((O y)⁻¹ : G) : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) =ᶠ[𝓝 x] 1 :=
    Filter.Eventually.of_forall fun y ↦ by
      simp [Pi.mul_apply, InvMemClass.coe_inv, Matrix.UnitaryGroup.inv_val,
        Unitary.mul_star_self_of_mem]
  have hmul' : ((((O x)⁻¹ : G) : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) *
      ((O x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = 1 := by
    simp [Matrix.UnitaryGroup.inv_val, Unitary.star_mul_self_of_mem]
  rw [mvfderiv_apply_eq_neg_mul_mul_of_mul_eq_one hvalO hvalOinv hmul hmul' v]
  simp only [InvMemClass.coe_inv, Matrix.UnitaryGroup.inv_val, star_star, mul_neg, ← mul_assoc,
    Unitary.mul_star_self_of_mem (O x).val.property, one_mul]

end Pullback

end ClosedSubgroup
