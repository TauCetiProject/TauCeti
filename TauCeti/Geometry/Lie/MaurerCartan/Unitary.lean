/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Lie.Subgroup.Unitary.GroupLieAlgebra
import TauCeti.Geometry.Lie.Tangent.Commutator
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The left Maurer–Cartan form of a closed subgroup of `U(n)`

For a closed subgroup `G` of the unitary matrix group `U(n) = Matrix.unitaryGroup n 𝕜` (over `ℝ`
or `ℂ`), the matrix inclusion `G → (Matrix n n 𝕜)ˣ` is a smooth Lie-group homomorphism. Applying
naturality of the left Maurer–Cartan form
(`ContMDiffMonoidMorphism.leftMaurerCartanForm_apply_mfderiv`) and evaluating the Maurer–Cartan
form of the ambient units `(Matrix n n 𝕜)ˣ` in matrix coordinates gives the matrix formulas:

* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_leftMaurerCartanForm`: under
  `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`, `θ_g(v) = g⋆ (dι_g v)`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_leftMaurerCartanForm`:
  pulling back along a differentiable map `O : M → G` gives `(O^* θ)_x v = O(x)⋆ (dO_x v)`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm`:
  pulling back along `O⁻¹` gives `((O⁻¹)^* θ)_x v = -(dO_x v) O(x)⋆`.

All manifold statements are stated with `Matrix.linftyOpTopologicalSpace` (the operator-norm
topology on matrices, matching `ClosedSubgroup.instLieGroup`).

## Main results

* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_leftMaurerCartanForm`: the left
  Maurer–Cartan form in matrix coordinates is `g⋆ dg`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_leftMaurerCartanForm`,
  `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm`:
  pullbacks of the left Maurer–Cartan form along `O` and `O⁻¹` in matrix coordinates.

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
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace ClosedSubgroup

/-- On the units of a complete real normed algebra `R`, the left Maurer–Cartan form at `u` is left
multiplication by `u⁻¹` in ambient coordinates. -/
private theorem leftMaurerCartanForm_units_apply {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (u : Rˣ) (v : TangentSpace 𝓘(ℝ, R) u) :
    (leftMaurerCartanForm 𝓘(ℝ, R) Rˣ).val u ![v] =
      ContinuousLinearMap.mul ℝ R ((u⁻¹ : Rˣ) : R) v := by
  rw [leftMaurerCartanForm_apply]
  let L : R →L[ℝ] R := ContinuousLinearMap.mul ℝ R ((u⁻¹ : Rˣ) : R)
  have hcomp : (Units.val : Rˣ → R) ∘ (u⁻¹ * ·) = L ∘ Units.val := by
    funext x
    simp [L]
  have h1 := mfderiv_comp (I := 𝓘(ℝ, R)) (I' := 𝓘(ℝ, R)) (I'' := 𝓘(ℝ, R)) u
    (Units.hasMFDerivAt_val (𝕜 := ℝ) (u⁻¹ * u)).mdifferentiableAt
    ((contMDiff_mul_left (I := 𝓘(ℝ, R)) (n := ∞) (a := u⁻¹) u).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp (I := 𝓘(ℝ, R)) (I' := 𝓘(ℝ, R)) (I'' := 𝓘(ℝ, R)) u
    L.mdifferentiableAt (Units.hasMFDerivAt_val (𝕜 := ℝ) u).mdifferentiableAt
  rw [hcomp, (Units.hasMFDerivAt_val (𝕜 := ℝ) (u⁻¹ * u)).mfderiv] at h1
  rw [(Units.hasMFDerivAt_val (𝕜 := ℝ) u).mfderiv, ContinuousLinearMap.mfderiv_eq] at h2
  exact congrArg (fun T ↦ T v) (h1.symm.trans h2)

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
  let φ : ContMDiffMonoidMorphism IG 𝓘(ℝ, Matrix n n 𝕜) ∞ G (Matrix n n 𝕜)ˣ :=
    ⟨Unitary.toUnits.comp G.subtype,
      ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
        (contMDiff_subtypeVal_subtypeVal G)⟩
  have hnat := φ.leftMaurerCartanForm_apply_mfderiv g v
  rw [leftMaurerCartanForm_units_apply] at hnat
  have hnat' : ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) ((φ g)⁻¹ : (Matrix n n 𝕜)ˣ)
        (mfderiv IG 𝓘(ℝ, Matrix n n 𝕜) φ g v) =
      mfderiv IG 𝓘(ℝ, Matrix n n 𝕜) φ 1 ((leftMaurerCartanForm IG G).val g ![v]) :=
    hnat.trans (φ.toMonoidHom.groupLieAlgebraMap_apply (I := 𝓘(ℝ, Matrix n n 𝕜)) IG _)
  have hderiv (k : G) (w : TangentSpace IG k) :
      (mfderiv IG 𝓘(ℝ, Matrix n n 𝕜) φ k w : Matrix n n 𝕜) =
        mvfderiv IG (fun h : G ↦ ((h : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) k w := by
    have hcomp : (fun h : G ↦ ((h : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) = Units.val ∘ φ :=
      rfl
    have hc := mfderiv_comp (I := IG) (I' := 𝓘(ℝ, Matrix n n 𝕜)) (I'' := 𝓘(ℝ, Matrix n n 𝕜)) k
      (Units.hasMFDerivAt_val (𝕜 := ℝ) (φ k)).mdifferentiableAt
      ((φ.contMDiff_toFun k).mdifferentiableAt (by simp))
    rw [← hcomp, (Units.hasMFDerivAt_val (𝕜 := ℝ) (φ k)).mfderiv] at hc
    exact (congrArg (fun T ↦ T w) hc.symm).trans
      (mvfderiv_apply_eq_mfderiv_apply (I := IG)
        (f := fun h : G ↦ ((h : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) k w).symm
  refine (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply _).trans <|
    (hderiv 1 _).symm.trans <| hnat'.symm.trans ?_
  refine (congrArg (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) ((φ g)⁻¹ : (Matrix n n 𝕜)ˣ))
    (hderiv g v)).trans ?_
  have hinv : (((φ g)⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = star (g : Matrix n n 𝕜) :=
    Unitary.val_inv_toUnits_apply g.val
  exact congrArg (· * _) hinv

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
