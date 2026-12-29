/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Adjoint.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Symplectic.SpecialLinear
import TauCeti.Geometry.Lie.Adjoint.Units.LieMap
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# The Lie algebra of the native special linear group

The real Lie algebra of `Matrix.SpecialLinearGroup n 𝕜`, for an `RCLike` field `𝕜`, is
Mathlib's trace-zero algebra `LieAlgebra.SpecialLinear.sl n 𝕜` with scalars restricted to `ℝ`.
The group retains its native analytic charts and subspace topology. Its coordinate equivalence
is characterized by the real Lie differential of the original inclusion into the general linear
group.

The target uses the canonical `RestrictScalars` type synonym. For `𝕜 = ℂ`, this is the
underlying real Lie algebra of the complex trace-zero algebra. The empty and singleton
index types give trivial groups.

In matrix coordinates the adjoint action is conjugation: the differential at the identity of the
matrix inclusion carries `Ad_g X` to `g X g⁻¹`.

Matrix statements use the `L∞` operator norm. Enable `open scoped Matrix.Norms.Operator` and
`attribute [local instance] Matrix.linftyOpTopologicalSpace` when using them.

## Main declarations

* `Matrix.SpecialLinearGroup.toGLRealSmoothHom`: the real smooth inclusion into the general
  linear group.
* `Matrix.SpecialLinearGroup.toGLRealSmoothHom_apply`: the inclusion on group elements.
* `Matrix.SpecialLinearGroup.lieAlgebraLieEquiv`: the real Lie algebra is the trace-zero algebra.
* `Matrix.SpecialLinearGroup.coe_lieAlgebraLieEquiv_apply`: the inclusion differential formula.
* `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`: for `𝕜 = ℝ`, the Lie algebra is `𝔰𝔩_n(ℝ)`
  itself, with `Matrix.SpecialLinearGroup.coe_realLieAlgebraLieEquiv_apply`.
* `Matrix.SpecialLinearGroup.isSemisimple_leftInvariantDerivation`: the Lie algebra of `SL_n(ℝ)` is
  semisimple.
* `Matrix.SpecialLinearGroup.isSimple_leftInvariantDerivation_two`: the Lie algebra of `SL₂(ℝ)` is
  simple.
* `Matrix.SpecialLinearGroup.mvfderiv_subtypeVal_adjointContinuousLinearMap`: the adjoint action
  in matrix coordinates is conjugation.
* `Matrix.SpecialLinearGroup.coe_lieAlgebraLieEquiv_Ad` and
  `Matrix.SpecialLinearGroup.coe_realLieAlgebraLieEquiv_Ad`: the same statement on left-invariant
  derivations, for `SL_n(𝕜)` as a real Lie group and for `SL_n(ℝ)`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222
  (2015), Proposition 3.23 (the special linear Lie algebra) and Theorem 3.28
  (the Lie differential of a homomorphism).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Theorem 20.12 (closed subgroups).
-/

public section

open Set Manifold TauCeti TauCeti.Lie Matrix
open scoped Manifold ContDiff Matrix.Norms.Operator

noncomputable section

namespace Matrix.SpecialLinearGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable (n : Type*) [Fintype n] [DecidableEq n] (𝕜 : Type*) [RCLike 𝕜]

local notation "E" => Model n 𝕜
local notation "S" => SpecialLinearGroup n 𝕜

/-- The real smooth inclusion of the native special linear group into the general linear group. -/
def toGLRealSmoothHom :
    ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, Matrix n n 𝕜) ∞ S (GL n 𝕜) :=
  ContinuousMonoidHom.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, Matrix n n 𝕜)
    ⟨(toGL : S →* GL n 𝕜), continuous_toGL⟩

/-- The real smooth inclusion is the original `SpecialLinearGroup.toGL`. -/
@[simp]
theorem toGLRealSmoothHom_apply (A : S) : toGLRealSmoothHom n 𝕜 A = toGL A := by
  rw [toGLRealSmoothHom, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
  -- The continuous wrapper retains its `toMonoidHom` field.
  rfl

local notation "K" => MonoidHom.range (toGL : S →* GL n 𝕜)
local notation "V" => LieSubalgebra.toSubmodule
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) K)

private def closedData : EmbeddedLieSubgroupData 𝓘(ℝ, Matrix n n 𝕜) K V :=
  EmbeddedLieSubgroupData.ofIsClosed isClosed_range_toGL

private local instance : ChartedSpace V K := (closedData n 𝕜).chartedSpace
private local instance : LieGroup 𝓘(ℝ, V) ∞ K := (closedData n 𝕜).lieGroup

private def comparisonMulEquiv : S ≃* K :=
  MonoidHom.ofInjective toGL_injective

@[fun_prop]
private theorem continuous_comparison : Continuous (comparisonMulEquiv n 𝕜) := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  exact continuous_toGL.congr fun A ↦ (MonoidHom.ofInjective_apply toGL_injective).symm

@[fun_prop]
private theorem continuous_comparison_symm : Continuous (comparisonMulEquiv n 𝕜).symm := by
  apply isEmbedding_toGL.continuous_iff.mpr
  exact continuous_subtypeVal.congr fun A ↦
    (MonoidHom.apply_ofInjective_symm toGL_injective A).symm

private def comparisonDiffeomorph : S ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, V)⟯ K :=
  ContinuousMulEquiv.toDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, V)
    { toMulEquiv := comparisonMulEquiv n 𝕜
      continuous_toFun := continuous_comparison n 𝕜
      continuous_invFun := continuous_comparison_symm n 𝕜 }

private def comparisonSmoothHom :
    ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ S K :=
  ContinuousMonoidHom.toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, V)
    ⟨(comparisonMulEquiv n 𝕜).toMonoidHom, continuous_comparison n 𝕜⟩

private def nativeToClosedLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, E) S ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, V) K :=
  lieEquivOfIsLocalDiffeomorphAt (comparisonSmoothHom n 𝕜)
    (by
      have h := (comparisonDiffeomorph n 𝕜).isLocalDiffeomorph 1
      rw [comparisonDiffeomorph, ContinuousMulEquiv.coe_toDiffeomorph] at h
      rw [comparisonSmoothHom, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
      exact h)

private def slInclusionEquiv :
    RestrictScalars ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜) ≃ₗ⁅ℝ⁆
      ((LieAlgebra.SpecialLinear.sl n 𝕜).restrictScalarsIncl ℝ).range :=
  LieEquiv.ofInjective _ ((LieAlgebra.SpecialLinear.sl n 𝕜).restrictScalarsIncl_injective ℝ)

private def slCoordinateEquiv :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) K ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜) :=
  ((unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).ofSubalgebras _ _
    (unitsLieAlgebraLieEquiv_map_lieSubalgebraOfSubgroup_range_toGL (n := n) (𝕂 := 𝕜))).trans
      (slInclusionEquiv n 𝕜).symm

/-- The real Lie algebra of the native special linear group is the underlying real
Lie algebra of Mathlib's trace-zero matrices. -/
def lieAlgebraLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, E) S ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜) :=
  (nativeToClosedLieEquiv n 𝕜).trans
    ((closedData n 𝕜).lieEquivLieSubalgebraOfSubgroup.trans (slCoordinateEquiv n 𝕜))

private theorem comparison_comp_inclusion :
    (closedData n 𝕜).subtypeVal.comp (comparisonSmoothHom n 𝕜) =
      toGLRealSmoothHom n 𝕜 := by
  apply DFunLike.ext
  intro A
  rw [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
    (closedData n 𝕜).subtypeVal_apply, toGLRealSmoothHom_apply]
  rw [comparisonSmoothHom, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
  exact MonoidHom.ofInjective_apply toGL_injective

private theorem slCoordinateEquiv_apply
    (X : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) K) :
    (RestrictScalars.addEquiv ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜)
      (slCoordinateEquiv n 𝕜 X) : Matrix n n 𝕜) = unitsLieAlgebraLieEquiv X := by
  have h := congrArg Subtype.val ((slInclusionEquiv n 𝕜).apply_symm_apply
    ((unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).ofSubalgebras _ _
      (unitsLieAlgebraLieEquiv_map_lieSubalgebraOfSubgroup_range_toGL
        (n := n) (𝕂 := 𝕜)) X))
  simpa only [slCoordinateEquiv, LieEquiv.trans_apply, slInclusionEquiv,
    LieEquiv.ofInjective_apply, LieSubalgebra.restrictScalarsIncl_apply,
    LieEquiv.ofSubalgebras_apply] using h

/-- In matrix coordinates, the native special linear Lie equivalence is the real
differential of the original inclusion into the general linear group. -/
@[simp]
theorem coe_lieAlgebraLieEquiv_apply (D : LeftInvariantDerivation 𝓘(ℝ, E) S) :
    (RestrictScalars.addEquiv ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜)
      (lieAlgebraLieEquiv n 𝕜 D) : Matrix n n 𝕜) =
      unitsLieAlgebraLieEquiv (lieMap (toGLRealSmoothHom n 𝕜) D) := by
  simp only [lieAlgebraLieEquiv, LieEquiv.trans_apply]
  rw [slCoordinateEquiv_apply, (closedData n 𝕜).lieEquivLieSubalgebraOfSubgroup_apply,
    (closedData n 𝕜).lieMapSubtypeVal_apply]
  have hnative : nativeToClosedLieEquiv n 𝕜 D = lieMap (comparisonSmoothHom n 𝕜) D :=
    lieEquivOfIsLocalDiffeomorphAt_apply (comparisonSmoothHom n 𝕜) _ D
  rw [hnative]
  have hcomp := DFunLike.congr_fun
    (lieMap_comp (comparisonSmoothHom n 𝕜) (closedData n 𝕜).subtypeVal) D
  rw [comparison_comp_inclusion] at hcomp
  exact congrArg (unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)) hcomp.symm

variable {n 𝕜} in
/-- **The adjoint action of `SL_n(𝕜)`, as a real Lie group, is conjugation**: in the matrix
coordinates of `Matrix.SpecialLinearGroup.lieAlgebraLieEquiv`, `Ad g` is `X ↦ g X g⁻¹`. -/
@[simp high]
theorem coe_lieAlgebraLieEquiv_Ad (g : S) (D : LeftInvariantDerivation 𝓘(ℝ, E) S) :
    (RestrictScalars.addEquiv ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜)
      (lieAlgebraLieEquiv n 𝕜 (Ad (I := 𝓘(ℝ, E)) g D)) : Matrix n n 𝕜) =
      (g : Matrix n n 𝕜) * (RestrictScalars.addEquiv ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜)
        (lieAlgebraLieEquiv n 𝕜 D)).val * ((g⁻¹ : S) : Matrix n n 𝕜) := by
  -- The coordinates are the differential of the inclusion into `GL_n(𝕜)`.
  have h (D : LeftInvariantDerivation 𝓘(ℝ, E) S) :
      (RestrictScalars.addEquiv ℝ 𝕜 (LieAlgebra.SpecialLinear.sl n 𝕜)
        (lieAlgebraLieEquiv n 𝕜 D) : Matrix n n 𝕜) =
      ContinuousMonoidHom.unitsLieMap 𝓘(ℝ, E) ⟨(toGL : S →* GL n 𝕜), continuous_toGL⟩ D := by
    rw [coe_lieAlgebraLieEquiv_apply, ContinuousMonoidHom.unitsLieMap_apply,
      ContinuousMonoidHom.lieMap_def, unitsLieAlgebraLieEquiv_apply, toGLRealSmoothHom]
  have hf (x : S) : (⟨(toGL : S →* GL n 𝕜), continuous_toGL⟩ : S →ₜ* GL n 𝕜) x = toGL x := by
    rw [← toGLRealSmoothHom_apply, toGLRealSmoothHom,
      ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
  rw [h, h, ContinuousMonoidHom.unitsLieMap_Ad]
  simp only [hf, ← map_inv, coe_GL_coe_matrix]

/-- The real Lie algebra of the real special linear group is `𝔰𝔩_n(ℝ)`, without the restriction of
scalars from `ℝ` to `ℝ` in `Matrix.SpecialLinearGroup.lieAlgebraLieEquiv`. -/
def realLieAlgebraLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialLinear.sl n ℝ :=
  (lieAlgebraLieEquiv n ℝ).trans
    ((slInclusionEquiv n ℝ).trans
      (LieEquiv.ofEq _ _ <| congrArg _ <| LieSubalgebra.ext _ _ fun x ↦
        (LieAlgebra.SpecialLinear.sl n ℝ).mem_range_restrictScalarsIncl ℝ x))

/-- In matrix coordinates, `Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv` is the real
differential of the inclusion into the general linear group. -/
@[simp]
theorem coe_realLieAlgebraLieEquiv_apply
    (D : LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ)) :
    ((realLieAlgebraLieEquiv n D : LieAlgebra.SpecialLinear.sl n ℝ) : Matrix n n ℝ) =
      unitsLieAlgebraLieEquiv (lieMap (toGLRealSmoothHom n ℝ) D) := by
  simp only [realLieAlgebraLieEquiv, LieEquiv.trans_apply, LieEquiv.ofEq_apply, slInclusionEquiv,
    LieEquiv.ofInjective_apply, LieSubalgebra.restrictScalarsIncl_apply]
  exact coe_lieAlgebraLieEquiv_apply n ℝ D

variable {n} in
/-- **The adjoint action of `SL_n(ℝ)` is conjugation**: in the matrix coordinates of
`Matrix.SpecialLinearGroup.realLieAlgebraLieEquiv`, `Ad g` is `X ↦ g X g⁻¹`. -/
@[simp high]
theorem coe_realLieAlgebraLieEquiv_Ad (g : SpecialLinearGroup n ℝ)
    (D : LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ)) :
    ((realLieAlgebraLieEquiv n (Ad (I := 𝓘(ℝ, Model n ℝ)) g D) : LieAlgebra.SpecialLinear.sl n ℝ) :
        Matrix n n ℝ) =
      (g : Matrix n n ℝ) * (realLieAlgebraLieEquiv n D : LieAlgebra.SpecialLinear.sl n ℝ).val *
        ((g⁻¹ : SpecialLinearGroup n ℝ) : Matrix n n ℝ) := by
  simpa only [coe_lieAlgebraLieEquiv_apply, ← coe_realLieAlgebraLieEquiv_apply] using
    coe_lieAlgebraLieEquiv_Ad g D

/-- The Lie algebra of `SL_n(ℝ)` is semisimple. -/
instance isSemisimple_leftInvariantDerivation :
    LieAlgebra.IsSemisimple ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Model n ℝ) (SpecialLinearGroup n ℝ)) :=
  have := (realLieAlgebraLieEquiv n).symm.isKilling
  inferInstance

/-- The Lie algebra of `SL₂(ℝ)` is simple. -/
instance isSimple_leftInvariantDerivation_two :
    LieAlgebra.IsSimple ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Model (Fin 2) ℝ) (SpecialLinearGroup (Fin 2) ℝ)) :=
  (realLieAlgebraLieEquiv (Fin 2)).isSimple_iff.mpr inferInstance

variable {n 𝕜} in
/-- **The adjoint action of the special linear group is conjugation.** The differential at the
identity of the matrix inclusion carries `Ad_g X` to `g X g⁻¹`. -/
theorem mvfderiv_subtypeVal_adjointContinuousLinearMap (g : S)
    (X : GroupLieAlgebra 𝓘(𝕜, E) S) :
    mvfderiv 𝓘(𝕜, E) (fun A : S ↦ (A : Matrix n n 𝕜)) 1
        (adjointContinuousLinearMap (I := 𝓘(𝕜, E)) g X) =
      (g : Matrix n n 𝕜) * mvfderiv 𝓘(𝕜, E) (fun A : S ↦ (A : Matrix n n 𝕜)) 1 X *
        ((g⁻¹ : S) : Matrix n n 𝕜) :=
  (coeMonoidHom (ι := n) (R := 𝕜)).mvfderiv_adjointContinuousLinearMap g X

end Matrix.SpecialLinearGroup
