/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary.Special
public import TauCeti.Geometry.Lie.Adjoint.Conjugation
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special
import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialUnitary
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Lie.Subgroup.Unitary.TangentSpace
import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Basic

/-!
# The tangent spaces of the special unitary group

The special unitary group `SU(n) = Matrix.specialUnitaryGroup n 𝕜`, over `ℝ` or `ℂ`, carries the
native smooth Lie-group structure of `TauCeti.Geometry.Manifold.Instances.Unitary.Special`, for
which the inclusion into the matrices is a smooth embedding. This file identifies the image of its
tangent space at `A` under the differential of that inclusion: it is the subspace `A 𝔰𝔲(n)` of the
matrices, where `𝔰𝔲(n)` is the Lie algebra of trace-free skew-Hermitian matrices. Equivalently, a
matrix `V` is tangent to `SU(n)` at `A` exactly when `Aᴴ V` is skew-Hermitian and trace-free
(`Matrix.specialUnitaryGroup.mem_range_mfderiv_val_iff`).

* Every tangent vector lies in `A 𝔰𝔲(n)`: the differential of the inclusion takes values in the
  tangent cone of `SU(n)` in the matrices, which is `A 𝔰𝔲(n)`
  (`ClosedSubgroup.tangentConeAt_eq_matrixTangentSpace`). This description of the tangent cone uses
  only the topology of the matrices, so it applies to the `ℓ²` operator norm used here.
* Every `A X` with `X ∈ 𝔰𝔲(n)` is tangent: it is the velocity at `t = 0` of the smooth exponential
  curve `t ↦ A exp (t X)` in `SU(n)` (`Matrix.specialUnitaryGroup.mulExpCurve`).

The same subspace is the tangent space of `SU(n)` for the closed-subgroup structure of
`ClosedSubgroup.specialUnitary n 𝕜` under the `L∞` operator topology
(`ClosedSubgroup.range_mvfderiv_subtypeVal_subtypeVal`); the statements here concern the native
structure of `Matrix.specialUnitaryGroup n 𝕜`.

Since the inclusion is an immersion, left translation by `Aᴴ` of its differential at `A`
identifies the tangent space of `SU(n)` at `A` with `𝔰𝔲(n)` over `ℂ`
(`Matrix.specialUnitaryGroup.tangentSpaceEquiv`). At the identity this identifies the Lie algebra
of the Lie group `SU(n)` with `𝔰𝔲(n)`, which gives its dimension `n² - 1`
(`Matrix.specialUnitaryGroup.finrank_groupLieAlgebra`), the dimension of the smooth manifold
`SU(n)`.

As for the smooth structure itself, matrices carry the `ℓ²` operator norm: the statements are made
with `open scoped Matrix.Norms.L2Operator` and the local instance `Matrix.l2OpNormedAlgebraReal`.

## Main definitions

* `Matrix.specialUnitaryGroup.mulExpCurve`: the exponential curve `t ↦ A exp (t X)` through `A`,
  for `X ∈ 𝔰𝔲(n)`, with its value at `0`, smoothness and velocity
  (`Matrix.specialUnitaryGroup.mulExpCurve_zero`,
  `Matrix.specialUnitaryGroup.contMDiff_mulExpCurve`,
  `Matrix.specialUnitaryGroup.hasDerivAt_coe_mulExpCurve`).
* `Matrix.specialUnitaryGroup.tangentSpaceEquiv`: over `ℂ`, the left trivialization
  `v ↦ Aᴴ dA(v)` of the tangent space of `SU(n)` at `A`, an isomorphism onto `𝔰𝔲(n)`
  (`Matrix.specialUnitaryGroup.coe_tangentSpaceEquiv_apply`).

## Main results

* `Matrix.specialUnitaryGroup.mem_range_mfderiv_val_iff`,
  `Matrix.specialUnitaryGroup.mem_range_mfderiv_val_iff_mul_star`: the tangent space of `SU(n)` at
  `A`, as a subspace of the matrices, consists of the `V` with `Aᴴ V` trace-free and
  skew-Hermitian, equivalently with `V Aᴴ` trace-free and skew-Hermitian.
* `Matrix.specialUnitaryGroup.finrank_groupLieAlgebra`: the Lie algebra of `SU(n)`, and so the
  model space of its smooth structure, has real dimension `n² - 1`.
* `Matrix.specialUnitaryGroup.mfderiv_val_conjAct_smul`: read in the matrices, conjugation of
  `A ∈ SU(n)` has derivative `Y A - A Y` at the identity, for `Y` the left trivialization.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3 and 3.7 (the Lie algebras of matrix Lie groups and their tangent spaces).
-/

public section

noncomputable section

open Module NormedSpace Set
open scoped ContDiff Manifold Matrix Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- `SU(n)` as a set of matrices is the image of the closed subgroup
`ClosedSubgroup.specialUnitary n 𝕜` of the unitary group. -/
private theorem range_val_eq_image_specialUnitary :
    range (Subtype.val : specialUnitaryGroup n 𝕜 → Matrix n n 𝕜) =
      ((↑) : unitaryGroup n 𝕜 → Matrix n n 𝕜) '' (ClosedSubgroup.specialUnitary n 𝕜) := by
  ext V
  simp only [mem_range, Subtype.exists, exists_prop, exists_eq_right, mem_image, SetLike.mem_coe,
    ClosedSubgroup.mem_specialUnitary_iff]
  constructor
  · intro hV
    exact ⟨V, (mem_specialUnitaryGroup_iff.mp hV).1, (mem_specialUnitaryGroup_iff.mp hV).2, rfl⟩
  · rintro ⟨_, hU, hdet, rfl⟩
    exact mem_specialUnitaryGroup_iff.mpr ⟨hU, hdet⟩

/-- The element of the closed subgroup `ClosedSubgroup.specialUnitary n 𝕜` with the same matrix
as `A`. -/
private def toClosedSubgroup (A : specialUnitaryGroup n 𝕜) : ClosedSubgroup.specialUnitary n 𝕜 :=
  ⟨⟨A, (mem_specialUnitaryGroup_iff.mp A.property).1⟩,
    (ClosedSubgroup.mem_specialUnitary_iff n 𝕜).mpr (mem_specialUnitaryGroup_iff.mp A.property).2⟩

private theorem coe_toClosedSubgroup (A : specialUnitaryGroup n 𝕜) :
    ((toClosedSubgroup A : unitaryGroup n 𝕜) : Matrix n n 𝕜) = A :=
  (rfl)

/-- **The exponential curve through `A`.** For a trace-free skew-Hermitian matrix `X`, an element
of the Lie algebra `𝔰𝔲(n)`, the curve `t ↦ A exp (t X)` in `SU(n)`; it passes through `A` at
`t = 0` with velocity `A X` (`Matrix.specialUnitaryGroup.hasDerivAt_coe_mulExpCurve`). -/
def mulExpCurve (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜} (hX : Xᴴ = -X ∧ X.trace = 0)
    (t : ℝ) : specialUnitaryGroup n 𝕜 :=
  A * ⟨NormedSpace.exp (t • X),
    (forall_exp_smul_mem_specialUnitaryGroup_iff_conjTranspose_eq_neg_and_trace_eq_zero X).2 hX t⟩

@[simp]
theorem coe_mulExpCurve (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) (t : ℝ) :
    (mulExpCurve A hX t : Matrix n n 𝕜) = A * NormedSpace.exp (t • X) :=
  (rfl)

@[simp]
theorem mulExpCurve_zero (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) : mulExpCurve A hX 0 = A :=
  Subtype.ext (by simp)

/-- The exponential curve through `A` is smooth. -/
theorem contMDiff_mulExpCurve (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) : ContMDiff 𝓘(ℝ) (model n 𝕜) ∞ (mulExpCurve A hX) :=
  contMDiff_iff.2 (contDiff_const.mul ((TauCeti.contDiff_exp_smul X).of_le le_top)).contMDiff

/-- The exponential curve through `A` has velocity `A X` at `t = 0`. -/
theorem hasDerivAt_coe_mulExpCurve (A : specialUnitaryGroup n 𝕜) {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) :
    HasDerivAt (fun t ↦ (mulExpCurve A hX t : Matrix n n 𝕜)) ((A : Matrix n n 𝕜) * X) 0 := by
  have h := (hasDerivAt_exp_smul_const X (0 : ℝ)).const_mul (A : Matrix n n 𝕜)
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

/-- Every tangent vector of `SU(n)` at `A` lies in `A 𝔰𝔲(n)`: the differential of the inclusion
takes values in the tangent cone of `SU(n)`. -/
private theorem mem_matrixTangentSpace_of_mem_range {A : specialUnitaryGroup n 𝕜} {V : Matrix n n 𝕜}
    (hV : V ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range) :
    V ∈ (ClosedSubgroup.specialUnitary n 𝕜).matrixTangentSpace (toClosedSubgroup A) := by
  obtain ⟨u, rfl⟩ := hV
  have hmaps := HasMFDerivWithinAt.mapsTo_mtangentConeAt (s := univ)
    (contMDiff_val.mdifferentiableAt (x := A) (by simp)).hasMFDerivAt.hasMFDerivWithinAt
  have hu := hmaps (x := u) <| by
    simp only [TauCeti.mtangentConeAt_def, preimage_univ, univ_inter, modelWithCornersSelf_coe,
      range_id, tangentConeAt_univ]
    exact mem_univ _
  rw [image_univ, TauCeti.mtangentConeAt_eq_tangentConeAt, range_val_eq_image_specialUnitary,
    (coe_toClosedSubgroup A).symm,
    ClosedSubgroup.tangentConeAt_eq_matrixTangentSpace] at hu
  exact hu

/-- Every `A X` with `X` in `𝔰𝔲(n)` is tangent to `SU(n)` at `A`: it is the velocity at `t = 0` of
the exponential curve `t ↦ A exp (t X)`. -/
private theorem mul_mem_range {A : specialUnitaryGroup n 𝕜} {X : Matrix n n 𝕜}
    (hX : Xᴴ = -X ∧ X.trace = 0) :
    (A : Matrix n n 𝕜) * X ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range := by
  have hγ := contMDiff_mulExpCurve A hX
  have hval : MDifferentiableAt (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val (mulExpCurve A hX 0) :=
    contMDiff_val.mdifferentiableAt (by simp)
  -- The chain rule along `Subtype.val ∘ γ = fun t ↦ A * exp (t • X)`, on the unit vector.
  have h1 := DFunLike.congr_fun ((mfderiv_comp 0 hval (hγ.mdifferentiableAt (by simp))).symm.trans
    (hasDerivAt_coe_mulExpCurve A hX).hasFDerivAt.hasMFDerivAt.mfderiv) (1 : ℝ)
  rw [mulExpCurve_zero] at h1
  exact ⟨_, h1.trans (one_smul ℝ _)⟩

/-- The image of the tangent space of `SU(n)` at `A` in the matrices is the tangent space `A 𝔰𝔲(n)`
of the closed subgroup `ClosedSubgroup.specialUnitary n 𝕜` at `A`. -/
private theorem mem_range_mfderiv_val_iff_mem_matrixTangentSpace {A : specialUnitaryGroup n 𝕜}
    {V : Matrix n n 𝕜} :
    V ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range ↔
      V ∈ (ClosedSubgroup.specialUnitary n 𝕜).matrixTangentSpace (toClosedSubgroup A) := by
  refine ⟨mem_matrixTangentSpace_of_mem_range, fun hV ↦ ?_⟩
  have h := mul_mem_range (A := A) (ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff.mp
    (ClosedSubgroup.mem_matrixTangentSpace_iff.mp hV))
  have hAV : (A : Matrix n n 𝕜) *
      (star ((toClosedSubgroup A : unitaryGroup n 𝕜) : Matrix n n 𝕜) * V) = V := by
    rw [coe_toClosedSubgroup, ← Matrix.mul_assoc, specialUnitaryGroup.mul_star_self A,
      Matrix.one_mul]
  exact hAV ▸ h

/-- **The tangent spaces of `SU(n)`.** A matrix `V` lies in the image of the tangent space of
`SU(n)` at `A` under the differential of the inclusion into the matrices exactly when `Aᴴ V` is
skew-Hermitian and trace-free, that is, when `V ∈ A 𝔰𝔲(n)`. -/
theorem mem_range_mfderiv_val_iff {A : specialUnitaryGroup n 𝕜} {V : Matrix n n 𝕜} :
    V ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range ↔
      (star (A : Matrix n n 𝕜) * V)ᴴ = -(star (A : Matrix n n 𝕜) * V) ∧
        (star (A : Matrix n n 𝕜) * V).trace = 0 := by
  rw [mem_range_mfderiv_val_iff_mem_matrixTangentSpace, ClosedSubgroup.mem_matrixTangentSpace_iff,
    ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff, coe_toClosedSubgroup]

/-- **The tangent spaces of `SU(n)`, right-translated.** A matrix `V` lies in the image of the
tangent space of `SU(n)` at `A` under the differential of the inclusion into the matrices exactly
when `V Aᴴ` is skew-Hermitian and trace-free, that is, when `V ∈ 𝔰𝔲(n) A`. -/
theorem mem_range_mfderiv_val_iff_mul_star {A : specialUnitaryGroup n 𝕜} {V : Matrix n n 𝕜} :
    V ∈ (mfderiv (model n 𝕜) 𝓘(ℝ, Matrix n n 𝕜) Subtype.val A).range ↔
      (V * star (A : Matrix n n 𝕜))ᴴ = -(V * star (A : Matrix n n 𝕜)) ∧
        (V * star (A : Matrix n n 𝕜)).trace = 0 := by
  rw [mem_range_mfderiv_val_iff_mem_matrixTangentSpace,
    ClosedSubgroup.mem_matrixTangentSpace_iff_mul_star,
    ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff, coe_toClosedSubgroup]

/-- Left translation by `Aᴴ` of the image in the matrices of a tangent vector of `SU(n)` at `A`;
its values lie in `𝔰𝔲(n)`. -/
private def tangentSpaceToMatrix (A : specialUnitaryGroup n ℂ) :
    TangentSpace (model n ℂ) A →ₗ[ℝ] Matrix n n ℂ :=
  LinearMap.mulLeft ℝ (star (A : Matrix n n ℂ)) ∘ₗ
    (mvfderiv (model n ℂ) (Subtype.val : specialUnitaryGroup n ℂ → Matrix n n ℂ) A).toLinearMap

private theorem tangentSpaceToMatrix_apply (A : specialUnitaryGroup n ℂ)
    (v : TangentSpace (model n ℂ) A) :
    tangentSpaceToMatrix A v =
      star (A : Matrix n n ℂ) *
        mvfderiv (model n ℂ) (Subtype.val : specialUnitaryGroup n ℂ → Matrix n n ℂ) A v := by
  rw [tangentSpaceToMatrix, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ContinuousLinearMap.coe_coe]

private theorem mul_tangentSpaceToMatrix (A : specialUnitaryGroup n ℂ)
    (v : TangentSpace (model n ℂ) A) :
    (A : Matrix n n ℂ) * tangentSpaceToMatrix A v =
      mfderiv (model n ℂ) 𝓘(ℝ, Matrix n n ℂ) Subtype.val A v := by
  rw [tangentSpaceToMatrix_apply, ← Matrix.mul_assoc, mul_star_self, Matrix.one_mul,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]

/-- **Left trivialization of the tangent spaces of `SU(n)`.** Left translation by `A⁻¹ = Aᴴ`
identifies the tangent space of `SU(n)` at `A` with the Lie algebra `𝔰𝔲(n)`: a tangent vector `v`
whose image in the matrices is `V` goes to the trace-free skew-Hermitian matrix `Aᴴ V`
(`Matrix.specialUnitaryGroup.mul_tangentSpaceEquiv_apply`). -/
def tangentSpaceEquiv (A : specialUnitaryGroup n ℂ) :
    TangentSpace (model n ℂ) A ≃ₗ[ℝ] TauCeti.specialUnitaryLieAlgebra n :=
  LinearEquiv.ofBijective
    ((tangentSpaceToMatrix A).codRestrict (TauCeti.specialUnitaryLieAlgebra n).toSubmodule
      fun v ↦ by
        rw [LieSubalgebra.mem_toSubmodule, TauCeti.mem_specialUnitaryLieAlgebra_iff,
          tangentSpaceToMatrix_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
          NormedSpace.fromTangentSpace_apply]
        exact mem_range_mfderiv_val_iff.1 ⟨v, rfl⟩)
    ⟨fun v w h ↦ by
      -- Left multiplication by `Aᴴ` is invertible, and the inclusion of `SU(n)` is an immersion.
      have h' := congrArg (fun X : (TauCeti.specialUnitaryLieAlgebra n).toSubmodule ↦
        (A : Matrix n n ℂ) * (X : Matrix n n ℂ)) h
      simp only [LinearMap.codRestrict_apply, mul_tangentSpaceToMatrix] at h'
      exact (isImmersion_val.isImmersionAt A).mfderiv_injective (by simp) h',
    fun X ↦ by
      obtain ⟨v, hv⟩ := (mem_range_mfderiv_val_iff (A := A) (V := (A : Matrix n n ℂ) * X)).2 (by
        rw [← Matrix.mul_assoc, star_mul_self, Matrix.one_mul]
        exact TauCeti.mem_specialUnitaryLieAlgebra_iff.1 X.property)
      refine ⟨v, Subtype.ext ?_⟩
      rw [LinearMap.codRestrict_apply]
      -- Cancel the unitary `A` on the left.
      exact (Unitary.mul_right_inj
        (⟨A, specialUnitaryGroup_le_unitaryGroup A.property⟩ : unitaryGroup n ℂ)).1
        ((mul_tangentSpaceToMatrix A v).trans hv)⟩

/-- The image in the matrices of a tangent vector `v` of `SU(n)` at `A` is `A X`, where `X` is its
left trivialization `Matrix.specialUnitaryGroup.tangentSpaceEquiv A v`. -/
@[simp]
theorem mul_tangentSpaceEquiv_apply (A : specialUnitaryGroup n ℂ)
    (v : TangentSpace (model n ℂ) A) :
    (A : Matrix n n ℂ) * (tangentSpaceEquiv A v : Matrix n n ℂ) =
      mfderiv (model n ℂ) 𝓘(ℝ, Matrix n n ℂ) Subtype.val A v :=
  mul_tangentSpaceToMatrix A v

/-- The left trivialization of a tangent vector `v` of `SU(n)` at `A` is `Aᴴ V`, where `V` is the
image of `v` in the matrices. -/
theorem coe_tangentSpaceEquiv_apply (A : specialUnitaryGroup n ℂ)
    (v : TangentSpace (model n ℂ) A) :
    (tangentSpaceEquiv A v : Matrix n n ℂ) =
      star (A : Matrix n n ℂ) *
        mvfderiv (model n ℂ) (Subtype.val : specialUnitaryGroup n ℂ → Matrix n n ℂ) A v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    ← mul_tangentSpaceEquiv_apply, ← Matrix.mul_assoc, star_mul_self, Matrix.one_mul]

/-- The tangent vector of `SU(n)` at `A` with left trivialization `X ∈ 𝔰𝔲(n)` has image `A X` in
the matrices. -/
@[simp]
theorem mfderiv_val_tangentSpaceEquiv_symm_apply (A : specialUnitaryGroup n ℂ)
    (X : TauCeti.specialUnitaryLieAlgebra n) :
    mfderiv (model n ℂ) 𝓘(ℝ, Matrix n n ℂ) Subtype.val A ((tangentSpaceEquiv A).symm X) =
      (A : Matrix n n ℂ) * (X : Matrix n n ℂ) := by
  rw [← mul_tangentSpaceEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **The dimension of `SU(n)`.** The Lie algebra of the special unitary group `SU(n)` over `ℂ`,
which is the model space of its smooth structure, has real dimension `n² - 1`. -/
theorem finrank_groupLieAlgebra :
    finrank ℝ (GroupLieAlgebra (model n ℂ) (specialUnitaryGroup n ℂ)) =
      Fintype.card n * Fintype.card n - 1 :=
  (tangentSpaceEquiv 1).finrank_eq.trans (TauCeti.finrank_specialUnitaryLieAlgebra n)

/-- **The derivative of conjugation.** Read in the matrices, conjugating a fixed `A ∈ SU(n)` has
derivative `Y A - A Y` at the identity along `ξ`, where `Y ∈ 𝔰𝔲(n)` is the left trivialization of
`ξ`. The equation is stated in the matrices, which are the tangent space of the matrices at every
point. -/
theorem mfderiv_val_conjAct_smul (A : specialUnitaryGroup n ℂ)
    (ξ : GroupLieAlgebra (model n ℂ) (ConjAct (specialUnitaryGroup n ℂ))) :
    mfderiv (model n ℂ) 𝓘(ℝ, Matrix n n ℂ)
        (fun u : ConjAct (specialUnitaryGroup n ℂ) ↦
          ((u • A : specialUnitaryGroup n ℂ) : Matrix n n ℂ)) 1 ξ =
      (tangentSpaceEquiv 1 ξ : Matrix n n ℂ) * (A : Matrix n n ℂ) -
        (A : Matrix n n ℂ) * (tangentSpaceEquiv 1 ξ : Matrix n n ℂ) := by
  set Y := tangentSpaceEquiv 1 ξ
  -- The derivative at `1` of the inclusion of `SU(n)` into the matrices, with values in the
  -- matrices rather than in their tangent space at `1`, which is the same space.
  let L₁ : GroupLieAlgebra (model n ℂ) (ConjAct (specialUnitaryGroup n ℂ)) →L[ℝ] Matrix n n ℂ :=
    mfderiv (model n ℂ) 𝓘(ℝ, Matrix n n ℂ) Subtype.val (1 : specialUnitaryGroup n ℂ)
  -- On `ConjAct SU(n)`, whose charts are those of `SU(n)`, `ofConjAct` is the identity.
  have hinner : HasMFDerivAt (model n ℂ) 𝓘(ℝ, Matrix n n ℂ)
      (fun u : ConjAct (specialUnitaryGroup n ℂ) ↦
        ((ConjAct.ofConjAct u : specialUnitaryGroup n ℂ) : Matrix n n ℂ)) 1 L₁ :=
    (contMDiff_val.mdifferentiableAt (x := (1 : specialUnitaryGroup n ℂ)) (by simp)).hasMFDerivAt
  have hY : L₁ ξ = (Y : Matrix n n ℂ) := by
    have h := mul_tangentSpaceEquiv_apply 1 ξ
    rw [OneMemClass.coe_one, Matrix.one_mul] at h
    exact h.symm
  have hfun : (fun u : ConjAct (specialUnitaryGroup n ℂ) ↦
      ((u • A : specialUnitaryGroup n ℂ) : Matrix n n ℂ)) =
      (fun M : Matrix n n ℂ ↦ M * (A : Matrix n n ℂ) * star M) ∘
        fun u : ConjAct (specialUnitaryGroup n ℂ) ↦
          ((ConjAct.ofConjAct u : specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
    funext u
    simp [ConjAct.smul_def, ← Matrix.star_eq_inv]
  -- The product rule for `M ↦ M A Mᴴ` at `1`, whose derivative is `V ↦ A Vᴴ + V A`.
  have hprod := ((hasFDerivAt_id (𝕜 := ℝ) (1 : Matrix n n ℂ)).mul_const'
    (A : Matrix n n ℂ)).fun_mul' (hasFDerivAt_id (𝕜 := ℝ) (1 : Matrix n n ℂ)).star
  simp only [id_eq] at hprod
  have hderiv : fderiv ℝ (fun M : Matrix n n ℂ ↦ M * (A : Matrix n n ℂ) * star M) 1 (L₁ ξ) =
      (Y : Matrix n n ℂ) * (A : Matrix n n ℂ) - (A : Matrix n n ℂ) * (Y : Matrix n n ℂ) := by
    rw [hprod.fderiv, hY]
    simp only [one_mul, ContinuousLinearMap.comp_id, star_one, MulOpposite.op_one, one_smul,
      add_apply, smul_apply, ContinuousLinearEquiv.coe_coe, starL'_apply,
      TauCeti.star_coe_specialUnitaryLieAlgebra, smul_eq_mul, mul_neg,
      ContinuousLinearMap.id_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    abel
  rw [hfun, mfderiv_comp_apply_of_eq 1 hprod.differentiableAt.mdifferentiableAt
    hinner.mdifferentiableAt (OneMemClass.coe_one _) ξ, hinner.mfderiv, mfderiv_eq_fderiv]
  exact hderiv

end Matrix.specialUnitaryGroup
