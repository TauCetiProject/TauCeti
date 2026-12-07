/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.MaurerCartan
public import TauCeti.Geometry.Lie.Subgroup.Unitary.TangentSpace
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Lie.Tangent.Commutator
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The tangent Lie algebra and Maurer–Cartan form of a closed subgroup of `U(n)`

For a closed subgroup `G` of the unitary matrix group `U(n) = Matrix.unitaryGroup n 𝕜` (over `ℝ`
or `ℂ`), `ClosedSubgroup.instLieGroup` equips `G` with a canonical smooth real Lie-group structure
pulled back from its embedding into `GL(n, 𝕜)`. This file identifies the resulting manifold-level
objects with their concrete matrix formulas:

* **Smooth embedding**: the matrix inclusion `ι : G → Matrix n n 𝕜` is a smooth embedding
  (`ClosedSubgroup.isSmoothEmbedding_subtypeVal_subtypeVal`), so a map into `G` is `C^r` if and
  only if its underlying matrix-valued map is `C^r` (`ClosedSubgroup.contMDiff_iff_matrixVal`).
* **Lie algebra**: the differential `dι₁` at the identity is a Lie algebra isomorphism from
  `GroupLieAlgebra IG G` onto `G.matrixLieAlgebra`
  (`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`).
* **Adjoint action**: under this isomorphism, `Lie.adjointContinuousLinearMap g` is matrix
  conjugation `X ↦ g X g⋆`
  (`ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap`).
* **Maurer–Cartan form**: under this isomorphism, the left Maurer–Cartan form `θ_g(v)` is
  `g⋆ (dι_g v)` (`ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_leftMaurerCartanForm`).
  Pulling back along a differentiable map `O : M → G` gives `O(x)⋆ (dO_x v)`, and pulling back
  along `O⁻¹` gives `-(dO_x v) O(x)⋆`
  (`ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm`).

All manifold statements are stated with `Matrix.linftyOpTopologicalSpace` (the operator-norm
topology on matrices, matching `ClosedSubgroup.instLieGroup`).

## Main definitions

* `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra`: the Lie algebra isomorphism
  `GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ G.matrixLieAlgebra` given by the differential of the matrix
  inclusion at `1`.
* `ClosedSubgroup.groupLieAlgebraBracketCLM`: the Lie bracket on `GroupLieAlgebra IG G` as a
  continuous bilinear map.

## Main results

* `ClosedSubgroup.isSmoothEmbedding_subtypeVal_subtypeVal`: the matrix inclusion `G → Matrix n n 𝕜`
  is a smooth embedding.
* `ClosedSubgroup.contMDiff_iff_matrixVal`: smoothness of a map into `G` is equivalent to
  smoothness of the underlying matrix-valued map.
* `ClosedSubgroup.groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap`: the adjoint
  action of `G` on `GroupLieAlgebra IG G` corresponds to `G.matrixAdjointRepresentation`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_leftMaurerCartanForm`: the left
  Maurer–Cartan form in matrix coordinates is `g⋆ dg`.
* `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_leftMaurerCartanForm`,
  `ClosedSubgroup.coe_groupLieAlgebraEquivMatrixLieAlgebra_mpullback_inv_leftMaurerCartanForm`:
  pullbacks of the left Maurer–Cartan form along `O` and `O⁻¹` in matrix coordinates.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3–3.4 and 3.7.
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

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The matrix inclusion `G →* Matrix n n 𝕜` as a multiplicative homomorphism. -/
private def matrixInclusionHom (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    G →* Matrix n n 𝕜 where
  toFun g := ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The diffeomorphism `G ≃ₘ^∞ G.toGL` defining `G`'s pulled-back manifold structure. -/
private def toGLDiffeomorph (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    let _ := (embeddedLieSubgroupData G).chartedSpace
    G ≃ₘ^∞⟮𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule),
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)⟯ toGL G :=
  let _ := (embeddedLieSubgroupData G).chartedSpace
  G.equivToGL.toHomeomorph.pullbackDiffeomorph _ ∞

private theorem matrixInclusion_eq_comp_toGLDiffeomorph
    (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    let _ := (embeddedLieSubgroupData G).chartedSpace
    (fun g : G ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) =
      (fun u : (Matrix n n 𝕜)ˣ ↦ (u : Matrix n n 𝕜)) ∘
        (fun k : toGL G ↦ (k : (Matrix n n 𝕜)ˣ)) ∘ toGLDiffeomorph G := by
  let _ := (embeddedLieSubgroupData G).chartedSpace
  funext g
  simp only [Function.comp_apply, toGLDiffeomorph]
  rw [Homeomorph.coe_pullbackDiffeomorph]
  exact (coe_equivToGL G g).symm

/-- At every `g ∈ G`, the differential of the matrix inclusion `G → Matrix n n 𝕜` is injective. -/
theorem injective_mfderiv_subtypeVal_subtypeVal (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (g : G) :
    Function.Injective
      (mfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
        𝓘(ℝ, Matrix n n 𝕜) (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) g) := by
  let _ := (embeddedLieSubgroupData G).chartedSpace
  let _ := (embeddedLieSubgroupData G).lieGroup
  rw [matrixInclusion_eq_comp_toGLDiffeomorph G]
  have h1 : MDifferentiableAt
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      (toGLDiffeomorph G) g :=
    (toGLDiffeomorph G).contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      𝓘(ℝ, Matrix n n 𝕜) (fun k : toGL G ↦ (k : (Matrix n n 𝕜)ˣ)) (toGLDiffeomorph G g) :=
    (embeddedLieSubgroupData G).contMDiff_subtypeVal.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, Matrix n n 𝕜) 𝓘(ℝ, Matrix n n 𝕜)
      (fun u : (Matrix n n 𝕜)ˣ ↦ (u : Matrix n n 𝕜)) (toGLDiffeomorph G g : (Matrix n n 𝕜)ˣ) :=
    (Units.hasMFDerivAt_val (𝕜 := ℝ) _).mdifferentiableAt
  rw [mfderiv_comp g h3 (h2.comp g h1), mfderiv_comp g h2 h1,
    (Units.hasMFDerivAt_val (𝕜 := ℝ) _).mfderiv]
  have hinj1 : Function.Injective (mfderiv
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      (toGLDiffeomorph G) g) := by
    have hcomp :
        (mfderiv
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
            (toGLDiffeomorph G).symm (toGLDiffeomorph G g)).comp
          (mfderiv
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
            𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
            (toGLDiffeomorph G) g) =
          ContinuousLinearMap.id ℝ _ := by
      rw [← mfderiv_comp g ((toGLDiffeomorph G).symm.contMDiff.mdifferentiableAt (by simp)) h1]
      have hfun : (toGLDiffeomorph G).symm ∘ (toGLDiffeomorph G) = id :=
        funext (toGLDiffeomorph G).symm_apply_apply
      rw [hfun, mfderiv_id]
    exact Function.LeftInverse.injective fun v ↦ congrArg (fun L ↦ L v) hcomp
  intro v w h
  exact hinj1 ((embeddedLieSubgroupData G).injective_mfderiv_subtypeVal (toGLDiffeomorph G g) h)

/-- **The matrix inclusion `G → Matrix n n 𝕜` is a smooth embedding.** -/
theorem isSmoothEmbedding_subtypeVal_subtypeVal (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    IsSmoothEmbedding
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      𝓘(ℝ, Matrix n n 𝕜) ∞ (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) :=
  ⟨(contMDiff_subtypeVal_subtypeVal G).isImmersion_of_injective_mfderiv (by simp)
      (injective_mfderiv_subtypeVal_subtypeVal G),
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal⟩

/-- A map into a closed subgroup `G ≤ U(n)` is `C^r` (for `r ≤ ∞`) if and only if the underlying
matrix-valued map is `C^r`. -/
theorem contMDiff_iff_matrixVal {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {r : ℕ∞ω} (hr : r ≤ ∞) {O : M → G} :
    ContMDiff IM 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) r
        O ↔
      ContMDiff IM 𝓘(ℝ, Matrix n n 𝕜) r
        (fun x ↦ ((O x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) :=
  ((isSmoothEmbedding_subtypeVal_subtypeVal G).of_le hr).contMDiff_iff_comp

/-! ### Identification of `GroupLieAlgebra` with `matrixLieAlgebra` -/

/-- The differential of the matrix inclusion at `1`, corestricted to `G.matrixLieAlgebra`. -/
private def groupLieAlgebraToMatrixLieAlgebra (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G →ₗ[ℝ]
      G.matrixLieAlgebra :=
  LinearMap.codRestrict G.matrixLieAlgebra.toSubmodule
    (mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1).toLinearMap
    fun ξ ↦ by
      have h1 : G.matrixTangentSpace 1 = G.matrixLieAlgebra.toSubmodule := matrixTangentSpace_one
      rw [← h1, ← G.range_mvfderiv_subtypeVal_subtypeVal 1]
      exact ⟨ξ, rfl⟩

private theorem bijective_groupLieAlgebraToMatrixLieAlgebra
    (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    Function.Bijective (groupLieAlgebraToMatrixLieAlgebra G) := by
  constructor
  · intro ξ η h
    have h' : mvfderiv
          𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
          (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 ξ =
        mvfderiv
          𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
          (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 η :=
      congrArg Subtype.val h
    rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at h'
    exact injective_mfderiv_subtypeVal_subtypeVal G 1 h'
  · intro X
    have h1 : G.matrixTangentSpace 1 = G.matrixLieAlgebra.toSubmodule := matrixTangentSpace_one
    have hmem : (X : Matrix n n 𝕜) ∈
        (mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
          (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1).range := by
      rw [range_mvfderiv_subtypeVal_subtypeVal, h1]
      exact X.property
    obtain ⟨ξ, hξ⟩ := hmem
    exact ⟨ξ, Subtype.ext hξ⟩

variable (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- **The Lie algebra isomorphism `GroupLieAlgebra IG G ≃ₗ⁅ℝ⁆ G.matrixLieAlgebra`.** The
differential at `1` of the matrix inclusion `G → Matrix n n 𝕜` identifies the tangent Lie algebra
of `G` with `G.matrixLieAlgebra` and its commutator bracket. -/
def groupLieAlgebraEquivMatrixLieAlgebra :
    GroupLieAlgebra
        𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G ≃ₗ⁅ℝ⁆
      G.matrixLieAlgebra :=
  LieEquiv.ofBijective
    { groupLieAlgebraToMatrixLieAlgebra G with
      map_lie' := fun {ξ η} ↦ Subtype.ext <|
        (matrixInclusionHom G).mvfderiv_lie
          ((contMDiff_subtypeVal_subtypeVal G).of_le (by simp)) ξ η }
    (bijective_groupLieAlgebraToMatrixLieAlgebra G)

/-- Under `groupLieAlgebraEquivMatrixLieAlgebra`, the matrix of `ξ` is the differential at `1` of
the matrix inclusion applied to `ξ`. -/
@[simp]
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_apply
    (ξ : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) =
      mvfderiv 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
        (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 ξ := by
  have h : G.groupLieAlgebraEquivMatrixLieAlgebra ξ = groupLieAlgebraToMatrixLieAlgebra G ξ := by
    rw [← LieEquiv.coe_toLinearEquiv, groupLieAlgebraEquivMatrixLieAlgebra,
      LieEquiv.toLinearEquiv_ofBijective, LinearEquiv.ofBijective_apply]
  exact congrArg Subtype.val h

private def bilinearToCLM {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] [Module ℝ E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] E) : E →L[ℝ] E →L[ℝ] E :=
  ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)).toLinearMap.comp B).toContinuousLinearMap

private theorem bilinearToCLM_apply {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] [Module ℝ E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (x y : E) :
    bilinearToCLM B x y = B x y := by
  simp only [bilinearToCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]

/-- The Lie bracket on the model space of `G` as a continuous bilinear map. -/
def groupLieAlgebraBracketCLM :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule →L[ℝ]
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule →L[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule :=
  letI : FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule :=
    (embeddedLieSubgroupData G).finiteDimensional
  let B : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule →ₗ[ℝ]
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule →ₗ[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule :=
    (LieAlgebra.ad ℝ (GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      G)).toLinearMap
  bilinearToCLM B

/-- `groupLieAlgebraBracketCLM` evaluates to the Lie bracket of `GroupLieAlgebra`. -/
@[simp]
theorem groupLieAlgebraBracketCLM_apply
    (ξ η : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G) :
    G.groupLieAlgebraBracketCLM ξ η = ⁅ξ, η⁆ :=
  letI : FiniteDimensional ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule :=
    (embeddedLieSubgroupData G).finiteDimensional
  let B : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule →ₗ[ℝ]
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule →ₗ[ℝ]
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule :=
    (LieAlgebra.ad ℝ (GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
      G)).toLinearMap
  (bilinearToCLM_apply B ξ η).trans (LieAlgebra.ad_apply ℝ _ ξ η)

/-! ### Adjoint representation in matrix coordinates -/

/-- **The adjoint action on `GroupLieAlgebra IG G` is matrix conjugation**: under
`groupLieAlgebraEquivMatrixLieAlgebra`, `Ad(g) ξ` becomes `g X g⋆`. -/
theorem coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap (g : G)
    (ξ : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G) :
    (G.groupLieAlgebraEquivMatrixLieAlgebra
        (Lie.adjointContinuousLinearMap
          (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule))
          g ξ) : Matrix n n 𝕜) =
      (g : Matrix n n 𝕜) * (G.groupLieAlgebraEquivMatrixLieAlgebra ξ : Matrix n n 𝕜) *
        star (g : Matrix n n 𝕜) := by
  let IG := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule)
  let L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (g : Matrix n n 𝕜)).comp
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (star (g : Matrix n n 𝕜)))
  have hconj : (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) ∘
        Lie.conjDiffeomorph (I := IG) (n := 1) g =
      L ∘ (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) := by
    funext h
    simp [L, mul_assoc, ← Unitary.star_eq_inv]
  have hval : MDifferentiableAt IG 𝓘(ℝ, Matrix n n 𝕜)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1 :=
    (contMDiff_subtypeVal_subtypeVal G).mdifferentiableAt (by simp)
  have hc : Lie.conjDiffeomorph (I := IG) (n := 1) g 1 = 1 := by simp
  have hval' : HasMFDerivAt IG 𝓘(ℝ, Matrix n n 𝕜)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜))
      (Lie.conjDiffeomorph (I := IG) (n := 1) g 1)
      (mfderiv IG 𝓘(ℝ, Matrix n n 𝕜)
        (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) 1) := by
    rw [hc]
    exact hval.hasMFDerivAt
  have hlhs := hval'.comp 1
    ((Lie.conjDiffeomorph (I := IG) (n := 1) g).mdifferentiable one_ne_zero 1).hasMFDerivAt
  rw [hconj] at hlhs
  have heq := hlhs.mfderiv.symm.trans ((L.hasMFDerivAt (x := (1 : Matrix n n 𝕜))).comp 1
    hval.hasMFDerivAt).mfderiv
  rw [coe_groupLieAlgebraEquivMatrixLieAlgebra_apply,
    coe_groupLieAlgebraEquivMatrixLieAlgebra_apply,
    mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    Lie.adjointContinuousLinearMap_apply]
  exact (congrArg (fun T ↦ T ξ) heq).trans
    (mul_assoc (g : Matrix n n 𝕜) _ (star (g : Matrix n n 𝕜))).symm

/-- `groupLieAlgebraEquivMatrixLieAlgebra` intertwines `Lie.adjointContinuousLinearMap g` with
`G.matrixAdjointRepresentation g`. -/
theorem groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap (g : G)
    (ξ : GroupLieAlgebra
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) G) :
    G.groupLieAlgebraEquivMatrixLieAlgebra
        (Lie.adjointContinuousLinearMap
          (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule))
          g ξ) =
      G.matrixAdjointRepresentation g (G.groupLieAlgebraEquivMatrixLieAlgebra ξ) :=
  Subtype.ext <| (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_adjointContinuousLinearMap g ξ).trans
    (G.coe_matrixAdjointRepresentation_apply g _).symm

/-! ### Left Maurer–Cartan form in matrix coordinates -/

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
  let L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (star (g : Matrix n n 𝕜))
  have hcomp : (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) ∘ (g⁻¹ * ·) =
      L ∘ (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) := by
    funext h
    simp [L, Matrix.UnitaryGroup.inv_val]
  have hval1 : MDifferentiableAt IG 𝓘(ℝ, Matrix n n 𝕜)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) (g⁻¹ * g) :=
    (contMDiff_subtypeVal_subtypeVal G).mdifferentiableAt (by simp)
  have hvalg : MDifferentiableAt IG 𝓘(ℝ, Matrix n n 𝕜)
      (fun k : G ↦ ((k : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) g :=
    (contMDiff_subtypeVal_subtypeVal G).mdifferentiableAt (by simp)
  have hLmul : MDifferentiableAt IG IG (g⁻¹ * ·) g :=
    (contMDiff_mul_left (I := IG) (n := ∞) (a := g⁻¹) g).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := IG) (I' := IG) (I'' := 𝓘(ℝ, Matrix n n 𝕜)) g hval1 hLmul
  rw [inv_mul_cancel] at h1
  have h2 := mfderiv_comp (I := IG) (I' := 𝓘(ℝ, Matrix n n 𝕜)) (I'' := 𝓘(ℝ, Matrix n n 𝕜)) g
    L.mdifferentiableAt hvalg
  rw [hcomp] at h1
  rw [ContinuousLinearMap.mfderiv_eq] at h2
  have heq := h1.symm.trans h2
  refine (G.coe_groupLieAlgebraEquivMatrixLieAlgebra_apply _).trans ?_
  rw [leftMaurerCartanForm_apply]
  exact (mvfderiv_apply_eq_mfderiv_apply _ _ _).trans <|
    (congrArg (fun T ↦ T v) heq).trans <|
      congrArg (star (g : Matrix n n 𝕜) * ·) (mvfderiv_apply_eq_mfderiv_apply _ _ _).symm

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
