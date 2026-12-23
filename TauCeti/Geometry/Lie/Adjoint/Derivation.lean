/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The adjoint action on left-invariant derivations

The tangent adjoint action is transported across the canonical Lie equivalence between the tangent
space at the identity and left-invariant derivations. The result is the group adjoint `Ad` on
Mathlib's Lie algebra `LeftInvariantDerivation I G`.

The canonical derivation–tangent equivalence uses Hausdorffness to identify point derivations with
tangent vectors through global smooth functions. This imposes no extra public hypothesis on `Ad`
or its group laws: a charted space over the normed model is `T1`, and a `T1` topological group is
Hausdorff. No boundaryless manifold assumption is needed, because a Lie group's identity is
automatically an interior point.

## Main definitions

* `TauCeti.Lie.Ad`: the group adjoint, as a monoid homomorphism into the automorphisms of
  left-invariant derivations.
* `TauCeti.Lie.tangentBilinForm`: a bilinear form on left-invariant derivations, read on the tangent
  space at the identity.

## Main results

* `TauCeti.Lie.leftInvariantDerivationLinearIsometryEquivModelVectorSpace_Ad`: the canonical
  derivation–model equivalence intertwines `Ad` and `tangentAd`.

* `TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_symm_mfderiv_conjDiffeomorph`:
  the inverse tangent identification intertwines the adjoint actions.

* `TauCeti.Lie.tangentBilinForm_adjointContinuousLinearMap`: the transport of bilinear forms is
  compatible with the adjoint actions.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The group adjoint action on left-invariant derivations, obtained by transporting the
differential of conjugation across evaluation at the identity. -/
def Ad : G →* (LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G) :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))).symm.conj.toMonoidHom.comp
    tangentAd

/-- Applying the derivation adjoint is applying the tangent adjoint through the canonical Lie
equivalence. -/
theorem Ad_apply (g : G) (D : LeftInvariantDerivation I G) :
    Ad (I := I) g D =
      (leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := I) (G := G)
          (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))).symm
        (tangentAd (I := I) g
          (leftInvariantDerivationLieEquivGroupLieAlgebra
            (I := I) (G := G)
            (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G)) D)) := by
  rw [Ad, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, LieEquiv.conj_apply, LieEquiv.symm_symm]

/-- Evaluation at the identity intertwines the derivation and tangent adjoint actions. -/
@[simp high]
theorem leftInvariantDerivationLieEquivGroupLieAlgebra_Ad
    (g : G) (D : LeftInvariantDerivation I G) :
    leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := I) (G := G)
        (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
        (Ad (I := I) g D) =
      tangentAd (I := I) g
        (leftInvariantDerivationLieEquivGroupLieAlgebra
          (I := I) (G := G)
          (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G)) D) := by
  rw [Ad_apply, LieEquiv.apply_symm_apply]

/-- The inverse tangent identification intertwines the tangent and derivation adjoint actions. -/
@[simp high]
theorem leftInvariantDerivationLieEquivGroupLieAlgebra_symm_mfderiv_conjDiffeomorph
    (g : G) (a : GroupLieAlgebra I G) :
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))).symm
        (mfderiv I I (conjDiffeomorph (I := I) (n := 1) g) (1 : G) a) =
      Ad (I := I) g
        ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))).symm a) := by
  -- The adjoint-map codomain lets the tangent Lie equivalence apply its inverse law.
  rw [← adjointContinuousLinearMap_apply (I := I) g a]
  apply (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))).injective
  simpa only [LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply, tangentAd_apply] using
    (leftInvariantDerivationLieEquivGroupLieAlgebra_Ad g
      ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))).symm a)).symm

/-- The canonical isometric identification with the model space intertwines the derivation and
tangent adjoint actions. -/
@[simp high]
theorem leftInvariantDerivationLinearIsometryEquivModelVectorSpace_Ad
    (g : G) (D : LeftInvariantDerivation I G) :
    let _ : T2Space G := I.t2Space_of_lieGroup ∞
    let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G) (Ad g D) =
      tangentAd (I := I) g
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G) D) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  dsimp only
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_Ad (I := I) g D
  -- `GroupLieAlgebra I G` is definitionally the model space `E`; expose it to compare the
  -- Lie-equivalence identity with the isometric model-space identification.
  have hE := congrArg (fun X : GroupLieAlgebra I G ↦ show E from X) h
  rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply,
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply_eq_lieEquiv_apply]
  exact hE

/-! ### Bilinear forms -/

/-- A bilinear form on the Lie algebra of left-invariant derivations, read on `T_1 G` through
evaluation at the identity. It is continuous because `T_1 G` is finite-dimensional. -/
def tangentBilinForm (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I (1 : G)) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousBilinearMap (β.compl₁₂
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp)
        (1 : G))).symm.toLinearEquiv.toLinearMap
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp)
        (1 : G))).symm.toLinearEquiv.toLinearMap)

/-- The transported form on two tangent vectors is the original form on their left-invariant
derivations. -/
@[simp]
theorem tangentBilinForm_apply (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G))
    (a c : TangentSpace I (1 : G)) :
    tangentBilinForm β a c =
      β (tangentToLeftInvariantDerivation a) (tangentToLeftInvariantDerivation c) := by
  refine (LinearMap.toContinuousBilinearMap_apply _ _ _).trans ?_
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply]

/-- The transported form on the values at the identity of two left-invariant derivations is the
original form on the derivations. -/
theorem tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra [T2Space G]
    (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) (h₁ : I.IsInteriorPoint (1 : G))
    (X Y : LeftInvariantDerivation I G) :
    tangentBilinForm β (leftInvariantDerivationEquivGroupLieAlgebra h₁ X)
      (leftInvariantDerivationEquivGroupLieAlgebra h₁ Y) = β X Y := by
  simp

/-- The transported form on the images of two tangent vectors under the tangent adjoint action of
`k` is the original form on the images of the derivations under `Ad k`. -/
theorem tangentBilinForm_adjointContinuousLinearMap [T2Space G]
    (β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) (h₁ : I.IsInteriorPoint (1 : G))
    (k : G) (X Y : LeftInvariantDerivation I G) :
    tangentBilinForm β
      (adjointContinuousLinearMap (I := I) k (leftInvariantDerivationEquivGroupLieAlgebra h₁ X))
      (adjointContinuousLinearMap (I := I) k (leftInvariantDerivationEquivGroupLieAlgebra h₁ Y)) =
      β (Ad (I := I) k X) (Ad (I := I) k Y) := by
  simp only [← tangentAd_apply, ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_Ad]
  simp only [leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra]

end TauCeti.Lie
