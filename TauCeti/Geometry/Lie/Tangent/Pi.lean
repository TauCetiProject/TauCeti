/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Tangent.Hom
public import TauCeti.Geometry.Manifold.Algebra.Pi
import TauCeti.Geometry.Manifold.MFDeriv.Pi

/-!
# The Lie algebra of a finite product of Lie groups

The differentials of the projections give a Lie algebra isomorphism with
the product of the individual Lie algebras. Under this isomorphism the
adjoint action is componentwise. For automorphic representations the factors
are the groups at the infinite places.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners 𝕜 (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)]

local notation "prodModel" => ModelWithCorners.pi I

/-- The differential of a coordinate projection is the corresponding linear projection. -/
theorem _root_.MonoidHom.groupLieAlgebraMap_eval (i : ι) :
    (Pi.evalMonoidHom G i).groupLieAlgebraMap prodModel (I i) = ContinuousLinearMap.proj i := by
  apply ContinuousLinearMap.ext
  intro X
  rw [MonoidHom.groupLieAlgebraMap_apply, Pi.coe_evalMonoidHom]
  unfold Function.eval
  rw [TauCeti.mfderiv_apply]

/-- The differential of the factor inclusion inserts a vector into a single coordinate. -/
theorem _root_.MonoidHom.groupLieAlgebraMap_mulSingle [DecidableEq ι] (i : ι) :
    (MonoidHom.mulSingle G i).groupLieAlgebraMap (I i) prodModel =
      ContinuousLinearMap.single 𝕜 E i := by
  apply ContinuousLinearMap.ext
  intro X
  rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.coe_mulSingle]
  unfold Pi.mulSingle
  rw [TauCeti.mfderiv_update]
  -- At the identity the tangent spaces are the model spaces, with the same single map.
  rfl

/-- Projecting after inclusion reads out the corresponding slot of a single vector. -/
@[simp]
theorem _root_.MonoidHom.groupLieAlgebraMap_eval_mulSingle [DecidableEq ι] (i j : ι)
    (X : GroupLieAlgebra (I i) (G i)) :
    (Pi.evalMonoidHom G j).groupLieAlgebraMap prodModel (I j)
        ((MonoidHom.mulSingle G i).groupLieAlgebraMap (I i) prodModel X) =
      (Pi.single i X : ∀ k, GroupLieAlgebra (I k) (G k)) j := by
  rw [MonoidHom.groupLieAlgebraMap_eval, MonoidHom.groupLieAlgebraMap_mulSingle]
  rfl

/-- Every tangent vector is the sum of its projections included back into the product. -/
theorem _root_.MonoidHom.sum_groupLieAlgebraMap_mulSingle_eval [DecidableEq ι]
    (X : GroupLieAlgebra prodModel (∀ i, G i)) :
    ∑ i, (MonoidHom.mulSingle G i).groupLieAlgebraMap (I i) prodModel
      ((Pi.evalMonoidHom G i).groupLieAlgebraMap prodModel (I i) X) = X := by
  simp only [MonoidHom.groupLieAlgebraMap_eval, MonoidHom.groupLieAlgebraMap_mulSingle]
  exact Finset.univ_sum_single (X : ∀ i, E i)

variable [∀ i, LieGroup (I i) (minSmoothness 𝕜 3) (G i)]
variable [∀ i, CompleteSpace (E i)]

/-- The Lie algebra of a finite product, in the coordinates supplied by
the differentials of all the projections. -/
def groupLieAlgebraPiEquiv :
    GroupLieAlgebra prodModel (∀ i, G i) ≃ₗ⁅𝕜⁆ ∀ i, GroupLieAlgebra (I i) (G i) where
  -- TangentSpace reduces to the model space on both sides. The two underlying modules
  -- are the same product of the E i, with the pointwise linear structure.
  toFun X := X
  invFun Y := Y
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {X Y} := by
    funext i
    have h := (Pi.evalMonoidHom G i).groupLieAlgebraMap_lie (J := prodModel) (I := I i)
      (by rw [Pi.coe_evalMonoidHom]; exact contMDiff_apply (Ii := I) (Mi := G) (i := i)) X Y
    rw [MonoidHom.groupLieAlgebraMap_eval] at h
    -- The tangent space of the product is the product of the model spaces.
    -- Specify the family to distinguish the pointwise bracket on the right.
    exact h.trans (LieAlgebra.Pi.bracket_apply
      (L := fun j ↦ GroupLieAlgebra (I j) (G j)) X Y i).symm

/-- Projection to a factor is the differential of evaluation at that factor. -/
@[simp]
theorem groupLieAlgebraPiEquiv_apply (X : GroupLieAlgebra prodModel (∀ i, G i)) (i : ι) :
    groupLieAlgebraPiEquiv I G X i =
      (Pi.evalMonoidHom G i).groupLieAlgebraMap prodModel (I i) X := by
  rw [MonoidHom.groupLieAlgebraMap_eval]
  rfl

/-- Evaluation after the inverse equivalence recovers the given component. -/
@[simp]
theorem groupLieAlgebraMap_eval_groupLieAlgebraPiEquiv_symm
    (Y : ∀ i, GroupLieAlgebra (I i) (G i)) (i : ι) :
    (Pi.evalMonoidHom G i).groupLieAlgebraMap prodModel (I i)
      ((groupLieAlgebraPiEquiv I G).symm Y) = Y i := by
  rw [← groupLieAlgebraPiEquiv_apply, LieEquiv.apply_symm_apply]

/-- The inverse on a single component is the differential of the factor inclusion. -/
@[simp]
theorem groupLieAlgebraPiEquiv_symm_single [DecidableEq ι] (i : ι)
    (X : GroupLieAlgebra (I i) (G i)) :
    (groupLieAlgebraPiEquiv I G).symm (Pi.single i X) =
      (MonoidHom.mulSingle G i).groupLieAlgebraMap (I i) prodModel X := by
  rw [MonoidHom.groupLieAlgebraMap_mulSingle]
  -- Under the product identification both linear maps insert a vector in coordinate i.
  rfl

attribute [local instance] lieGroupOne in
/-- The adjoint representation of the product acts componentwise. -/
theorem groupLieAlgebraPiEquiv_tangentAd (g : ∀ i, G i) (X : GroupLieAlgebra prodModel (∀ i, G i))
    (i : ι) :
    groupLieAlgebraPiEquiv I G (tangentAd (I := prodModel) g X) i =
      tangentAd (I := I i) (g i) (groupLieAlgebraPiEquiv I G X i) := by
  rw [groupLieAlgebraPiEquiv_apply, groupLieAlgebraPiEquiv_apply, tangentAd_apply,
    tangentAd_apply, MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap,
    Pi.evalMonoidHom_apply]

end TauCeti.Lie
