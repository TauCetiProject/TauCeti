/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.Functor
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

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {ι : Type*} [Fintype ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] {H : ι → Type*} [∀ i, TopologicalSpace (H i)]
  (I : ∀ i, ModelWithCorners ℝ (E i) (H i))
  (G : ι → Type*) [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H i) (G i)]
  [∀ i, Group (G i)] [∀ i, LieGroup (I i) ∞ (G i)]

local notation "J" => ModelWithCorners.pi I

/-- The Lie algebra of a finite product, in the coordinates supplied by
the differentials of all the projections. -/
def groupLieAlgebraPiEquiv :
    GroupLieAlgebra J (∀ i, G i) ≃ₗ⁅ℝ⁆ ∀ i, GroupLieAlgebra (I i) (G i) where
  toFun X := X
  invFun Y := Y
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {X Y} := by
    funext i
    let f : ContMDiffMonoidMorphism J (I i) ∞ (∀ i, G i) (G i) :=
      ⟨Pi.evalMonoidHom G i, contMDiff_apply (Ii := I) (Mi := G) (i := i)⟩
    have h := f.groupLieAlgebraMap_lie X Y
    change (Pi.evalMonoidHom G i).groupLieAlgebraMap J (I i) ⁅X, Y⁆ =
      ⁅(Pi.evalMonoidHom G i).groupLieAlgebraMap J (I i) X,
        (Pi.evalMonoidHom G i).groupLieAlgebraMap J (I i) Y⁆ at h
    simp only [MonoidHom.groupLieAlgebraMap_apply, Pi.coe_evalMonoidHom,
      Function.eval, TauCeti.mfderiv_apply] at h
    exact h

/-- Projection to a factor is the differential of evaluation at that factor. -/
theorem groupLieAlgebraPiEquiv_apply (X : GroupLieAlgebra J (∀ i, G i)) (i : ι) :
    groupLieAlgebraPiEquiv I G X i = (Pi.evalMonoidHom G i).groupLieAlgebraMap J (I i) X := by
  rw [MonoidHom.groupLieAlgebraMap_apply, Pi.coe_evalMonoidHom]
  unfold Function.eval
  rw [TauCeti.mfderiv_apply]
  rfl

/-- The adjoint representation of the product acts componentwise. -/
theorem groupLieAlgebraPiEquiv_tangentAd (g : ∀ i, G i) (X : GroupLieAlgebra J (∀ i, G i))
    (i : ι) :
    groupLieAlgebraPiEquiv I G (tangentAd (I := J) g X) i =
      tangentAd (I := I i) (g i) (groupLieAlgebraPiEquiv I G X i) := by
  rw [groupLieAlgebraPiEquiv_apply, groupLieAlgebraPiEquiv_apply, tangentAd_apply,
    tangentAd_apply, MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap]
  rfl

end TauCeti.Lie
