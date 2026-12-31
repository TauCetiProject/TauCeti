/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Category.Standard.Existence
public import TauCeti.CategoryTheory.Dagger.UnitaryDual
import TauCeti.Analysis.CStarAlgebra.Category.Order

/-!
# Standard solutions form a unitary dual functor

Let `C` be a C*-tensor category with chosen right duals. If every chosen pairing of `X` with `Xᘁ`
is a standard solution of the conjugate equations, then the chosen right duals form a unitary dual
functor (`TauCeti.IsUnitaryDualFunctor`):

* taking mates commutes with the dagger, because mates with respect to standard solutions do
  (`CategoryTheory.ExactPairing.IsStandard.dagger_rightMate`);
* the comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` is the comparison between the chosen standard solution for
  `X ⊗ Y` and the tensor product of those for `X` and `Y`, which is standard as well; standard
  solutions are unique up to unitary transport, so it is unitary.

No condition on the tensor unit is needed for this. The pivotal structure that such a unitary dual
functor induces is spherical (`TauCeti.sphericalCategory_pivotalCategoryOfUnitaryDual_iff`). When
the unit has scalar endomorphisms, its left and right dimensions are the intrinsic dimension
`TauCeti.intrinsicDimension`, the infimum of the norm products of all solutions of the conjugate
equations.

In a right rigid C*-tensor category with unitary splittings whose unit has scalar endomorphisms,
every dualizable object has a standard solution with its chosen right dual
(`CategoryTheory.ExactPairing.exists_isStandard`). Replacing each chosen pairing by such a solution
gives a right rigid structure with the same right duals, `TauCeti.standardRightRigidCategory`, whose
right duals therefore form a unitary dual functor.

## Main declarations

* `TauCeti.isUnitaryDualFunctor_of_forall_isStandard`: chosen right duals whose pairings are all
  standard form a unitary dual functor;
* `TauCeti.leftDim_pivotalCategoryOfUnitaryDual_eq_intrinsicDimension_smul`,
  `TauCeti.rightDim_pivotalCategoryOfUnitaryDual_eq_intrinsicDimension_smul`: over a unit with
  scalar endomorphisms, the dimensions of an object whose chosen pairing is standard are its
  intrinsic dimension;
* `TauCeti.standardRightRigidCategory`: a right rigid structure with the given right duals and
  standard pairings, with `TauCeti.rightDual_standardRightRigidCategory` and
  `TauCeti.isStandard_standardRightRigidCategory`;
* `TauCeti.isUnitaryDualFunctor_standardRightRigidCategory`: its right duals form a unitary dual
  functor.

## References

* R. Longo and J. E. Roberts, *A theory of dimension*, K-Theory 11 (1997), 103–159, §3.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*, §2.2.
* D. Penneys, *Unitary dual functors for unitary multitensor categories*, Higher Structures 4
  (2020), no. 2, 22–56, [arXiv:1808.00323](https://arxiv.org/abs/1808.00323). Numbers refer to the
  arXiv version. Definition 3.11 is the notion of a unitary dual functor.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [MonoidalCategory C] [MonoidalPreadditive C] [DaggerMonoidalCategory C]

/-- **Standard solutions form a unitary dual functor.** In a C*-tensor category with chosen right
duals, if every chosen pairing of `X` with `Xᘁ` is a standard solution of the conjugate equations,
then the chosen right duals form a unitary dual functor. No condition on the tensor unit is
needed. -/
theorem isUnitaryDualFunctor_of_forall_isStandard [RightRigidCategory C]
    (h : ∀ X : C, (HasRightDual.exact (X := X)).IsStandard) : IsUnitaryDualFunctor C where
  dagger_rightAdjointMate {X Y} f := by
    simpa only [rightAdjointMate_eq_rightMate] using (h X).dagger_rightMate (h Y) f
  isUnitary_rightDualTensorIso_hom X Y :=
    (h (X ⊗ Y)).isUnitary_rightDualIso_hom ((h X).tensor (h Y))

section Dimension

variable [RigidCategory C] [IsUnitaryDualFunctor C]

attribute [local instance] pivotalCategoryOfUnitaryDual

omit [MonoidalPreadditive C] in
/-- Over a tensor unit with scalar endomorphisms, the right dimension of an object whose chosen
pairing is standard is its intrinsic dimension, for the pivotal structure induced by a unitary dual
functor. -/
theorem rightDim_pivotalCategoryOfUnitaryDual_eq_intrinsicDimension_smul {X : C}
    (hX : (HasRightDual.exact (X := X)).IsStandard)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    rightDim X = (intrinsicDimension X : ℂ) • 𝟙 (𝟙_ C) := by
  rw [rightDim_pivotalCategoryOfUnitaryDual, CStarCategory.self_comp_dagger_eq_norm_sq_smul_id _ hC,
    hX.intrinsicDimension_eq_norm_coevaluation_sq, Complex.ofReal_pow]

omit [MonoidalPreadditive C] in
/-- Over a tensor unit with scalar endomorphisms, the left dimension of an object whose chosen
pairing is standard is its intrinsic dimension, for the pivotal structure induced by a unitary dual
functor. -/
theorem leftDim_pivotalCategoryOfUnitaryDual_eq_intrinsicDimension_smul {X : C}
    (hX : (HasRightDual.exact (X := X)).IsStandard)
    (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C)))) :
    leftDim X = (intrinsicDimension X : ℂ) • 𝟙 (𝟙_ C) := by
  rw [← leftTrace_id, (isStandard_iff_leftTrace_eq_rightTrace_pivotalCategoryOfUnitaryDual X).1 hX,
    rightTrace_id, rightDim_pivotalCategoryOfUnitaryDual_eq_intrinsicDimension_smul hX hC]

end Dimension

section Existence

variable [MonoidalLinear ℂ C] [HasUnitarySplittings C] [RightRigidCategory C]
  (hC : Function.Surjective (algebraMap ℂ (End (𝟙_ C))))

variable (C) in
/-- In a right rigid C*-tensor category with unitary splittings whose tensor unit has scalar
endomorphisms, the right rigid structure with the same right duals `Xᘁ`, each paired with `X` by a
chosen standard solution of the conjugate equations. Its right duals form a unitary dual functor,
by `TauCeti.isUnitaryDualFunctor_standardRightRigidCategory`. Not an instance: it would compete
with the given right rigid structure. -/
@[instance_reducible]
noncomputable def standardRightRigidCategory : RightRigidCategory C where
  rightDual X :=
    { rightDual := Xᘁ
      exact := ((HasRightDual.exact (X := X)).exists_isStandard hC).choose }

/-- The right dual of `X` in `TauCeti.standardRightRigidCategory` is its given right dual `Xᘁ`. -/
theorem rightDual_standardRightRigidCategory (X : C) :
    @HasRightDual.rightDual C _ _ X ((standardRightRigidCategory C hC).rightDual X) = Xᘁ :=
  (rfl)

/-- Every chosen pairing of `TauCeti.standardRightRigidCategory` is a standard solution of the
conjugate equations. -/
theorem isStandard_standardRightRigidCategory (X : C) :
    (@HasRightDual.exact C _ _ X ((standardRightRigidCategory C hC).rightDual X)).IsStandard :=
  ((HasRightDual.exact (X := X)).exists_isStandard hC).choose_spec

/-- **Existence of a unitary dual functor.** In a right rigid C*-tensor category with unitary
splittings whose tensor unit has scalar endomorphisms, the right duals of
`TauCeti.standardRightRigidCategory`, paired with the objects by standard solutions, form a unitary
dual functor. -/
theorem isUnitaryDualFunctor_standardRightRigidCategory :
    @IsUnitaryDualFunctor C _ _ _ (standardRightRigidCategory C hC) :=
  @isUnitaryDualFunctor_of_forall_isStandard C _ _ _ _ _ _ _ _ _ _ _
    (standardRightRigidCategory C hC) (isStandard_standardRightRigidCategory hC)

end Existence

end TauCeti
